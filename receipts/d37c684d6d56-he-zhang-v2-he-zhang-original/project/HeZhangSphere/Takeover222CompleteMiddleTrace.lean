import HeZhangSphere.Branch222FractionalCutAbove
import HeZhangSphere.Takeover222CompleteHighShore
import HeZhangSphere.Takeover222CompleteOuterTipRoute

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Branch600 Branch330

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- A primal edge used by one of the two halves of an inward move. Its
old or new status determines which of the two vertices it uses. -/
def InwardTraceEdge {q p : Face G} {b w : Fin n}
    (_ : Inward P r q p b w) (e : Edge G) : Prop :=
  (∀ g ∈ sides e, height P r (corner q) ≤ height P r (corner g)) ∧
  ((selected P r e ∧ atVertex b e ∧ q ∈ sides e) ∨
  (¬selected P r e ∧ atVertex w e ∧ p ∈ sides e))

/-- An edge belonging to a recorded move on an actual strand to a peak. -/
def StrandTraceEdge (lower : ℕ) (dest : Site G) (e : Edge G) : Prop :=
  ∃ (q p : Face G) (b w : Fin n) (move : Inward P r q p b w),
    lower ≤ height P r (corner q) ∧ Strand P r p dest ∧ InwardTraceEdge P r move e

/-- If the strand terminates at an integer corner, any added edge
there records the last move from the strand's actual seed. -/
def StrandTipTrace (seed : Face G) (dest : Site G) (e : Edge G) : Prop :=
  ∀ p : Face G, dest = corner p → TerminalEdgeFrom P r seed p e

/-- Alternating paths with a predicate on each actual edge witness. -/
def TracedRelayArc (allowed : Edge G → Prop) (c : Face G → ZMod 3)
    (i j : ZMod 3) (x y : Face G) : Prop :=
  ∃ e, sides e = {x,y} ∧
    ((c x = i ∧ c y = j ∧ ¬selected P r e) ∨ (c x = j ∧ c y = i ∧ selected P r e)) ∧
    allowed e

abbrev TracedRelayPath (allowed : Edge G → Prop) (c : Face G → ZMod 3) (i j : ZMod 3) :=
  Relation.ReflTransGen (TracedRelayArc P r allowed c i j)

theorem TracedRelayPath.reverse {allowed c i j x y}
    (p : TracedRelayPath P r allowed c i j x y) :
    TracedRelayPath P r allowed c j i y x := by
  induction p with
  | refl => exact .refl
  | tail _ a ih =>
    obtain ⟨e,side,tag,ok⟩ := a
    exact ih.head ⟨e,by simpa [Finset.pair_comm] using side,
      tag.imp (fun ⟨a,b,state⟩ => ⟨b,a,state⟩) (fun ⟨a,b,state⟩ => ⟨b,a,state⟩),ok⟩

private theorem traced_suffix {allowed : Edge G → Prop} {c i j x y vs es}
    (w : RelayWalk P r c i j x y vs es) (nd : vs.Nodup)
    (edges : ∀ e ∈ es, allowed e) {z} (mem : z ∈ vs) :
    ∃ us ds, RelayWalk P r c i j z y us ds ∧ us.Nodup ∧ ∀ e ∈ ds, allowed e := by
  induction w with
  | nil x => obtain rfl := List.mem_singleton.mp mem; exact ⟨_,_,.nil _,nd,edges⟩
  | cons side tag rest ih =>
    rcases List.mem_cons.mp mem with rfl|later
    · exact ⟨_,_,.cons side tag rest,nd,edges⟩
    · exact ih (List.nodup_cons.mp nd).2 (fun e h => edges e (List.mem_cons_of_mem _ h)) later

/-- Removing repetitions preserves every supplied edge predicate. -/
theorem TracedRelayPath.simple_walk {allowed c i j x y}
    (p : TracedRelayPath P r allowed c i j x y) :
    ∃ vs es, RelayWalk P r c i j x y vs es ∧ vs.Nodup ∧ ∀ e ∈ es, allowed e := by
  induction p using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[_],[],.nil _,by simp,by simp⟩
  | @head x z a _ ih =>
    obtain ⟨e,side,tag,ok⟩ := a
    obtain ⟨vs,es,w,nd,edges⟩ := ih
    by_cases later : x ∈ vs
    · exact traced_suffix P r w nd edges later
    · refine ⟨_,_,.cons side tag w,List.nodup_cons.mpr ⟨later,nd⟩,?_⟩
      intro d mem
      rcases List.mem_cons.mp mem with rfl|rest
      · exact ok
      · exact edges d rest

/-- An indexed choice of the withdrawn edge along one inward strand. -/
def WithdrawalAtLayer (slot : ℕ → Option (Edge G)) (e : Edge G) : Prop :=
  selected P r e → slot (oldEdgeLayer P r e) = some e

/-- The strand underlying an indexed list of withdrawals. Every
nonterminal step supplies the rhombus and the black endpoint of its
selected edge. -/
inductive StrandSlots : Face G → Site G → (ℕ → Option (Edge G)) → Prop where
  | peak {q} : arity P r q = 0 → StrandSlots q (corner q) (fun _ => none)
  | blackEnd {q b} : HighWedge P r q b → CenterPeak P r b → StrandSlots q (center b) (fun _ => none)
  | whiteEnd {q b w} : HighWedge P r q b → w ∈ G.neighbors b → CenterPeak P r w →
      StrandSlots q (center w) (fun _ => none)
  | extend {q p b w dest slot e} : Inward P r q p b w → selected P r e →
      atVertex b e → q ∈ sides e → StrandSlots p dest slot →
      StrandSlots q dest (fun k => if k = height P r (corner q)/6 then some e else slot k)

theorem StrandSlots.route {q : Face G} {dest : Site G} {slot : ℕ → Option (Edge G)}
    (a : StrandSlots P r q dest slot) : Strand P r q dest := by
  induction a with
  | peak zero => exact .peak zero
  | blackEnd w p => exact .blackEnd w p
  | whiteEnd w adj p => exact .whiteEnd w adj p
  | extend mv _ _ _ _ ih => exact .extend mv ih

/-- The last indexed withdrawal identifies the inward move reaching
the actual terminal corner. -/
def LastStrandApproach (slot : ℕ → Option (Edge G)) (front : Face G) : Prop :=
  ∀ j e, j+1 = height P r (corner front)/6 → slot j = some e →
    ∃ (a : Face G) (b w : Fin n), Inward P r a front b w ∧ atVertex b e ∧ selected P r e ∧ a ∈ sides e

def RankedTracedArc (allowed : Edge G → Prop) (c : Face G → ZMod 3)
    (i j : ZMod 3) (x y : Face G) : Prop :=
  TracedRelayArc P r allowed c i j x y ∧ relayRank P r c j y = relayRank P r c j x+1

abbrev RankedTracedPath (allowed : Edge G → Prop) (c : Face G → ZMod 3) (i j : ZMod 3) :=
  Relation.ReflTransGen (RankedTracedArc P r allowed c i j)

theorem inward_ranked_traced_arcs {q p : Face G} {b w : Fin n} (a : Inward P r q p b w)
    {c : Face G → ZMod 3} (proper : ∀ e, c (left G e) ≠ c (right G e))
    {i j : ZMod 3} (ij : i ≠ j) (tag : c q = j) :
    c p = j ∧ ∃ d, RankedTracedPath P r
      (fun e => InwardTraceEdge P r a e ∧ (selected P r e → e = d)) c i j q p ∧
      selected P r d ∧ atVertex b d ∧ q ∈ sides d := by
  obtain ⟨g,bg,gi⟩ := at_color c proper b i
  have same := a.same_color P r c proper
  have pt := same.symm.trans tag
  have qg : q ≠ g := fun eq => ij (gi.symm.trans ((congrArg c eq).symm.trans tag))
  have pg : p ≠ g := fun eq => qg (around_distinct G c proper a.start.onFace bg
    (same.trans (congrArg c eq)))
  have wq := ((a.tips P r q).1.mpr rfl).2
  have bp := ((a.tips P r p).2.mpr rfl).2
  have wg : w ∈ g.val := Classical.byContradiction (fun no => qg (((a.tips P r g).1.mp ⟨bg,no⟩).symm))
  obtain ⟨d,bd,ds⟩ := incident_dual_edge a.start.onFace bg qg
  obtain ⟨e,we,es⟩ := incident_dual_edge a.target wg pg
  obtain ⟨x,adj,xd,test⟩ := edge_at P r bd
  obtain ⟨y,adj',ye,test'⟩ := edge_at P r we
  have xw : x ≠ w := fun eq => wq (endpoints_on_face (eq ▸ xd) (by simp [ds]))
  have yb : y ≠ b := fun eq => bp (endpoints_on_face (eq ▸ ye) (by simp [es]))
  have leg := a.blackLegs x adj xw
  have dsOld := test.mpr (by omega)
  have esNew : ¬selected P r e := fun h => test'.mp h (a.whiteLegs y adj' yb).symm
  have gh := wedge_corners P r a.start bg
  have dHeight (f : Face G) (fd : f ∈ sides d) :
      height P r (corner q) ≤ height P r (corner f) := by
    rw [ds,Finset.mem_insert,Finset.mem_singleton] at fd
    rcases fd with rfl|rfl
    · rfl
    · omega
  have eHeight (f : Face G) (fe : f ∈ sides e) :
      height P r (corner q) ≤ height P r (corner f) := by
    rw [es,Finset.mem_insert,Finset.mem_singleton] at fe
    rcases fe with rfl|rfl
    · have := a.rise
      omega
    · omega
  have firstRank : relayRank P r c j g = relayRank P r c j q+1 := by
    simp [relayRank,gi,tag,ij,gh]
  have lastRank : relayRank P r c j p = relayRank P r c j g+1 := by
    simp [relayRank,gi,pt,ij]
    have rise := a.rise
    omega
  exact ⟨pt,d,(Relation.ReflTransGen.single
    ⟨⟨d,ds,.inr ⟨tag,gi,dsOld⟩,⟨dHeight,.inl ⟨dsOld,bd,by simp [ds]⟩⟩,fun _ => rfl⟩,firstRank⟩).tail
    ⟨⟨e,by simpa [Finset.pair_comm] using es,.inl ⟨gi,pt,esNew⟩,
      ⟨eHeight,.inr ⟨esNew,we,by simp [es]⟩⟩,fun old => (esNew old).elim⟩,lastRank⟩,dsOld,bd,by simp [ds]⟩

/-- The entire integer part of a strand can retain the move to which
each alternating edge belongs. -/
theorem strand_traced_front_planned {c : Face G → ZMod 3} (proper : ∀ e, c (left G e) ≠ c (right G e))
    {i j : ZMod 3} (ij : i ≠ j) {q : Face G} {dest : Site G} (tag : c q = j)
    (a : Strand P r q dest) :
    ∃ p, ∃ slot : ℕ → Option (Edge G), c p = j ∧
      TracedRelayPath P r (fun e => StrandTraceEdge P r (height P r (corner q)) dest e ∧
        WithdrawalAtLayer P r slot e ∧ StrandTipTrace P r q dest e) c i j q p ∧ StrandFront P r p dest ∧ StrandSlots P r q dest slot ∧
      height P r (corner q) ≤ height P r (corner p) ∧
      (height P r (corner q) = height P r (corner p) → q = p) ∧
      LastStrandApproach P r slot p := by
  induction a with
  | peak zero => exact ⟨_,fun _ => none,tag,.refl,rfl,.peak zero,le_rfl,(fun _ => rfl),by simp [LastStrandApproach]⟩
  | blackEnd wedge peak => exact ⟨_,fun _ => none,tag,.refl,Or.inl ⟨wedge,peak⟩,.blackEnd wedge peak,
      le_rfl,(fun _ => rfl),by simp [LastStrandApproach]⟩
  | whiteEnd wedge adj peak => exact ⟨_,fun _ => none,tag,.refl,Or.inr ⟨_,wedge,adj,peak⟩,.whiteEnd wedge adj peak,
      le_rfl,(fun _ => rfl),by simp [LastStrandApproach]⟩
  | @extend q p b w dest mv rest ih =>
    obtain ⟨color,first,path,onFirst,blackFirst,faceFirst⟩ := inward_ranked_traced_arcs P r mv proper ij tag
    obtain ⟨last,next,hp,hpPath,hpDest,nextPlan,lowLast,strictLast,reachLast⟩ := ih color
    let L := height P r (corner q)
    let chosen (k : ℕ) : Option (Edge G) := if k = L/6 then some first else next k
    have restRise : L+6 = height P r (corner p) := mv.rise.symm
    let wanted (e : Edge G) := StrandTraceEdge P r L dest e ∧
      WithdrawalAtLayer P r chosen e ∧ StrandTipTrace P r q dest e
    have more : TracedRelayPath P r wanted c i j q p := path.mono (fun _ _ step => by
      obtain ⟨e,es,tag,on,record⟩ := step.1
      refine ⟨e,es,tag,⟨_,_,_,_,mv,le_rfl,rest,on⟩,?_,?_⟩
      · intro old
        have atQ := (on.2.resolve_right (fun new => new.1 old)).2.2
        have heightQ := selected_at_height P r old atQ
        change L = 6*oldEdgeLayer P r e at heightQ
        have band : oldEdgeLayer P r e = L/6 := by omega
        change chosen (oldEdgeLayer P r e) = some e
        rw [band]
        simp [chosen,record old]
      · intro u hu new side
        obtain ⟨_,atW,there⟩ := on.2.resolve_left (fun h => new h.1)
        exact terminal_tip_contact P r proper mv (hu ▸ rest) atW there side)
    have later : TracedRelayPath P r wanted c i j p last := hpPath.mono (fun _ _ step => by
      obtain ⟨e,es,tag,edge,slot,tip⟩ := step
      obtain ⟨q',p',b',w',mv',low,rest',on⟩ := edge
      refine ⟨e,es,tag,⟨q',p',b',w',mv',by omega,rest',on⟩,?_,?_⟩
      · intro old
        have atQ := (on.2.resolve_right (fun new => new.1 old)).2.2
        have heightQ := selected_at_height P r old atQ
        change height P r (corner q') = 6*oldEdgeLayer P r e at heightQ
        have band : oldEdgeLayer P r e ≠ L/6 := by omega
        simpa [chosen,band] using slot old
      · intro u eq
        exact (tip u eq).prepend P r mv)
    refine ⟨last,chosen,hp,more.trans later,hpDest,.extend mv onFirst blackFirst faceFirst nextPlan,
      by omega,fun eq => by omega,?_⟩
    intro j e lastLayer hit
    by_cases same : j = L/6
    · have es : first = e := Option.some.inj (by simpa [chosen,same] using hit)
      have lastMod := height_mod P r (corner last)
      have pMod := height_mod P r (corner p)
      simp [phase] at lastMod pMod
      have hpLast : p = last := strictLast (by omega)
      exact ⟨q,b,w,hpLast ▸ mv,es ▸ blackFirst,es ▸ onFirst,es ▸ faceFirst⟩
    · exact reachLast j e lastLayer (by simpa [chosen,same] using hit)

theorem strand_traced_front {c : Face G → ZMod 3} (proper : ∀ e, c (left G e) ≠ c (right G e))
    {i j : ZMod 3} (ij : i ≠ j) {q : Face G} {dest : Site G} (tag : c q = j)
    (a : Strand P r q dest) :
    ∃ p, ∃ slot : ℕ → Option (Edge G), c p = j ∧
      TracedRelayPath P r (fun e => StrandTraceEdge P r (height P r (corner q)) dest e ∧
        WithdrawalAtLayer P r slot e) c i j q p ∧ StrandFront P r p dest := by
  obtain ⟨p,slot,color,walk,endTag,_,_,_,_⟩ := strand_traced_front_planned P r proper ij tag a
  exact ⟨p,slot,color,walk.mono (fun _ _ ⟨e,side,tag,trace,slot,_⟩ => ⟨e,side,tag,trace,slot⟩),endTag⟩

theorem StrandTraceEdge.height_bound {L : ℕ} {dest : Site G} {e : Edge G}
    (h : StrandTraceEdge P r L dest e) {g : Face G} (hg : g ∈ sides e) :
    L ≤ height P r (corner g) := by
  obtain ⟨_,_,_,_,_,low,_,edges⟩ := h
  exact low.trans (edges.1 g hg)

#print axioms TracedRelayPath.simple_walk
#print axioms strand_traced_front_planned
#print axioms strand_traced_front

end HeZhang.FacialMap.Sphere.Branch222
