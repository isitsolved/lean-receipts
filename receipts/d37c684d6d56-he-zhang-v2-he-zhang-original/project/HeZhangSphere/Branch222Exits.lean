import HeZhangSphere.Branch222Third
import HeZhangSphere.Branch330Peer
import HeZhangSphere.Parallel222SingleFractionBands

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600 Branch330
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- A side of a fractional saddle reaches its peak by a first spoke and
then a path strictly above the saddle in the coned triangulation. -/
def ExitTo (v : Fin n) (a z : Site G) :=
  Spoke (center v) a ∧ Via (fun t => height P r (center v) < height P r t) a z

/-- The first integer corner at the top of the saddle's own band,
with the actual same-color strand from that corner to the peak. -/
def UpperArm (v : Fin n) (z : Site G) := ∃ g : Face G,
  height P r (corner g) = 6*(level P r v+1) ∧ Strand P r g z

def ShortArm (v w : Fin n) := ∃ q : Face G, Third P r q v ∧ Touch q.val v w

def FractionalArm (v w : Fin n) := ShortArm P r v w ∨
  UpperArm P r v (center w)

/-- Geometric endpoints of a one-third side, including its possible
termination before the next integer corner. -/
inductive ThirdEndpoint (b x w : Fin n) : Prop where
  | short : w = x → ThirdEndpoint b x w
  | long {g : Face G} : x ∈ g.val → b ∉ g.val → Strand P r g (center w) → ThirdEndpoint b x w

/-- Contacts at the saddle retain the corners and their actual strands.
In the one-third case the second strand can end at its first centroid. -/
inductive MixedPort : Fin n → Face G → Fin n → Prop where
  | third {v w : Fin n} {p g : Face G} (L : Link (G := G) v) {k a d : Fin 3} :
    k ≠ a → k ≠ d → a ≠ d → Third P r (L.face k) v →
    L.nbr a ∈ g.val → v ∉ g.val → Strand P r g (corner p) →
    ThirdEndpoint P r v (L.nbr d) w → MixedPort v p w
  | twoThirds {b v w : Fin n} {q t i j p : Face G} :
    TwoThirds P r q b v t → i ≠ j → b ∈ i.val → v ∈ i.val → b ∈ j.val → v ∈ j.val →
    Strand P r i (corner p) → Strand P r j (center w) → MixedPort v p w

private theorem third_side {u b x} (h : Third P r u b) (tx : Touch u.val b x) :
    (∃ w, CenterPeak P r w ∧ ExitTo P r b (center x) (center w) ∧ FractionalArm P r b w ∧ ThirdEndpoint P r b x w) ∨
    ∃ g p : Face G, x ∈ g.val ∧ b ∉ g.val ∧ height P r (corner g) = height P r (corner u)+6 ∧
      Strand P r g (corner p) ∧ ExitTo P r b (center x) (corner p) := by
  have hh := third_side_high P r h tx
  have high : height P r (center b) < height P r (center x) := by omega
  have start := Spoke.across (touch_adj (List.mem_toFinset.mp u.property) tx)
  rcases third_entrance P r h tx with immediate|⟨g,xg,bg,rise,z,path⟩
  · exact Or.inl ⟨x,immediate,⟨start,high,.refl⟩,Or.inl ⟨u,h,tx⟩,.short rfl⟩
  have gh : height P r (center b) < height P r (corner g) := by omega
  have walk : ExitTo P r b (center x) z := ⟨start,high,
    (Relation.ReflTransGen.single ⟨Spoke.back xg,high,gh⟩).trans (strand_above P r path gh).2⟩
  cases z with
  | center w =>
    obtain ⟨c,proper⟩ := face_three_color G
    have rem := height_mod P r (corner u)
    simp only [phase] at rem
    exact Or.inl ⟨w,path.endpoint P r c proper,walk,Or.inr ⟨g,by unfold level; omega,path⟩,.long xg bg path⟩
  | corner p => exact Or.inr ⟨g,p,xg,bg,rise,path,walk⟩

/-- If a saddle has one integer and one fractional endpoint, the
endpoints themselves belong to different strict upper components. -/
structure MixedExit (v : Fin n) (p : Face G) (w : Fin n) : Prop where
  integer : arity P r p = 0
  fractional : CenterPeak P r w
  arms : ∃ a d, ExitTo P r v a (corner p) ∧ ExitTo P r v d (center w)
  integerArm : UpperArm P r v (corner p)
  fractionalArm : FractionalArm P r v w
  port : MixedPort P r v p w
  split : ¬Via (fun t => height P r (center v) < height P r t) (corner p) (center w)

  peer : ∀ u : Fin n, v ≠ u → height P r (center v) ≤ height P r (center u) →
    ¬Via (fun t => height P r (center v) < height P r t ∨ t = center u) (corner p) (center w)

private theorem extend_region {D E : Site G → Prop} {x y} (p : Via D x y) (sub : ∀ t, D t → E t) :
    Via E x y := ⟨sub _ p.1,p.2.mono (fun _ _ e => ⟨e.1,sub _ e.2.1,sub _ e.2.2⟩)⟩

private theorem ends_apart {D : Site G → Prop} {a d x y}
    (pa : Via D a x) (pd : Via D d y) (split : ¬Via D a d) : ¬Via D x y := by
  intro join
  exact split ⟨pa.1,pa.2.trans (join.2.trans (via_symm pd).2)⟩

theorem no_repeat_at_higher {v u : Fin n} {p : Face G} {w : Fin n}
    (early : MixedExit P r v p w) (late : MixedExit P r u p w)
    (higher : height P r (center v) < height P r (center u)) : False := by
  obtain ⟨a,d,ea,ed⟩ := late.arms
  let D := fun t => height P r (center v) < height P r t
  have lift {a z} (e : ExitTo P r u a z) : Via D (center u) z := by
    have inside := e.2
    exact ⟨higher,(Relation.ReflTransGen.single ⟨e.1,higher,higher.trans inside.1⟩).trans
      (inside.2.mono (fun _ _ h => ⟨h.1,higher.trans h.2.1,higher.trans h.2.2⟩))⟩
  have left := via_symm (lift ea)
  exact early.split ⟨left.1,left.2.trans (lift ed).2⟩

/-- Distinct saddles cannot have the same mixed endpoints even at exactly
the same height: a path may pass through the second saddle itself. -/
theorem no_repeat_with_peer {v u : Fin n} {p : Face G} {w : Fin n}
    (early : MixedExit P r v p w) (late : MixedExit P r u p w) (ne : v ≠ u)
    (le : height P r (center v) ≤ height P r (center u)) : False := by
  let D := fun t => height P r (center v) < height P r t ∨ t = center u
  obtain ⟨a,d,pa,pd⟩ := late.arms
  have lift {x y} (ex : ExitTo P r u x y) : Via D (center u) y := by
    have tail := extend_region (E := D) ex.2 (fun _ h => Or.inl (le.trans_lt h))
    exact ⟨Or.inr rfl,(Relation.ReflTransGen.single ⟨ex.1,Or.inr rfl,tail.1⟩).trans tail.2⟩
  have back := via_symm (lift pa)
  exact early.peer u ne le ⟨back.1,back.2.trans (lift pd).2⟩

variable {A B C : List (List (Fin n))}
variable (part : (A ++ B ++ C).Perm G.faces)
variable (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
variable (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
include part ac bc cc qa qb qc

omit part ac bc cc qa qb qc in
/-- The same two integer peaks remain separated if the other fractional
saddle is admitted at the common saddle's separating height. -/
def CommonRaisedGeometry (b v : Fin n) (i j : Face G) (c : Face G → ZMod 3) : Prop :=
    b ∈ i.val ∧ v ∈ i.val ∧ b ∈ j.val ∧ v ∈ j.val ∧
    ∃ p t : Face G,
      (∀ q, arity P r q = 0 → c q = c i → q = p) ∧
      (∀ q, arity P r q = 0 → c q = c j → q = t) ∧
      Strand P r i (corner p) ∧ Strand P r j (corner t) ∧
      ¬Via (fun z => height P r (center v) < height P r z) (corner p) (corner t) ∧
      ∀ w : Fin n, v ≠ w → height P r (center v) ≤ height P r (center w) →
        ¬Via (fun z => height P r (center v) < height P r z ∨ z = center w) (corner p) (corner t)

omit part ac bc cc qa qb qc in
/-- An actual common-saddle repair retains the two banded strands, the
stopped source ray, and the exact fractional junction at its centroid. -/
def CommonExit (v : Fin n) (target : ℕ) : Prop :=
    ∃ (u i j : Face G) (f : Fin n → ℚ) (c : Face G → ZMod 3),
      (∀ e : Edge G, c (left G e) ≠ c (right G e)) ∧ c i ≠ c j ∧ c i ≠ c r ∧ c j ≠ c r ∧
      TracedCommonBands P r u i j f ∧ CommonPeakSplit P r u i j c f ∧
      Branch330.EndedRay P r (height P r (corner u)/6) ∧
      (Branch330.Third P r u v ∨ ∃ (b : Fin n) (s : Face G), Branch330.TwoThirds P r u b v s ∧
        (∀ e : Edge G, atVertex b e → load P f e = 1) ∧ CommonRaisedGeometry P r b v i j c) ∧
      Binary P f ∧ (support P f).card = target ∧ ∀ g : Face G, occupancyQ P f g = 1

omit part ac bc cc qa qb qc in
theorem CommonExit.unit_support {v : Fin n} {target : ℕ} (h : CommonExit P r v target) :
    ∃ f : Fin n → ℚ, Binary P f ∧ (support P f).card = target ∧ ∀ g : Face G, occupancyQ P f g = 1 := by
  obtain ⟨_,_,_,f,_,_,_,_,_,_,_,_,_,bin,size,occ⟩ := h
  exact ⟨f,bin,size,occ⟩

theorem fractional_geometry (ra : r.val ∈ A) (sq : r.val.length = 4)
    (none : saddles P r = ∅) {v : Fin n} (crit : Critical P r (center v)) :
    CommonExit P r v (2*A.length+B.length) ∨ ∃ p w, MixedExit P r v p w := by
  classical
  obtain ⟨c,proper⟩ := face_three_color G
  have un {x y : Fin n} (px : CenterPeak P r x) (py : CenterPeak P r y) : x = y := by
    have small := (no_integer_saddle_profile P r part ac bc cc qa qb qc ra sq none).2.2.2.1
    exact Finset.card_le_one.mp small _ (Finset.mem_filter.mpr ⟨by simp,px⟩) _ (Finset.mem_filter.mpr ⟨by simp,py⟩)
  have make {a d p w} (pa : ExitTo P r v a (corner p)) (wd : ExitTo P r v d (center w))
      (pz : arity P r p = 0) (wp : CenterPeak P r w)
      (intArm : UpperArm P r v (corner p)) (fracArm : FractionalArm P r v w) (port : MixedPort P r v p w)
      (apart : ¬Via (fun t => height P r (center v) < height P r t) a d) :
      (∀ u : Fin n, v ≠ u → height P r (center v) ≤ height P r (center u) →
        ¬Via (fun t => height P r (center v) < height P r t ∨ t = center u) a d) → MixedExit P r v p w := by
    intro extra
    refine ⟨pz,wp,⟨a,d,pa,wd⟩,intArm,fracArm,port,ends_apart pa.2 wd.2 apart,?_⟩
    intro u ne le
    exact ends_apart (extend_region pa.2 (fun _ h => Or.inl h)) (extend_region wd.2 (fun _ h => Or.inl h)) (extra u ne le)
  rcases crit with ⟨u,h⟩|⟨u,b,s,h⟩
  · obtain ⟨L⟩ := link_exists (G := G) v
    obtain ⟨k,rfl⟩ := L.corners u h.incident
    obtain ⟨a,d,ad,ka,kd⟩ := (by decide : ∀ k : Fin 3, ∃ a d, a ≠ d ∧ k ≠ a ∧ k ≠ d) k
    have tx := (L.touches _ _).mpr ka
    have ty := (L.touches _ _).mpr kd
    have split := third_split P r h tx ty (fun e => ad (L.nbrs e))
    have swap := fun hit => split (via_symm hit)
    have peer := fun (u : Fin n) (ne : v ≠ u) (le : height P r (center v) ≤ height P r (center u)) =>
      third_split_with_peer P r h tx ty (fun e => ad (L.nbrs e)) ne le
    have val := third_side_high P r h tx
    have rem := height_mod P r (corner (L.face k))
    simp only [phase] at rem
    rcases third_side P r h tx with ⟨w,pw,aw,fw,localW⟩|⟨i,p,xi,vi,hi,ap,ep⟩ <;>
      rcases third_side P r h ty with ⟨y,py,dy,fy,localY⟩|⟨j,t,yj,vj,hj,dt,et⟩
    · obtain rfl := un pw py
      exact False.elim (ends_apart aw.2 dy.2 split ⟨(via_symm aw.2).1,.refl⟩)
    · exact Or.inr ⟨t,w,make et aw (dt.endpoint P r c proper).2 pw ⟨j,by unfold level; omega,dt⟩ fw (.third L kd ka ad.symm h yj vj dt localW) swap (fun u ne le hit => peer u ne le (via_symm hit))⟩
    · exact Or.inr ⟨p,y,make ep dy (ap.endpoint P r c proper).2 py ⟨i,by unfold level; omega,ap⟩ fy (.third L ka kd ad h xi vi ap localY) split peer⟩
    · have arrive (x) (tx' : Touch (L.face k).val v x) :
          ∃ i p : Face G, x ∈ i.val ∧ v ∉ i.val ∧
            height P r (corner i) = height P r (corner (L.face k))+6 ∧ Strand P r i (corner p) := by
        obtain ⟨l,rfl⟩ := L.neighbors x (touch_adj (List.mem_toFinset.mp (L.face k).property) tx')
        have kl := (L.touches k l).mp tx'
        rcases (show l = a ∨ l = d by omega) with e|e
        · exact ⟨i,p,e ▸ xi,vi,hi,ap⟩
        · exact ⟨j,t,e ▸ yj,vj,hj,dt⟩
      obtain ⟨f,bin,size,occ,i',j',bands,c',proper',different,iRoot,jRoot,peaks⟩ :=
        third_from_strands_with_traced_bands P r part ac bc cc qa qb qc h ra sq none arrive
      exact Or.inl ⟨L.face k,i',j',f,c',proper',different,iRoot,jRoot,bands,peaks,h.ended_ray P r,.inl h,bin,size,occ⟩
  · obtain ⟨i,j,ij,bi,wi,bj,wj,⟨z,az⟩,⟨y,dy⟩⟩ := two_thirds_strands P r h
    have split := fun {z y} (a : Strand P r i z) (d : Strand P r j y) =>
      two_thirds_distinct P r h ij bi wi bj wj a d
    have high {g : Face G} (bg : b ∈ g.val) (wg : v ∈ g.val) :
        height P r (center v) < height P r (corner g) := by
      obtain ⟨_,k,_,qh,vh⟩ := two_thirds_trace P r h
      have rise := h.fan.2.2 g bg (fun e => h.outside (e ▸ wg)); omega
    have band {g : Face G} (bg : b ∈ g.val) (wg : v ∈ g.val) : height P r (corner g) = 6*(level P r v+1) := by
      obtain ⟨_,k,_,qh,vh⟩ := two_thirds_trace P r h
      have rise := h.fan.2.2 g bg (fun e => h.outside (e ▸ wg))
      unfold level; omega
    let e := undirected (dartOf G h.across)
    have orient {D : Site G → Prop} (one : ¬Via D (corner (left G e)) (corner (right G e))) :
        ¬Via D (corner i) (corner j) := by
      have shape : sides e = {i,j} := by
        have opposite {g : Face G} (a : b ∈ g.val) (d : v ∈ g.val) : g ∈ sides e := by
          obtain ⟨L⟩ := link_exists (G := G) b
          obtain ⟨k,rfl⟩ := L.corners g a
          obtain ⟨l,vl⟩ := L.neighbors v h.across
          have dg : L.nbr l ∈ (L.face k).val := vl ▸ d
          have touch := (L.touches k l).mpr ((neighbor_on_corner L k l).mp dg)
          rw [vl] at touch
          rw [show e = _ from rfl,dart_sides]
          rcases touch with t|t
          · simp [(faceOf_eq G (d := dartOf G h.across)).mpr t]
          · simp [(faceOf_eq G (d := reverseDart G (dartOf G h.across))).mpr t]
        have si := opposite bi wi; have sj := opposite bj wj
        simp only [sides,Finset.mem_insert,Finset.mem_singleton] at si sj
        rcases si with a|a <;> rcases sj with d|d
        · exact False.elim (ij (a.trans d.symm))
        · simp [sides,←a,←d]
        · simp [sides,←a,←d,Finset.pair_comm]
        · exact False.elim (ij (a.trans d.symm))
      have leftMem : left G e ∈ sides e := by simp [sides]
      have rightMem : right G e ∈ sides e := by simp [sides]
      rw [shape] at leftMem rightMem
      simp only [Finset.mem_insert,Finset.mem_singleton] at leftMem rightMem
      have ne : left G e ≠ right G e := fun eq => proper e (congrArg c eq)
      rcases leftMem with l|l <;> rcases rightMem with d|d <;> rw [l,d] at one
      all_goals first | exact one | exact fun t => one (via_symm t) | exact False.elim (ne (l.trans d.symm))
    have sep := orient (two_thirds_split P r h)
    have peer := fun (u : Fin n) (ne : v ≠ u) (le : height P r (center v) ≤ height P r (center u)) =>
      orient (two_thirds_split_with_peer P r h ne le)
    have ei : ExitTo P r v (corner i) z := ⟨.back wi,strand_above P r az (high bi wi)⟩
    have ej : ExitTo P r v (corner j) y := ⟨.back wj,strand_above P r dy (high bj wj)⟩
    have pz := az.endpoint P r c proper
    have py := dy.endpoint P r c proper
    cases z with
    | center w =>
      cases y with
      | center t => exact False.elim (split az dy (congrArg center (un pz py)))
      | corner t => exact Or.inr ⟨t,w,make ej ei py.2 pz ⟨j,band bj wj,dy⟩ (Or.inr ⟨i,band bi wi,az⟩) (.twoThirds h ij.symm bj wj bi wi dy az) (fun path => sep (via_symm path)) (fun u ne le path => peer u ne le (via_symm path))⟩
    | corner p =>
      cases y with
      | center t => exact Or.inr ⟨p,t,make ei ej pz.2 py ⟨i,band bi wi,az⟩ (Or.inr ⟨j,band bj wj,dy⟩) (.twoThirds h ij bi wi bj wj az dy) sep peer⟩
      | corner t =>
        obtain ⟨f,bin,cost,occ,full,bands,c',proper',different,iRoot,jRoot,peaks⟩ :=
          two_thirds_from_strands_with_traced_bands P r part ac bc cc qa qb qc h ra sq none ij bi wi bj wj az dy
        have raised : CommonRaisedGeometry P r b v i j c' := by
          obtain ⟨p',t',_,_,_,up,ut,_⟩ := peaks.peaks
          obtain ⟨pi,p0⟩ := az.endpoint P r c' proper'
          obtain ⟨tj,t0⟩ := dy.endpoint P r c' proper'
          have move {D : Site G → Prop} (includeHigh : ∀ x, height P r (center v) < height P r x → D x)
              (apart : ¬Via D (corner i) (corner j)) : ¬Via D (corner p) (corner t) := by
            intro together
            have lift {a d : Site G} (inHigh : Via (fun x => height P r (center v) < height P r x) a d) : Via D a d :=
              ⟨includeHigh _ inHigh.1,inHigh.2.mono (fun _ _ e => ⟨e.1,includeHigh _ e.2.1,includeHigh _ e.2.2⟩)⟩
            have I := lift ei.2
            have J := via_symm (lift ej.2)
            exact apart ⟨I.1,I.2.trans (together.2.trans J.2)⟩
          exact ⟨bi,wi,bj,wj,p,t,fun q q0 col => (up q q0 col).trans (up p p0 pi).symm,
            fun q q0 col => (ut q q0 col).trans (ut t t0 tj).symm,
            az,dy,move (fun _ hi => hi) sep,fun w ne le => move (fun _ hi => Or.inl hi) (peer w ne le)⟩
        exact Or.inl ⟨u,i,j,f,c',proper',different,iRoot,jRoot,bands,peaks,h.ended_ray P r,.inr ⟨b,s,h,full,raised⟩,bin,cost,occ⟩

theorem fractional_alternative (ra : r.val ∈ A) (sq : r.val.length = 4)
    (none : saddles P r = ∅) {v : Fin n} (crit : Critical P r (center v)) :
    (∃ f : Fin n → ℚ, Binary P f ∧ (support P f).card = 2*A.length+B.length ∧
      ∀ g : Face G, occupancyQ P f g = 1) ∨ ∃ p w, MixedExit P r v p w :=
  (fractional_geometry P r part ac bc cc qa qb qc ra sq none crit).imp (CommonExit.unit_support P r) id

/-- The two distinct saddles either admit a two-integer splice or reach
the same fractional peak and the two distinct, correctly colored integer
vacancies. Equal saddle heights are included. -/
theorem two_fractional_geometry (ra : r.val ∈ A) (sq : r.val.length = 4)
    (none : saddles P r = ∅) {v u : Fin n} (ne : v ≠ u)
    (cv : Critical P r (center v)) (cu : Critical P r (center u)) :
    (CommonExit P r v (2*A.length+B.length) ∨ CommonExit P r u (2*A.length+B.length)) ∨
    ∃ (p t : Face G) (w : Fin n), p.val ∈ B ∧ t.val ∈ C ∧ p ≠ t ∧
      ((MixedExit P r v p w ∧ MixedExit P r u t w) ∨
       (MixedExit P r u p w ∧ MixedExit P r v t w)) := by
  classical
  obtain easy|⟨i,w,first⟩ := fractional_geometry P r part ac bc cc qa qb qc ra sq none cv
  · exact Or.inl (Or.inl easy)
  obtain easy|⟨j,y,second⟩ := fractional_geometry P r part ac bc cc qa qb qc ra sq none cu
  · exact Or.inl (Or.inr easy)
  obtain ⟨_,sb,sc,cap,old⟩ := no_integer_saddle_profile P r part ac bc cc qa qb qc ra sq none
  obtain rfl : w = y := Finset.card_le_one.mp cap _ (Finset.mem_filter.mpr ⟨by simp,first.fractional⟩) _
    (Finset.mem_filter.mpr ⟨by simp,second.fractional⟩)
  have ij : i ≠ j := by
    rintro rfl
    rcases le_total (height P r (center v)) (height P r (center u)) with le|le
    · exact no_repeat_with_peer P r first second ne le
    · exact no_repeat_with_peer P r second first ne.symm le
  have notRoot {v f w} (e : MixedExit P r v f w) : f ≠ r := by
    obtain ⟨_,_,exit,_⟩ := e.arms
    have h := (via_symm exit.2).1
    rintro rfl
    rw [root_height] at h; omega
  have prof := three_holes P r (notRoot first).symm (notRoot second).symm ij first.integer second.integer
    none (old.trans (balanced_sizes part ac bc cc qa qb qc).2.2.symm)
  have findPeak {X : List (List (Fin n))} (inside : ∀ f ∈ X, f ∈ G.faces) (s : slots P r 0 X = 1)
      (off : r.val ∉ X) : ∃ g : Face G, g.val ∈ X ∧ (g = i ∨ g = j) := by
    obtain ⟨f,fx,fz⟩ := List.countP_pos_iff.mp (show 0 < slots P r 0 X by omega)
    let g : Face G := ⟨f,List.mem_toFinset.mpr (inside f fx)⟩
    have gz : arity P r g = 0 := by simpa [faceArity,inside f fx,g] using fz
    have gr : g ≠ r := fun eq => off (eq ▸ fx)
    refine ⟨g,fx,?_⟩
    by_contra! h
    have bal := prof g
    simp [gz,gr,h.1,h.2] at bal
  obtain ⟨nd,_,dis⟩ := List.pairwise_append.mp (part.nodup_iff.mpr (faces_nodup G))
  have br := fun h => (List.pairwise_append.mp nd).2.2 _ ra _ h rfl
  have cr := fun h => dis _ (List.mem_append_left _ ra) _ h rfl
  obtain ⟨p,pb,pi⟩ := findPeak (X := B) (fun _ h => part.mem_iff.mp (by simp [h])) sb br
  obtain ⟨t,tc,tj⟩ := findPeak (X := C) (fun _ h => part.mem_iff.mp (by simp [h])) sc cr
  have pt : p ≠ t := fun eq => dis _ (List.mem_append_right _ pb) _ tc (congrArg Subtype.val eq)
  refine Or.inr ⟨p,t,w,pb,tc,pt,?_⟩
  rcases pi with h|h <;> rcases tj with e|e
  · exact False.elim (pt (h.trans e.symm))
  · exact Or.inl ⟨h ▸ first,e ▸ second⟩
  · exact Or.inr ⟨h ▸ second,e ▸ first⟩
  · exact False.elim (pt (h.trans e.symm))

theorem two_fractional_routing (ra : r.val ∈ A) (sq : r.val.length = 4)
    (none : saddles P r = ∅) {v u : Fin n} (ne : v ≠ u)
    (cv : Critical P r (center v)) (cu : Critical P r (center u)) :
    (∃ f : Fin n → ℚ, Binary P f ∧ (support P f).card = 2*A.length+B.length ∧
      ∀ g : Face G, occupancyQ P f g = 1) ∨
    ∃ (p t : Face G) (w : Fin n), p.val ∈ B ∧ t.val ∈ C ∧ p ≠ t ∧
      ((MixedExit P r v p w ∧ MixedExit P r u t w) ∨
       (MixedExit P r u p w ∧ MixedExit P r v t w)) := by
  rcases two_fractional_geometry P r part ac bc cc qa qb qc ra sq none ne cv cu with common|mixed
  · rcases common with a|b
    · exact Or.inl (a.unit_support P r)
    · exact Or.inl (b.unit_support P r)
  · exact Or.inr mixed

#print axioms two_fractional_routing
#print axioms two_fractional_geometry
#print axioms no_repeat_at_higher
#print axioms fractional_alternative
#print axioms fractional_geometry
end HeZhang.FacialMap.Sphere.Branch222
