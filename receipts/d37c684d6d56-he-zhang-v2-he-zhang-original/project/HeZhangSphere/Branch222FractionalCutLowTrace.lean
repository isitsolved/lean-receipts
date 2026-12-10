import HeZhangSphere.Branch222FractionalCutAssembly

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Branch600 Branch330
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem RelayWalk.head_slot {c i j x y vs es} (w : RelayWalk P r c i j x y vs es) :
    vs[0]? = some x := by cases w <;> rfl

private theorem RelayWalk.end_slot {c i j x y vs es} (w : RelayWalk P r c i j x y vs es) :
    vs[es.length]? = some y := by
  induction w with
  | nil => rfl
  | cons _ _ _ ih => simpa only [List.length_cons,List.getElem?_cons_succ] using ih

theorem RelayWalk.end_rank {c i j x y vs es} (w : RelayWalk P r c i j x y vs es)
    (slots : vs.map (relayRank P r c j) = List.range' 1 (es.length+1)) :
    relayRank P r c j y = 1+es.length := by
  have slot := congrArg (fun xs : List ℕ => xs[es.length]?) slots
  simp only [List.getElem?_map,w.end_slot P r,List.getElem?_range' (Nat.lt_succ_self _),Nat.one_mul] at slot
  exact Option.some.inj slot

theorem RelayWalk.edge_slot {c i j x y vs es} (w : RelayWalk P r c i j x y vs es)
    {k} {e : Edge G} (here : es[k]? = some e) :
    ∃ a b, vs[k]? = some a ∧ vs[k+1]? = some b ∧ sides e = {a,b} ∧
      ((c a = i ∧ c b = j ∧ ¬selected P r e) ∨ (c a = j ∧ c b = i ∧ selected P r e)) := by
  induction w generalizing k with
  | nil => simp at here
  | @cons x y z vs es e' on state tail ih =>
    cases k with
    | zero =>
      have ee : e' = e := by simpa using here
      subst e'
      exact ⟨x,y,rfl,tail.head_slot P r,on,state⟩
    | succ j =>
      obtain ⟨a,b,h₁,h₂,sets,tag⟩ := ih (by simpa using here)
      exact ⟨a,b,by simpa using h₁,by simpa using h₂,sets,tag⟩

/-- On a simple traced walk, any edge at an indexed vertex is one of
the two neighboring edge slots. -/
theorem RelayWalk.incident_indices {c i j x y vs es} (w : RelayWalk P r c i j x y vs es)
    (nd : vs.Nodup) {k : ℕ} {q : Face G} (slot : vs[k]? = some q)
    {e : Edge G} (on : e ∈ es) (inc : q ∈ sides e) :
    es[k]? = some e ∨ ∃ l, l+1 = k ∧ es[l]? = some e := by
  obtain ⟨l,len,there⟩ := List.mem_iff_getElem.mp on
  have hit : es[l]? = some e := (List.getElem?_eq_getElem len).trans (congrArg some there)
  obtain ⟨a,b,atA,atB,side,_⟩ := w.edge_slot P r hit
  have unique {m : ℕ} (here : vs[m]? = some q) : m = k := by
    obtain ⟨hm,p⟩ := List.getElem?_eq_some_iff.mp here
    obtain ⟨hk,d⟩ := List.getElem?_eq_some_iff.mp slot
    exact nd.getElem_inj_iff.mp (p.trans d.symm)
  rw [side] at inc
  simp only [Finset.mem_insert,Finset.mem_singleton] at inc
  rcases inc with rfl|rfl
  · exact .inl (unique atA ▸ hit)
  · exact .inr ⟨l,unique atB,hit⟩

/-- Both colors of an edge in a relay list are the prescribed pair. -/
theorem RelayWalk.edge_colors {c i j x y vs es} (w : RelayWalk P r c i j x y vs es)
    {e : Edge G} (on : e ∈ es) :
    (∃ a ∈ sides e, c a = i) ∧ (∃ b ∈ sides e, c b = j) := by
  obtain ⟨l,len,there⟩ := List.mem_iff_getElem.mp on
  have hit : es[l]? = some e := (List.getElem?_eq_getElem len).trans (congrArg some there)
  obtain ⟨a,b,_,_,side,tag⟩ := w.edge_slot P r hit
  rcases tag with ⟨ai,bj,_⟩|⟨aj,bi,_⟩
  · exact ⟨⟨a,by simp [side],ai⟩,⟨b,by simp [side],bj⟩⟩
  · exact ⟨⟨b,by simp [side],bi⟩,⟨a,by simp [side],aj⟩⟩

theorem source_edge_slot {c : Face G → ZMod 3} {j : ZMod 3} (notZero : (0 : ZMod 3) ≠ j)
    {p vs es} (w : RelayWalk P r c 0 j r p vs es)
    (slots : vs.map (relayRank P r c j) = List.range' 1 (es.length+1)) {k} {e : Edge G}
    (here : es[k]? = some e) :
    ∃ a b, vs[k]? = some a ∧ vs[k+1]? = some b ∧ sides e = {a,b} ∧
      ((¬selected P r e ∧ k % 2 = 0) ∨ (selected P r e ∧ k % 2 = 1 ∧
        max (level P r (src G e)) (level P r (dst G e)) = (k+1)/2)) := by
  obtain ⟨a,b,ha,hb,sides',phase⟩ := w.edge_slot P r here
  obtain ⟨klt,_⟩ := List.getElem?_eq_some_iff.mp here
  have slot := congrArg (fun xs : List ℕ => xs[k]?) slots
  simp only [List.getElem?_map,ha,Option.map_some,List.getElem?_range' (by omega : k < es.length+1),
    Nat.one_mul,Option.some.injEq] at slot
  refine ⟨a,b,ha,hb,sides',phase.elim ?_ ?_⟩
  · rintro ⟨a0,_,no⟩
    simp [relayRank,a0,notZero] at slot
    exact .inl ⟨no,by omega⟩
  · rintro ⟨aj,_,yes⟩
    have ah := selected_at_height P r yes (g := a) (by simp [sides'])
    have slot' : relayRank P r c j a = 1+k := Option.some.inj slot
    simp only [relayRank,if_pos aj,add_zero,ah] at slot'
    exact .inr ⟨yes,by omega,by omega⟩

private theorem cross_iff_slots {s : Face G → Bool} {e : Edge G} {a b : Face G} (ends : sides e = {a,b}) :
    s (left G e) ≠ s (right G e) ↔ s a ≠ s b := by
  obtain ⟨c,proper⟩ := face_three_color G
  have ne : left G e ≠ right G e := fun eq => proper e (congrArg c eq)
  have lef : left G e ∈ sides e := by simp [sides]
  have rig : right G e ∈ sides e := by simp [sides]
  rw [ends] at lef rig
  simp only [Finset.mem_insert,Finset.mem_singleton] at lef rig
  rcases lef with l|l <;> rcases rig with rr|rr
  · exact False.elim (ne (l.trans rr.symm))
  · simp only [l,rr]
  · simp only [l,rr,ne_comm]
  · exact False.elim (ne (l.trans rr.symm))

/-- An ordinary step of a source walk records its old rim edge and its
new lower-to-upper edge with their common corner. -/
structure SourceLayerPort (c : Face G → ZMod 3) (j : ZMod 3) (k : ℕ) (vs : List (Face G))
    (es : List (Edge G)) where
  below : Face G
  middle : Face G
  above : Face G
  enter : Edge G
  remove : Edge G
  enter_mem : enter ∈ es
  remove_mem : remove ∈ es
  new_edge : ¬selected P r enter
  old_edge : selected P r remove
  enter_sides : sides enter = {below,middle}
  remove_sides : sides remove = {middle,above}
  below_color : c below = 0
  middle_color : c middle = j
  above_color : c above = 0
  below_height : height P r (corner below) = 6*(k-1)
  middle_height : height P r (corner middle) = 6*k
  above_height : height P r (corner above) = 6*k
  below_slot : vs[2*k-2]? = some below
  above_slot : vs[2*k]? = some above

/-- The actual consecutive relay edges at every complete source layer
are the two exact ports needed to reconstruct a lower relayed cycle. -/
theorem source_layer_port {c : Face G → ZMod 3} {j : ZMod 3} (notZero : (0 : ZMod 3) ≠ j)
    {p vs es} (w : RelayWalk P r c 0 j r p vs es)
    (slots : vs.map (relayRank P r c j) = List.range' 1 (es.length+1)) {k} (pos : 0 < k)
    (full : 2*k ≤ es.length) : Nonempty (SourceLayerPort P r c j k vs es) := by
  let i := 2*k-2
  have il : i < es.length := by omega
  have jl : i+1 < es.length := by omega
  let enter := es[i]
  let remove := es[i+1]
  have ein : es[i]? = some enter := List.getElem?_eq_getElem il
  have rout : es[i+1]? = some remove := List.getElem?_eq_getElem jl
  obtain ⟨a,b,ai,bi,eside,estate⟩ := w.edge_slot P r ein
  obtain ⟨d,q,di,qi,rside,rstate⟩ := w.edge_slot P r rout
  have bd : b = d := Option.some.inj (bi.symm.trans di)
  subst d
  obtain ⟨_,_,_,_,_,selA⟩ := source_edge_slot P r notZero w slots ein
  obtain ⟨_,_,_,_,_,selB⟩ := source_edge_slot P r notZero w slots rout
  have en : ¬selected P r enter := selA.elim And.left (fun h => by omega)
  obtain ⟨old,_,band⟩ : selected P r remove ∧ (i+1) % 2 = 1 ∧
      max (level P r (src G remove)) (level P r (dst G remove)) = (i+1+1)/2 :=
    selB.resolve_left (fun h => by omega)
  obtain ⟨ac,bc,_⟩ := estate.resolve_right (fun h => en h.2.2)
  obtain ⟨_,qc,_⟩ := rstate.resolve_left (fun h => h.2.2 old)
  have eq := congrArg (fun xs : List ℕ => xs[i]?) slots
  simp only [List.getElem?_map,ai,List.getElem?_range' (by omega : i < es.length+1),Nat.one_mul] at eq
  have slot : relayRank P r c j a = 1+i := Option.some.inj eq
  have am := height_mod P r (corner a)
  simp only [phase] at am
  have aheight : height P r (corner a) = 6*(k-1) := by
    simp [relayRank,ac,notZero] at slot
    omega
  have middle := selected_at_height P r old (g := b) (by simp [rside])
  have above := selected_at_height P r old (g := q) (by simp [rside])
  exact ⟨⟨a,b,q,enter,remove,List.getElem_mem _,List.getElem_mem _,en,old,eside,rside,ac,bc,qc,aheight,
    by omega,by omega,ai,by rw [show 2*k = i+1+1 by omega]; exact qi⟩⟩

/-- Each step of the two lower source walks changes shores simultaneously.
Removed crossings pair by original height and unused edges added to the
new support cannot cross. This covers all complete slots below the first
saddle without an assumption about the shape of the missed bond. -/
theorem lower_source_slots_agree {f : Fin n → ℚ} {ab bc ca : List (Edge G)}
    (loads : ∀ e, load P f e = load P (initial P r) e + toggle P r ab e + toggle P r bc e + toggle P r ca e)
    {s : Face G → Bool} {h : ℚ}
    (flat : ∀ e : Edge G, s (left G e) ≠ s (right G e) → f (src G e) = h ∧ f (dst G e) = h)
    {floor : ℕ} (bcHigh : ∀ e ∈ bc, selected P r e → floor ≤ max (level P r (src G e)) (level P r (dst G e)))
    (onceA : OneRemovalPerLayer P r ab) (onceC : OneRemovalPerLayer P r ca)
    {c : Face G → ZMod 3} {p t : Face G} {va vc : List (Face G)}
    (walkA : RelayWalk P r c 0 1 r p va ab) (walkC : RelayWalk P r c 0 2 r t vc ca.reverse)
    (orderA : va.map (relayRank P r c 1) = List.range' 1 (ab.length+1))
    (orderC : vc.map (relayRank P r c 2) = List.range' 1 (ca.length+1)) :
    ∀ k, k ≤ ab.length → k ≤ ca.length → k < 2*floor →
      (va[k]?).map s = (vc[k]?).map s := by
  have orderC' : vc.map (relayRank P r c 2) = List.range' 1 (ca.reverse.length+1) := by simpa using orderC
  intro k
  induction k with
  | zero => intro _ _ _; rw [walkA.head_slot P r,walkC.head_slot P r]
  | succ k ih =>
    intro ka kc kfloor
    have aLt : k < ab.length := by omega
    have cLt : k < ca.reverse.length := by simp only [List.length_reverse]; omega
    let ea := ab[k]
    let ec := ca.reverse[k]
    have ha := List.getElem?_eq_getElem aLt
    have hc := List.getElem?_eq_getElem cLt
    have eaOn : ea ∈ ab := List.getElem_mem _
    have ecOn : ec ∈ ca := List.mem_reverse.mp (List.getElem_mem _)
    obtain ⟨a,b,ak,bk,ae,kindA⟩ := source_edge_slot P r (by decide) walkA orderA ha
    obtain ⟨d,e,dk,ek,ce,kindC⟩ := source_edge_slot P r (by decide) walkC orderC' hc
    have prev := ih (by omega) (by omega) (by omega)
    have same : s a = s d := by simpa [ak,dk] using prev
    have noNew (edge : Edge G) (old : ¬selected P r edge)
        (on : edge ∈ ab ∨ edge ∈ bc ∨ edge ∈ ca) : s (left G edge) = s (right G edge) := by
      apply Classical.byContradiction
      intro cross
      exact old ((relay_crossing P loads flat edge cross).mpr on)
    have equiv : s a ≠ s b ↔ s d ≠ s e := by
      rw [←cross_iff_slots ae,←cross_iff_slots ce]
      change s (left G ea) ≠ s (right G ea) ↔ s (left G ec) ≠ s (right G ec)
      rcases kindA with ⟨eaNo,ke⟩|⟨eaYes,ko,aBand⟩ <;>
        rcases kindC with ⟨ecNo,ke'⟩|⟨ecYes,ko',cBand⟩
      · exact ⟨fun h => (h (noNew _ eaNo (.inl eaOn))).elim,
          fun h => (h (noNew _ ecNo (.inr (.inr ecOn)))).elim⟩
      · omega
      · omega
      · have bandFloor : (k+1)/2 < floor := by omega
        constructor
        · intro x
          obtain ⟨a',_,c',cc,_,_,_,exactCross⟩ :=
            relay_bond_low_layer_pair P r loads flat onceA onceC bcHigh bandFloor x eaYes aBand
          have hcc := (exactCross c').2 (.inr rfl)
          have eq := onceC ec ecOn ecYes c' cc hcc.2.1 (cBand.trans hcc.2.2.symm)
          rw [eq]
          exact hcc.1
        · intro x
          obtain ⟨a',aa,c',_,_,_,_,exactCross⟩ :=
            relay_bond_low_layer_pair P r loads flat onceA onceC bcHigh bandFloor x ecYes cBand
          have haa := (exactCross a').2 (.inl rfl)
          have eq := onceA ea eaOn eaYes a' aa haa.2.1 (aBand.trans haa.2.2.symm)
          rw [eq]
          exact haa.1
    have next : s b = s e := by
      rw [same] at equiv
      cases a : s d <;> cases b' : s b <;> cases e' : s e <;> simp [a,b',e'] at equiv ⊢
    simp [bk,ek,next]

#print axioms lower_source_slots_agree
#print axioms source_layer_port
end HeZhang.FacialMap.Sphere.Branch222
