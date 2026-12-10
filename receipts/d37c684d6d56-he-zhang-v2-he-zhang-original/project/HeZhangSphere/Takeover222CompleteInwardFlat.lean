import HeZhangSphere.Takeover222CompleteRimRise

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600 Branch330
open private dartVal dartVal_load from HeZhangSphere.Branch600Rim

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- An edge newly used by an increasing relay joins different old
corner heights. -/
theorem RelayWalk.ordered_addition_has_distinct_heights
    {c : Face G → ZMod 3} {i j : ZMod 3} (ij : i ≠ j) {a b : Face G} {vs es}
    (walk : RelayWalk P r c i j a b vs es) {start : ℕ}
    (order : vs.map (relayRank P r c j) = List.range' start (es.length+1))
    {e : Edge G} (on : e ∈ es) (new : ¬selected P r e) :
    height P r (corner (left G e)) ≠ height P r (corner (right G e)) := by
  induction walk generalizing start with
  | nil => simp at on
  | @cons a b t vs es d side tag rest ih =>
    rw [List.length_cons,List.map_cons,List.range'_succ] at order
    obtain ⟨head,tail⟩ := List.cons.inj order
    rcases List.mem_cons.mp on with rfl|on
    · obtain ⟨ca,cb,_⟩ := tag.resolve_right (fun h => new h.2.2)
      have next : relayRank P r c j b = start+1 := by
        cases rest <;> simpa only [List.map_cons,List.range'_succ,List.cons.injEq] using
          (List.cons.inj (by simpa only [List.map_cons,List.range'_succ] using tail)).1
      have neq : height P r (corner a) ≠ height P r (corner b) := by
        intro eq
        simp [relayRank,ca,cb,ij,eq] at head next
        omega
      have lh : left G e ∈ sides e := by simp [sides]
      have rh : right G e ∈ sides e := by simp [sides]
      have lr : left G e ≠ right G e := by
        obtain ⟨d,proper⟩ := face_three_color G
        exact fun eq => proper e (congrArg d eq)
      rw [side,Finset.mem_insert,Finset.mem_singleton] at lh rh
      rcases lh with h|h <;> rcases rh with k|k
      · exact (lr (h.trans k.symm)).elim
      · simpa [h,k] using neq
      · simpa [h,k] using neq.symm
      · exact (lr (h.trans k.symm)).elim
    · exact ih tail on

private theorem relay_edge_avoids_color
    {c : Face G → ZMod 3} {i j h : ZMod 3} {a b : Face G} {vs es}
    (walk : RelayWalk P r c i j a b vs es) {e : Edge G} (on : ∀ g ∈ sides e, c g ≠ h)
    (one : i = h ∨ j = h) : e ∉ es := by
  intro hit
  obtain ⟨⟨a,am,ac⟩,⟨b,bm,bc⟩⟩ := walk.edge_colors P r hit
  rcases one with same|same
  · exact on a am (ac.trans same)
  · exact on b bm (bc.trans same)

/-- The common primal edge of an inward rhombus remains flat under the
actual three relays. The two colors other than the rhombus color can
only change that edge by an ordered addition across unequal heights. -/
theorem inward_center_flat_of_ordered_peer
    {c : Face G → ZMod 3} (proper : ∀ e, c (left G e) ≠ c (right G e))
    {i j h : ZMod 3} (ij : i ≠ j) {q p : Face G} {b w : Fin n}
    (mv : Inward P r q p b w) (tag : c q = h)
    {a₁ b₁ a₂ b₂ a₃ b₃ : Face G} {v₁ v₂ v₃} {es₁ es₂ es₃ : List (Edge G)}
    {j₁ j₂ : ZMod 3}
    (first : RelayWalk P r c h j₁ a₁ b₁ v₁ es₁)
    (second : RelayWalk P r c h j₂ a₂ b₂ v₂ es₂)
    (peer : RelayWalk P r c i j a₃ b₃ v₃ es₃)
    (order : v₃.map (relayRank P r c j) = List.range' 1 (es₃.length+1))
    {F : Fin n → ℚ}
    (loads : ∀ e, load P F e = load P (initial P r) e +
      toggle P r es₁ e + toggle P r es₂ e + toggle P r es₃ e) :
    F b = F w := by
  let d := dartOf G mv.across
  let e := undirected d
  have atBoth := dart_incident d
  have black := mv.start.black
  have outside : w ∉ q.val := ((mv.tips P r q).1.mpr rfl).2
  have oldFlat : ¬selected P r e := by
    intro contradiction
    apply contradiction
    unfold src dst e
    rw [edge_pair]
    unfold edge
    split <;> simp [d,dartOf,mv.flat]
  have avoids (g : Face G) (gs : g ∈ sides e) : c g ≠ h := by
    intro color
    have eq := around_distinct G c proper (endpoints_on_face atBoth.1 gs) mv.start.onFace (color.trans tag.symm)
    exact outside (eq ▸ endpoints_on_face atBoth.2 gs)
  have noFirst := relay_edge_avoids_color P r first avoids (.inl rfl)
  have noSecond := relay_edge_avoids_color P r second avoids (.inl rfl)
  have noPeer : e ∉ es₃ := by
    intro hit
    apply peer.ordered_addition_has_distinct_heights P r ij order hit oldFlat
    exact (wedge_corners P r mv.start (endpoints_on_face atBoth.1 (show left G e ∈ sides e by simp [sides]))).trans
      (wedge_corners P r mv.start (endpoints_on_face atBoth.1 (show right G e ∈ sides e by simp [sides]))).symm
  have oldZero : load P (initial P r) e = 0 := by unfold initial; rw [height_load]; simpa [selected] using oldFlat
  have z := loads e
  simp [oldZero,toggle,noFirst,noSecond,noPeer] at z
  rw [←dartVal_load] at z
  change (if P.part b then F w-F b else F b-F w) = 0 at z
  simp [black] at z
  linarith

#print axioms inward_center_flat_of_ordered_peer

end HeZhang.FacialMap.Sphere.Branch222
