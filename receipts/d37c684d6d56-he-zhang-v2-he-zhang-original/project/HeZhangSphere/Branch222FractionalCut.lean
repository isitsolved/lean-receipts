import HeZhangSphere.Branch222UnitCut
import HeZhangSphere.Branch411Pure
import HeZhangSphere.Branch600FourCaps
import HeZhangSphere.Branch330LayerConnected

namespace HeZhang.FacialMap.Sphere.Branch222
open Branch600 Branch330
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem cut_edge_exists (s : Face G → Bool) (yes : ∃ g, s g = true)
    (no : ∃ g, s g = false) : ∃ e : Edge G, s (left G e) ≠ s (right G e) := by
  by_contra! eq
  obtain ⟨g,g'⟩ := yes
  obtain ⟨h,h'⟩ := no
  have gh := dual_connected G s eq g h
  simp [g',h'] at gh

/-- A bond missed both before and after a unit-occupancy repair is impossible
for a separated square root. The original level makes the pure shore a
bicolored four-cut, and either orientation of its cap contradicts the
two root-color faces on each shore of the repaired bond. -/
theorem no_unchanged_unit_bond {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (separate : ¬Disk.AdjacentSquares G)
    {s : Face G → Bool} {k : ℕ} (old : BoundaryAt s (level P r) k)
    (zero : charge P s (!s r) = 0) {f : Fin n → ℚ} {h : ℚ}
    (flat : ∀ e : Edge G, s (left G e) ≠ s (right G e) → f (src G e) = h ∧ f (dst G e) = h)
    (unit : ∀ g, occupancyQ P f g = 1) (many : ∀ b, 2 ≤ shoreCount s b A) : False := by
  classical
  let R := pureShore s (!s r)
  have strict {b : Bool} {g : Face G} (side : s g = b) : ∃ x ∈ g.val, Strict s b x := by
    obtain ⟨x,xg,hx,_⟩ := occupied_strict P flat g (by simp [unit])
    exact ⟨x,xg,side ▸ hx⟩
  have num (b : Bool) : ∃ g : Face G, g.val ∈ A ∧ s g = b := by
    let T := Finset.univ.filter (fun g : Face G => g.val ∈ A ∧ s g = b)
    have card : 2 ≤ T.card := many b
    obtain ⟨g,hg⟩ := Finset.card_pos.mp (show 0 < T.card from (by decide : 0 < 2).trans_le card)
    exact ⟨g,(Finset.mem_filter.mp hg).2⟩
  obtain ⟨g,_,on⟩ := num (!s r)
  obtain ⟨x,_,x'⟩ := strict on
  obtain ⟨y,yr⟩ := List.exists_mem_of_length_pos (show 0 < r.val.length by omega)
  have rx : R x = true := decide_eq_true x'
  have ry : R y = false := by
    apply decide_eq_false
    intro h
    have j := h r yr
    cases b : s r <;> simp [b] at j
  have lower := at_least_three_crossings (G := G) R ⟨x,rx⟩ ⟨y,ry⟩
  obtain ⟨upper,d,hd⟩ := Branch411.pure_four_parity P r sq old zero
  change boundaryLength (G := G) R ≤ 4 at upper
  change boundaryLength (G := G) R = d + d at hd
  have four : boundaryLength (G := G) R = 4 := by omega
  have avoid := Branch411.pure_avoids_root_color P r part ac bc cc ra old zero
  obtain ⟨q,qa,_,cap⟩ := Disk.square_cap_of_bicolored_four part ac bc cc separate R four avoid
  have impossible (b : Bool) (inside : ∀ v, Strict s b v → v ∈ q.val) : False := by
    let T := Finset.univ.filter (fun g : Face G => g.val ∈ A ∧ s g = b)
    have sub : T ⊆ {q} := by
      intro u hu
      obtain ⟨ua,us⟩ := (Finset.mem_filter.mp hu).2
      obtain ⟨v,vu,hs⟩ := strict us
      exact Finset.mem_singleton.mpr (Subtype.ext (common_vertex_unique (cover_separates ac) ua qa vu (inside v hs)))
    have mx := (Finset.card_le_card sub).trans_eq (Finset.card_singleton _)
    exact (by decide : ¬(2 ≤ 1)) ((many b).trans mx)
  rcases cap with cap|cap
  · apply impossible (!s r)
    intro v hs
    have m : v ∈ Seam.vertices R := Finset.mem_filter.mpr ⟨Finset.mem_univ _,decide_eq_true hs⟩
    rw [cap] at m
    exact List.mem_toFinset.mp m
  · apply impossible (s r)
    intro v hs
    have rv : R v = false := by
      apply decide_eq_false
      intro h
      obtain ⟨l,hl,vk⟩ := List.mem_flatten.mp (ac.mem_iff.mpr (List.mem_finRange v))
      let a : Face G := ⟨l,List.mem_toFinset.mpr (part.mem_iff.mp (by simp [hl]))⟩
      have eq := (hs a vk).symm.trans (h a vk)
      cases b : s r <;> simp [b] at eq
    have m : v ∈ Seam.vertices (fun v => !R v) := by simp [Seam.vertices,rv]
    rw [cap] at m
    exact List.mem_toFinset.mp m

/-- Every residual relay obstruction uses at least one originally selected
edge removed on one of the actual three paths. This includes a residual
bond at the original level zero. -/
theorem relay_bond_has_removed_edge {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (separate : ¬Disk.AdjacentSquares G)
    {f : Fin n → ℚ} {ab bc' ca : List (Edge G)}
    (loads : ∀ e, load P f e = load P (initial P r) e + toggle P r ab e + toggle P r bc' e + toggle P r ca e)
    (unit : ∀ g, occupancyQ P f g = 1) {s : Face G → Bool} {h : ℚ}
    (yes : ∃ g, s g = true) (no : ∃ g, s g = false)
    (ct : ConnectedSide (fun f => s f = true)) (cf : ConnectedSide (fun f => s f = false))
    (flat : ∀ e : Edge G, s (left G e) ≠ s (right G e) → f (src G e) = h ∧ f (dst G e) = h)
    (zero : charge P s (!s r) = 0) (many : ∀ b, 2 ≤ shoreCount s b A) :
    ∃ e : Edge G, s (left G e) ≠ s (right G e) ∧ selected P r e ∧
      (e ∈ ab ∨ e ∈ bc' ∨ e ∈ ca) := by
  classical
  apply Classical.byContradiction
  intro nope
  have old (e : Edge G) (cross : s (left G e) ≠ s (right G e)) :
      level P r (src G e) = level P r (dst G e) := by
    by_contra diff
    exact nope ⟨e,cross,diff,(relay_crossing P loads flat e cross).mp diff⟩
  let q (v : Fin n) : ℚ := level P r v
  obtain ⟨H,same⟩ := bond_boundary_value s q yes no ct cf (fun e cr => congrArg Nat.cast (old e cr))
  obtain ⟨d,dc⟩ := cut_edge_exists s yes no
  have dk := (same d dc).1
  have old' : BoundaryAt s (level P r) (level P r (src G d)) := by
    intro e cr
    obtain ⟨a,b⟩ := same e cr
    exact ⟨Nat.cast_injective (R := ℚ) (a.trans dk.symm),
      Nat.cast_injective (R := ℚ) (b.trans dk.symm)⟩
  exact no_unchanged_unit_bond P r part ac bc cc ra sq separate old' zero flat unit many

/-- Once an old selected crossing is present, the original directed
circulation has a crossing in both directions. In a missed relay bond
each of these edges is removed by the actual toggles. -/
theorem relay_bond_opposite_removals {f : Fin n → ℚ} {ab bc ca : List (Edge G)}
    (loads : ∀ e, load P f e = load P (initial P r) e + toggle P r ab e + toggle P r bc e + toggle P r ca e)
    {s : Face G → Bool} {h : ℚ}
    (flat : ∀ e : Edge G, s (left G e) ≠ s (right G e) → f (src G e) = h ∧ f (dst G e) = h)
    (starts : ∃ e : Edge G, s (left G e) ≠ s (right G e) ∧ selected P r e) :
    ∀ b : Bool, ∃ e : Edge G, s (tail P e) = b ∧ s (head P e) = !b ∧
      selected P r e ∧ (e ∈ ab ∨ e ∈ bc ∨ e ∈ ca) := by
  classical
  have nn (e : Edge G) : 0 ≤ load P (initial P r) e := by
    unfold initial
    rw [height_load]
    split <;> decide
  have pos (e : Edge G) (sel : selected P r e) : 0 < load P (initial P r) e := by
    unfold initial
    rw [height_load,if_pos sel]
    decide
  intro b
  let q (g : Face G) := decide (s g = b)
  have qb (g : Face G) : q g = true ↔ s g = b := by simp [q]
  apply Classical.byContradiction
  intro bad
  have noExit (e : Edge G) (ep : 0 < load P (initial P r) e)
      (qt : q (tail P e) = true) : q (head P e) = true := by
    have sTail := (qb _).mp qt
    apply Classical.byContradiction
    intro qh
    have sHead : s (head P e) = !b := by
      have hn := mt (qb _).mpr qh
      cases a : s (head P e) <;> cases b <;> simp [a] at hn ⊢
    have sel : selected P r e := by
      unfold initial at ep
      rw [height_load] at ep
      by_contra h
      simp [h] at ep
    have cross : s (left G e) ≠ s (right G e) := by
      intro eq
      have j : s (tail P e) = s (head P e) := by
        cases co : P.part (src G e)
        · simpa [tail,head,co] using eq
        · simpa [tail,head,co] using eq.symm
      rw [sTail,sHead] at j
      cases b <;> simp at j
    exact bad ⟨e,sTail,sHead,sel,(relay_crossing P loads flat e cross).mp sel⟩
  have stays := constant_on_support P (initial P r) nn q noExit
  obtain ⟨e,cross,sel⟩ := starts
  have j := stays e (pos e sel)
  have eq : q (left G e) = q (right G e) := by
    cases co : P.part (src G e)
    · simpa [tail,head,co] using j
    · simpa [tail,head,co] using j.symm
  cases l : s (left G e) <;> cases rr : s (right G e) <;> cases b <;> simp [q,l,rr] at cross eq

theorem old_layer_positive_iff (k : ℕ) (e : Edge G) :
    0 < load P (layerPotential P r k) e ↔ selected P r e ∧
      max (level P r (src G e)) (level P r (dst G e)) = k := by
  have adj : dst G e ∈ G.neighbors (src G e) := adjacent G e.val
  have close : level P r (src G e) ≤ level P r (dst G e)+1 ∧
      level P r (dst G e) ≤ level P r (src G e)+1 := by
    cases co : P.part (src G e)
    · have := level_step r adj co
      omega
    · have hb : P.part (dst G e) = false := by simp [P.cross _ _ adj,co]
      have := level_step r (G.symmetric _ _ adj) hb
      omega
  rw [layer_load]
  unfold selected
  by_cases a : k ≤ level P r (src G e) <;> by_cases b : k ≤ level P r (dst G e) <;>
    simp [a,b] <;> omega

/-- Even a single original integer layer is a circulation. If any edge of
that layer crosses a missed relay bond, a removed edge of the same layer
crosses in each direction. -/
theorem relay_bond_layer_opposite_removals {f : Fin n → ℚ} {ab bc ca : List (Edge G)}
    (loads : ∀ e, load P f e = load P (initial P r) e + toggle P r ab e + toggle P r bc e + toggle P r ca e)
    {s : Face G → Bool} {h : ℚ}
    (flat : ∀ e : Edge G, s (left G e) ≠ s (right G e) → f (src G e) = h ∧ f (dst G e) = h)
    (k : ℕ) {e : Edge G} (cross : s (left G e) ≠ s (right G e)) (sel : selected P r e)
    (band : max (level P r (src G e)) (level P r (dst G e)) = k) (b : Bool) :
    ∃ d : Edge G, s (tail P d) = b ∧ s (head P d) = !b ∧ selected P r d ∧
      max (level P r (src G d)) (level P r (dst G d)) = k ∧ (d ∈ ab ∨ d ∈ bc ∨ d ∈ ca) := by
  classical
  have ep := (old_layer_positive_iff P r k e).mpr ⟨sel,band⟩
  have nn (d : Edge G) : 0 ≤ load P (layerPotential P r k) d := by
    rw [layer_load]
    split <;> norm_num
  let q (g : Face G) := decide (s g = b)
  have qb (g : Face G) : q g = true ↔ s g = b := by simp [q]
  apply Classical.byContradiction
  intro bad
  have noExit (d : Edge G) (dp : 0 < load P (layerPotential P r k) d)
      (qt : q (tail P d) = true) : q (head P d) = true := by
    have sTail := (qb _).mp qt
    apply Classical.byContradiction
    intro qh
    have sHead : s (head P d) = !b := by
      have hn := mt (qb _).mpr qh
      cases a : s (head P d) <;> cases b <;> simp [a] at hn ⊢
    obtain ⟨ds,dk⟩ := (old_layer_positive_iff P r k d).mp dp
    have dc : s (left G d) ≠ s (right G d) := by
      intro eq
      have j : s (tail P d) = s (head P d) := by
        cases co : P.part (src G d)
        · simpa [tail,head,co] using eq
        · simpa [tail,head,co] using eq.symm
      rw [sTail,sHead] at j
      cases b <;> simp at j
    exact bad ⟨d,sTail,sHead,ds,dk,(relay_crossing P loads flat d dc).mp ds⟩
  have j := constant_on_support P (layerPotential P r k) nn q noExit e ep
  have eq : q (left G e) = q (right G e) := by
    cases co : P.part (src G e)
    · simpa [tail,head,co] using j
    · simpa [tail,head,co] using j.symm
  cases l : s (left G e) <;> cases rr : s (right G e) <;> cases b <;> simp [q,l,rr] at cross eq

#print axioms no_unchanged_unit_bond
#print axioms relay_bond_has_removed_edge
#print axioms relay_bond_opposite_removals
#print axioms relay_bond_layer_opposite_removals
end HeZhang.FacialMap.Sphere.Branch222
