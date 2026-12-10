import HeZhangSphere.Branch330IntegerBackbone

namespace HeZhang.FacialMap.Sphere.Branch330

open Site Fold Branch600
variable {n : ℕ} {G : Map n}

/-- The indicator of one repaired integer section. -/
noncomputable def integerSection (f : Fin n → ℚ) (h : ℕ) : Fin n → ℚ :=
  indicator (fun x => decide ((h : ℚ) ≤ f x))

theorem integer_section_levels (P : Bipartition G) {f : Fin n → ℚ}
    (bin : Binary P f) {a : Edge G} {i j : ℕ}
    (hi : 0 < load P (integerSection f i) a)
    (hj : 0 < load P (integerSection f j) a) : i = j := by
  have one (x y : Fin n) (gap : f x-f y = 0 ∨ f x-f y = 1)
      (first : 0 < integerSection f i x - integerSection f i y)
      (second : 0 < integerSection f j x - integerSection f j y) : i = j := by
    have order {k : ℕ} (pos : 0 < integerSection f k x - integerSection f k y) :
        f y < (k : ℚ) ∧ (k : ℚ) ≤ f x := by
      by_cases hx : (k : ℚ) ≤ f x <;> by_cases hy : (k : ℚ) ≤ f y
      · simp [integerSection,indicator,hx,hy] at pos
      · exact ⟨lt_of_not_ge hy,hx⟩
      · norm_num [integerSection,indicator,hx,hy] at pos
      · simp [integerSection,indicator,hx,hy] at pos
    obtain ⟨iY,iX⟩ := order first
    obtain ⟨jY,jX⟩ := order second
    have le {k l : ℕ} (ky : f y < (k : ℚ)) (lx : (l : ℚ) ≤ f x) : l ≤ k := by
      by_cases nl : l ≤ k
      · exact nl
      exfalso
      have gap' : ((k : ℚ)+1) ≤ (l : ℚ) := by exact_mod_cast Nat.succ_le_of_lt (Nat.lt_of_not_ge nl)
      rcases gap with z|o <;> linarith
    exact Nat.le_antisymm (le jY iX) (le iY jX)
  cases color : P.part (src G a)
  · exact one (src G a) (dst G a) (by simpa [load,color] using bin a)
      (by simpa [load,color] using hi) (by simpa [load,color] using hj)
  · exact one (dst G a) (src G a) (by simpa [load,color] using bin a)
      (by simpa [load,color] using hi) (by simpa [load,color] using hj)

theorem integer_section_retains (P : Bipartition G) {f : Fin n → ℚ} (bin : Binary P f)
    {h : ℕ} {e : Edge G} (pos : 0 < load P (integerSection f h) e) : e ∈ supp P f := by
  have pair := indicator_subsupport_of_binary P bin (h : ℤ)
  apply pair.2
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  simpa [integerSection] using pos

/-- In a fixed band the repaired integer section and the original
distance section agree on every arc of that band. -/
theorem integer_section_unchanged (P : Bipartition G) (r : Face G)
    {f : Fin n → ℚ} {g : Face G} {h : ℕ}
    (fixed : ∀ x ∈ g.val, f x = initial P r x) {e : Edge G} (ge : g ∈ sides e) :
    load P (integerSection f h) e = load P (layerPotential P r h) e := by
  obtain ⟨es,ed⟩ := side_contains ge
  have agree {v : Fin n} (vg : v ∈ g.val) :
      integerSection f h v = layerPotential P r h v := by
    simp only [integerSection,indicator,layerPotential,decide_eq_true_eq]
    rw [fixed v vg]
    by_cases hv : h ≤ level P r v
    · have cast : (h : ℚ) ≤ initial P r v := by change (h : ℚ) ≤ (level P r v : ℚ); exact_mod_cast hv
      simp [cast,hv]
    · have cast : ¬ (h : ℚ) ≤ initial P r v := by change ¬ (h : ℚ) ≤ (level P r v : ℚ); exact_mod_cast hv
      simp [cast,hv]
  unfold load
  rw [agree es,agree ed]

theorem integral_corner_rim_level_le (P : Bipartition G) (r : Face G)
    {g : Face G} {h : ℕ} (gh : height P r (corner g) = 6*h)
    {v : Fin n} (vg : v ∈ g.val) : level P r v ≤ h := by
  have rad := height_of_radius P r vg
  rw [gh] at rad
  unfold level
  cases c : P.part v <;> simp [phase,c] at rad <;> omega

/-- A different integer section cannot remove an edge used by the
directed return path of the current section. -/
theorem return_path_avoids_all_sections (P Q : Bipartition G)
    (orient : Q = P ∨ Q = reverseMainOrientation P) {f : Fin n → ℚ} (bin : Binary P f)
    {m : ℕ} (removed : Fin m → Edge G)
    (hit : ∀ i, 0 < load P (integerSection f (i.val+1)) (removed i)) (i : Fin m) :
    Relation.ReflTransGen
      (fun a b => ∃ e ∈ supp P f, (∀ j, e ≠ removed j) ∧ tail Q e = a ∧ head Q e = b)
      (head Q (removed i)) (tail Q (removed i)) := by
  have here : 0 < load P (indicator (fun x => decide ((((i.val+1 : ℕ) : ℤ) : ℚ) ≤ f x))) (removed i) := by
    simpa [integerSection] using hit i
  apply (return_path_in_integer_section P Q orient bin ((i.val+1 : ℕ) : ℤ) here).mono
  intro a b e
  obtain ⟨e,apart,atI,ea,eb⟩ := e
  have eI : 0 < load P (integerSection f (i.val+1)) e := by simpa [integerSection] using atI
  refine ⟨e,integer_section_retains P bin eI,?_,ea,eb⟩
  intro j hj
  have eJ : 0 < load P (integerSection f (j.val+1)) e := hj.symm ▸ hit j
  have ij : i = j := Fin.ext (Nat.succ_inj.mp (integer_section_levels P bin eI eJ))
  exact apart (ij.symm ▸ hj)

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.integer_section_levels
#print axioms HeZhang.FacialMap.Sphere.Branch330.integer_section_unchanged
#print axioms HeZhang.FacialMap.Sphere.Branch330.return_path_avoids_all_sections
