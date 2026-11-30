import HohnCommon
import Mathlib.Algebra.GCDMonoid.Finset

namespace HohnGraph
open Finset

/-- Primitive positive integral radii have collective gcd one. -/
private theorem gcd_valid {r : Radii} (h : SourceValid r) : univ.gcd r = 1 := by
  by_contra hn
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hn
  obtain ⟨i,hi⟩ := h.primitive p hp
  exact hi (hd.trans (gcd_dvd (mem_univ i)))

private theorem curv_total_pos {r : Radii} (h : SourceValid r) : 0 < ∑ i, curvature r i := by
  apply Finset.sum_pos (fun i _ => ?_) univ_nonempty
  change 0 < 1/(r i:ℚ)
  have := h.pos i
  positivity

/-- A rational curvature ray has at most one primitive positive integral radius row. -/
theorem normalized_unique {r q : Radii} (hr : SourceValid r) (hq : SourceValid q)
    (same : ∀ i, curvature r i / (∑ j, curvature r j) = curvature q i / (∑ j, curvature q j)) :
    r = q := by
  let R := ∑ j, curvature r j
  let Q := ∑ j, curvature q j
  have pr : 0 < R := curv_total_pos hr
  have pq : 0 < Q := curv_total_pos hq
  have ratios (i : Fin 4) : (r i:ℚ) = q i * (Q/R) := by
    have e := same i
    change 1/(r i:ℚ)/R = 1/(q i:ℚ)/Q at e
    have hri : (r i:ℚ)≠0 := by exact_mod_cast (hr.pos i).ne'
    have hqi : (q i:ℚ)≠0 := by exact_mod_cast (hq.pos i).ne'
    field_simp [hri,hqi,pr.ne',pq.ne'] at e ⊢
    linarith
  have mult (i : Fin 4) : r i * q 0 = q i * r 0 := by
    exact_mod_cast (show (r i:ℚ) * q 0 = (q i:ℚ) * r 0 by rw [ratios i,ratios 0]; ring)
  have g := congrArg (fun f : Fin 4 → ℕ => univ.gcd f) (funext mult)
  simp only [Finset.gcd_mul_right, gcd_valid hr, gcd_valid hq, normalize_eq, one_mul] at g
  funext i
  have hi := mult i
  rw [g] at hi
  exact Nat.eq_of_mul_eq_mul_right (hr.pos 0) hi

/-- Orthogonality of a normalized real null ray determines every normalized
curvature. The sum of four squared differences must vanish. -/
theorem boundary_normalized {r : Radii} (hr : SourceValid r) (w : Fin 4 → ℝ)
    (hw : ∑ i, w i = 1) (hw2 : ∑ i, (w i)^2 = 1)
    (ho : ∑ i, (curvature r i:ℝ)*w i = 0) :
    ∀ i, 3*(curvature r i:ℝ)/(∑ j, (curvature r j:ℝ)) = 1 - w i := by
  let x (i : Fin 4) := (curvature r i:ℝ)
  let S := ∑ j, x j
  have sx : (∑ j, x j) = S := rfl
  have sp : 0<S := by
    change 0 < ∑ j, (curvature r j:ℝ)
    exact_mod_cast curv_total_pos hr
  have eq : S^2 = 3*∑ j, (x j)^2 := by
    dsimp [S,x]
    exact_mod_cast hr.descartes
  change (∑ i, x i*w i) = 0 at ho
  have sum0 : ∑ i, (S-3*x i-S*w i)^2 = 0 := by
    simp only [Fin.sum_univ_four] at sx hw hw2 eq ho ⊢
    linear_combination -3*eq - 2*S^2*hw + S^2*hw2 + 6*S*ho - 6*S*sx
  intro i
  have sq0 := (sum_eq_zero_iff_of_nonneg (fun i (_ : i ∈ univ) => sq_nonneg (S-3*x i-S*w i))).mp sum0 i (mem_univ _)
  have eq0 : S-3*x i-S*w i=0 := by simpa using sq0
  change 3*x i/S = 1-w i
  apply (div_eq_iff sp.ne').mpr
  linarith

/-- Two integral configurations annihilated by one real boundary ray coincide. -/
theorem boundary_unique {r q : Radii} (hr : SourceValid r) (hq : SourceValid q) (w : Fin 4 → ℝ)
    (hw : ∑ i, w i = 1) (hw2 : ∑ i, (w i)^2 = 1)
    (ho : ∑ i, (curvature r i:ℝ)*w i = 0)
    (ho' : ∑ i, (curvature q i:ℝ)*w i = 0) : r=q := by
  apply normalized_unique hr hq
  intro i
  have e := (boundary_normalized hr w hw hw2 ho i).trans
    (boundary_normalized hq w hw hw2 ho' i).symm
  exact_mod_cast (show (curvature r i:ℝ) / (∑ j, (curvature r j:ℝ)) =
      (curvature q i:ℝ) / (∑ j, (curvature q j:ℝ)) by linear_combination e/3)

/-- An annihilating boundary ray rules out arbitrarily large primitive initiators. -/
theorem boundary_obstruction (w : Fin 4 → ℝ) (hw : ∑ i, w i = 1) (hw2 : ∑ i, (w i)^2 = 1)
    (large : ∀ M : ℕ, ∃ r : Radii, SourceValid r ∧ (∀ i, M < r i) ∧
      ∑ i, (curvature r i:ℝ)*w i = 0) : False := by
  obtain ⟨r,hr,_,ho⟩ := large 0
  obtain ⟨q,hq,hm,ho'⟩ := large (r 0)
  have h := boundary_unique hr hq w hw hw2 ho ho'
  subst q
  exact (Nat.lt_irrefl _) (hm 0)

#print axioms boundary_obstruction
#print axioms boundary_normalized
#print axioms normalized_unique
end HohnGraph
