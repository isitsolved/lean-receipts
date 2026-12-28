import Prizmic
import Boundary

/-!
The lower bound and equality condition restricted to the two degree
classes appearing in the conjecture. The eleven witnesses themselves
have three distinct degrees and lie outside this restriction.
-/

noncomputable section
namespace Prizmic

theorem weight_symm (x y : ℕ) : weight x y = weight y x := by
  unfold weight
  rw [add_comm ((x:ℝ)^2),add_comm (x:ℝ)]

theorem g_strict {a b : ℕ} (h : a < b) : 0 < g a b := by
  have hlt : (a:ℝ) < (b:ℝ) := by exact_mod_cast h
  have hb : (0:ℝ) < b := lt_of_le_of_lt (Nat.cast_nonneg _) hlt
  unfold g weight
  apply sub_pos.mpr
  apply (lt_div_iff₀ (by positivity)).mpr
  apply Real.lt_sqrt_of_sq_lt
  rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hlt.ne)]

theorem two_class_sum {n R : ℕ} {E : Edges} (hR : 2 ≤ R)
    (ht : TwoClass n R E) (es : Edges)
    (he : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) :
    (es.map fun e => weight (degree E e.1) (degree E e.2)).sum =
      (es.length:ℝ) / Real.sqrt 2 +
      (boundary (low R E (List.range n)) es:ℝ) * g (R-1) (R+1) := by
  induction es with
  | nil => simp [boundary]
  | cons p es ih =>
    obtain ⟨x,y⟩ := p
    obtain ⟨hxy,hy⟩ : x < y ∧ y < n := he (x,y) (by simp)
    have hx := Nat.lt_trans hxy hy
    specialize ih (fun e h => he e (by simp [h]))
    have hw : weight (degree E x) (degree E y) = 1 / Real.sqrt 2 +
        ((if x ∈ low R E (List.range n) ↔ y ∈ low R E (List.range n)
          then 0 else 1 : ℕ) : ℝ) * g (R-1) (R+1) := by
      simp only [low_mem hx, low_mem hy]
      have hne : R+1 ≠ R-1 := by omega
      have hlo : 0 < R-1 := by omega
      rcases ht x hx with lx|hx' <;> rcases ht y hy with ly|hy'
      · simp [lx,ly,weight_diag _ hlo]
      · simp [lx,hy',hne,g]
      · rw [weight_symm]
        simp [hx',ly,hne,g]
      · simp [hx',hy',weight_diag _ (Nat.succ_pos R)]
    simp only [List.map_cons,List.sum_cons,List.length_cons,boundary,
      Nat.cast_add,Nat.cast_one]
    rw [hw,ih]
    ring

/-- Any graph confined to the two predicted degrees does satisfy the
predicted lower bound. Equality means exactly two edges across the classes. -/
theorem two_class_optimality {n m r s R : ℕ} {E : Edges}
    (h : (EvenRange n m r s ∧ R=r) ∨ (OddRange n m r s ∧ R=r+1))
    (hv : Valid n m E) (ht : TwoClass n R E) :
    predicted m R ≤ dso E ∧
      (dso E = predicted m R ↔ boundary (low R E (List.range n)) E = 2) := by
  have hR : 2 ≤ R := by
    unfold EvenRange OddRange at h
    omega
  have hn := two_class_boundary h hv ht
  have hp : 0 < g (R-1) (R+1) := g_strict (by omega)
  have hw : dso E = (m:ℝ) / Real.sqrt 2 +
      (boundary (low R E (List.range n)) E:ℝ) * g (R-1) (R+1) := by
    unfold dso ends
    rw [List.map_map]
    have hs := two_class_sum hR ht E hv.2.2.1
    rw [hv.1] at hs
    exact hs
  rw [hw,predicted]
  constructor
  · exact add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hp.le) _
  · constructor
    · intro heq
      have hc := mul_right_cancel₀ hp.ne' (add_left_cancel heq)
      exact_mod_cast hc
    · intro hc
      rw [hc]
      norm_num

end Prizmic
end

#print axioms Prizmic.two_class_optimality
