import ScaledCost

/-!
For R ≥ 10 the edge budget leaves only the standard strict
low-high edges and forces every degree to be at least three.
-/
noncomputable section
namespace Prizmic

theorem gap_budget {R a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : cost R a b ≤ 1) :
    (2 * (R:ℝ)^2 - 1) * ((b:ℝ)-a)^2 ≤ 4*((a:ℝ)+b)^2 := by
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  have h := (div_le_iff₀ (by positivity)).mp ((cost_bounds R ha hb).1.trans hc)
  linarith only [h]

theorem ratio_bound {R a b : ℕ} (hR : 10 ≤ R) (ha : 0 < a) (hb : 0 < b)
    (hc : cost R a b ≤ 1) : 3*b < 4*a := by
  have hr : (10:ℝ) ≤ R := by exact_mod_cast hR
  have hm : (199:ℝ) ≤ 2 * (R:ℝ)^2 - 1 := by nlinarith [sq_nonneg ((R:ℝ)-10)]
  have hg := (mul_le_mul_of_nonneg_right hm (sq_nonneg ((b:ℝ)-a))).trans
    (gap_budget ha hb hc)
  by_contra! h
  have h' : (4:ℝ)*a ≤ 3*b := by exact_mod_cast h
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  have h₁ : (a:ℝ)+b ≤ 7*((b:ℝ)-a) := by linarith only [h']
  have h₂ := pow_le_pow_left₀ (by positivity) h₁ 2
  have h₃ : (0:ℝ) < (b:ℝ)-a := by linarith only [ha',h']
  linarith only [h₂, hg, pow_pos h₃ 2]

/-- A mixed edge leaving the low set cannot rise by three or more. -/
theorem jump_bound {R a b : ℕ} (hR : 10 ≤ R) (ha : 0 < a) (hb : 0 < b)
    (hlo : a < R) (hc : cost R a b ≤ 1) : b ≤ a+2 := by
  by_contra! h
  have hr : (10:ℝ) ≤ R := by exact_mod_cast hR
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  have h₁ : (a:ℝ)+1 ≤ R := by exact_mod_cast (by omega : a+1 ≤ R)
  have h₂ : (3:ℝ) ≤ (b:ℝ)-a := by
    have h' : (a:ℝ)+3 ≤ b := by exact_mod_cast (by omega : a+3 ≤ b)
    linarith only [h']
  have hx : (3:ℝ)*((a:ℝ)+b) ≤ (2*(R:ℝ)+1)*((b:ℝ)-a) := by
    linarith only [mul_le_mul_of_nonneg_left h₂ (show (0:ℝ) ≤ (R:ℝ)-1 by
      linarith only [hr]), h₁]
  have hy := pow_le_pow_left₀ (by positivity) hx 2
  have hz : 4*(2*(R:ℝ)+1)^2 < 9*(2*(R:ℝ)^2-1) := by
    linarith only [sq_nonneg ((R:ℝ)-10), hr]
  have hd : (0:ℝ) < (b:ℝ)-a := by linarith only [h₂]
  linarith only [mul_lt_mul_of_pos_right hz (pow_pos hd 2), hy, gap_budget ha hb hc]

theorem permitted_span {R n m : ℕ} {E : Edges} (hR : 10 ≤ R)
    (hv : Valid n m E) (hc : dso E ≤ predicted m R) {p : Edge} (hp : p ∈ ends E)
    (hs : straddles R p.1 p.2 = 1) :
    (p.1 = R-1 ∧ p.2 = R+1) ∨ (p.2 = R-1 ∧ p.1 = R+1) := by
  have hb := edge_budget (R:=R) (by omega) hv hc hp
  obtain ⟨hx,hy⟩ := ends_positive hp
  unfold straddles at hs
  split at hs
  · next h =>
      rcases h with h|h
      · have := jump_bound hR hx hy h.1 hb
        omega
      · rw [cost_symm] at hb
        have := jump_bound hR hy hx h.1 hb
        omega
  · omega

private theorem small_constant {R n m d : ℕ} {E : Edges} (hR : 10 ≤ R)
    (hv : Valid n m E) (hc : dso E ≤ predicted m R) (hd : d ≤ 2)
    {x y : ℕ} (w : Walk E x y) : degree E x = d ↔ degree E y = d := by
  induction w with
  | refl => exact Iff.rfl
  | rev _ ih => exact ih.symm
  | join _ _ ih jh => exact ih.trans jh
  | @edge x y h =>
    have hp : (degree E x, degree E y) ∈ ends E :=
      List.mem_map.mpr ⟨(x,y),h,rfl⟩
    have hb := edge_budget (R:=R) (by omega) hv hc hp
    obtain ⟨hx,hy⟩ := ends_positive hp
    have h₁ := ratio_bound hR hx hy hb
    rw [cost_symm] at hb
    have h₂ := ratio_bound hR hy hx hb
    dsimp only at h₁ h₂
    omega

theorem minimum_degree {R n m : ℕ} {E : Edges} (hR : 10 ≤ R)
    (hv : Valid n m E) (hc : dso E ≤ predicted m R) (hm : n < m)
    {x : ℕ} (hx : x < n) : 3 ≤ degree E x := by
  by_contra! hs
  have h' : ∀ y < n, degree E y ≤ 2 := by
    intro y hy
    have he := (small_constant hR hv hc (d:=degree E x) (by omega)
      (hv.2.2.2 x hx y hy)).mp rfl
    omega
  have hvol : ∀ vs : List ℕ, (∀ v ∈ vs, v < n) → volume vs E ≤ 2*vs.length := by
    intro vs
    induction vs with
    | nil => simp [volume]
    | cons v vs ih =>
      intro h
      specialize ih (fun y hy => h y (by simp [hy]))
      have hy := h' v (h v (by simp))
      simp only [volume,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
      omega
  specialize hvol (List.range n) (fun _ h => List.mem_range.mp h)
  rw [handshake hv.2.2.1, hv.1, List.length_range] at hvol
  omega

end Prizmic
end

#print axioms Prizmic.ratio_bound
#print axioms Prizmic.jump_bound
#print axioms Prizmic.permitted_span
#print axioms Prizmic.minimum_degree
