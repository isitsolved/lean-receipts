import B26.Maximum

/-! Duality between the two exterior degrees and the number of holes. -/
namespace B26.Fock
open Finset
open scoped ComplexConjugate
noncomputable section
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

lemma wedge_assoc {p : ℕ} {x : State ι} (hx : Degree p x) (y z : State ι) :
    wedge (wedge x y) z = wedge x (wedge y z) := by
  induction p generalizing x with
  | zero => rw [wedge_empty hx,wedge_cl,wedge_empty hx]
  | succ p ih =>
    have h (i : ι) : wedge (wedge (cre i (ann i x)) y) z =
        wedge (cre i (ann i x)) (wedge y z) := by
      rw [cre_wedge_l,cre_wedge_l,ih (ann_deg hx i),cre_wedge_l]
    have e := congrArg (fun f : ι → State ι => ∑ i, f i) (funext h)
    rw [← wedge_lsum,← wedge_lsum,← wedge_lsum,number hx,wedge_singleL,
      wedge_singleL,wedge_singleL] at e
    exact smul_right_injective _ (by positivity : ((p+1:ℕ) : ℝ) ≠ 0) e

lemma wedge_swap {p q : ℕ} {x y : State ι} (hx : Degree p x) (hy : Degree q y) :
    wedge x y = ((-1:ℝ)^(p*q)) • wedge y x := by
  induction p generalizing x with
  | zero =>
    rw [wedge_empty hx,zero_mul,pow_zero,one_smul]
    funext s
    rw [wedge,sum_eq_single s]
    · simp [sign,phase,mul_comm]
    · intro t ht hn
      have hne : (s \ t).card ≠ 0 := by
        intro hz
        exact hn (Subset.antisymm (mem_powerset.mp ht)
          (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hz)))
      simp [hx _ hne]
    · simp
  | succ p ih =>
    have h (i : ι) : wedge (cre i (ann i x)) y =
        ((-1:ℝ)^((p+1)*q)) • wedge y (cre i (ann i x)) := by
      rw [cre_wedge_l,ih (ann_deg hx i),cre_wedge_r hy,smul_smul,
        Nat.succ_mul,pow_add,mul_assoc,← mul_pow,neg_one_mul,neg_neg,one_pow,mul_one]
      rw [← Complex.coe_smul,cre_scale,Complex.coe_smul]
    have e := congrArg (fun f : ι → State ι => ∑ i, f i) (funext h)
    rw [← wedge_lsum,← smul_sum,← wedge_rsum,number hx,wedge_singleL,wedge_singleR,
      smul_comm ((-1:ℝ)^((p+1)*q))] at e
    exact smul_right_injective _ (by positivity : ((p+1:ℕ) : ℝ) ≠ 0) e

theorem Bound.swap {p q : ℕ} {B : ℝ} (h : Bound ι p q B) : Bound ι q p B := by
  intro x y hx hy
  rw [wedge_swap hx hy,sq_scale,pow_right_comm,neg_sq,one_pow,one_pow,one_mul,
    mul_right_comm B]
  exact h y x hy hx

/-- The conjugate-linear Hodge star in the ordered determinant basis. -/
def holes (x : State ι) : State ι := fun s => sign sᶜ s * conj (x sᶜ)

lemma holes_degree {p q : ℕ} (hd : Fintype.card ι = p + q)
    {x : State ι} (hx : Degree p x) : Degree q (holes x) := by
  intro s hs
  have := card_le_univ s
  simp [holes,hx sᶜ (by rw [card_compl]; omega)]

lemma holes_sq (x : State ι) : sq (holes x) = sq x := by
  rw [sq_eq,sq_eq]
  refine Fintype.sum_bijective (fun s : Finset ι => sᶜ)
    (Function.Involutive.bijective compl_compl) _ _ fun s => ?_
  simp [holes,sign,phase,norm_prod]

lemma volume_right (x y : State ι) : (wedge x (holes y) univ).re = ip x y := by
  rw [ip_comm,wedge,powerset_univ,Complex.re_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [← compl_eq_univ_sdiff,holes,compl_compl]
  have h : sign s sᶜ * sign s sᶜ = 1 := by
    simp [sign,← prod_mul_distrib,phase_sq]
  congr 1
  rw [mul_mul_mul_comm,h,one_mul,mul_comm]

lemma volume_left (x y : State ι) : (wedge x y univ).re = ip (holes x) y := by
  rw [wedge,powerset_univ,Complex.re_sum,ip]
  refine Fintype.sum_bijective (fun s : Finset ι => sᶜ)
    (Function.Involutive.bijective compl_compl) _ _ fun s => ?_
  rw [← compl_eq_univ_sdiff]
  simp [holes,sign,phase]

lemma volume_cycle {p : ℕ} {x : State ι} (hx : Degree p x) (y z : State ι) :
    ip (wedge x y) z = ip (holes x) (wedge y (holes z)) := by
  rw [← volume_right, wedge_assoc hx,volume_left]

/-- In a fixed ambient space cyclically permute the three exterior degrees. -/
theorem Bound.cycle {p q r : ℕ} {B : ℝ} (h : Bound ι q r B)
    (hd : Fintype.card ι = p+q+r) (hb : 0 ≤ B) : Bound ι p q B := by
  intro x y hx hy
  have h1 := h y _ hy (holes_degree hd (wedge_deg hx hy))
  have h2 := ip_sq (holes x) (wedge y (holes (wedge x y)))
  rw [← volume_cycle hx,holes_sq] at h2
  rw [holes_sq] at h1
  rcases (sq_nn (wedge x y)).eq_or_lt with he | he
  · rw [← he]; exact mul_nonneg (mul_nonneg hb (sq_nn _)) (sq_nn _)
  apply le_of_mul_le_mul_right _ he
  rw [← pow_two]
  refine h2.trans ?_
  exact (mul_le_mul_of_nonneg_left h1 (sq_nn x)).trans_eq (by ring)

end
end B26.Fock
