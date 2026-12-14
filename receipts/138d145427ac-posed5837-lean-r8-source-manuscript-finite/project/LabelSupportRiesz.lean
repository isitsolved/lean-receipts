import LabelSupportDual

/-! §7. A discrete substitute for integration against squared trigonometric
polynomials. In the Riesz product application the frequencies are subset
sums of the dissociated family. No uniqueness of signed representations is
required. -/
noncomputable section
namespace Trinomial.LabelSupport
open Finset
open scoped ComplexConjugate Classical
variable {I J G : Type} [Fintype I] [Fintype J] [AddCommGroup G]
  {g : I → G} {x : I → ℂ} {w : ℝ} {v : J → G}

def convolution (g : I → G) (x : I → ℂ) (v : J → G) (z : J → ℂ) (t : G) :=
  ∑ j, ∑ i, if g i + v j = t then x i * z j else 0

lemma evaluate_conv (z : J → ℂ) {D : Finset G} (hD : ∀ i j, g i + v j ∈ D)
    (f : G → ℂ) : (∑ t ∈ D, convolution g x v z t * f t) =
    ∑ j, ∑ i, x i * z j * f (g i + v j) := by
  simp only [convolution,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  simp [ite_mul,hD]

omit [Fintype J] in
lemma conv_entry (hf : flat g (autocorr x) (w:ℂ)) (hv : Function.Injective v)
    (z : J → ℂ) (j l : J) :
    (∑ i, ∑ k, x i * z j * conj (if g k + v l = g i + v j then x k * z l else 0)) =
    if j = l then (w:ℂ) * (‖z j‖:ℂ)^2 else 0 := by
  calc
    _ = (∑ i, ∑ k, if g i - g k = v l - v j then autocorr x i k else 0) *
        (z j * conj (z l)) := by
      simp only [sum_mul]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro k _
      have he : g i - g k = v l - v j ↔ g k + v l = g i + v j := by
        rw [sub_eq_sub_iff_add_eq_add,add_comm (v l),eq_comm]
      rw [he]
      split <;> simp [autocorr]
      ring
    _ = _ := by
      rw [hf,sub_eq_zero,hv.eq_iff]
      by_cases h : j = l
      · subst l
        simp [Complex.mul_conj']
      · simp [h,Ne.symm h]

theorem convolution_energy (hf : flat g (autocorr x) (w:ℂ)) (hv : Function.Injective v)
    (z : J → ℂ) {D : Finset G} (hD : ∀ i j, g i + v j ∈ D) :
    (∑ t ∈ D, ‖convolution g x v z t‖^2) = w * ∑ j, ‖z j‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_mul,Complex.ofReal_sum,Complex.ofReal_pow,← Complex.mul_conj']
  rw [evaluate_conv z hD (fun t => conj (convolution g x v z t)),mul_sum]
  apply sum_congr rfl
  intro j _
  simp only [convolution,map_sum,mul_sum]
  rw [sum_comm]
  simp only [conv_entry hf hv z j]
  simp [Complex.mul_conj']

/-- The squared modulus of the constant coefficient of X Z Z* is bounded
by w times the squared energy of Z, for arbitrary distinct frequencies. -/
theorem riesz_bound (hf : flat g (autocorr x) (w:ℂ)) (hv : Function.Injective v)
    (z : J → ℂ) :
    ‖∑ j, convolution g x v z (v j) * conj (z j)‖^2 ≤ w * (∑ j, ‖z j‖^2)^2 := by
  let D := (univ.image v) ∪ (univ.image (fun a : I × J => g a.1 + v a.2))
  have hd (i : I) (j : J) : g i + v j ∈ D :=
    mem_union.mpr (.inr (mem_image.mpr ⟨(i,j),mem_univ _,rfl⟩))
  have hvd : (∑ j, ‖convolution g x v z (v j)‖^2) ≤ w * ∑ j, ‖z j‖^2 := by
    rw [← convolution_energy hf hv z hd,← sum_image (f:=fun a => ‖convolution g x v z a‖^2) hv.injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_union_left) fun _ _ _ => sq_nonneg _
  have hn : ‖∑ j, convolution g x v z (v j) * conj (z j)‖ ≤
      ∑ j, ‖convolution g x v z (v j)‖ * ‖z j‖ := by
    simpa [norm_mul] using norm_sum_le univ (fun j => convolution g x v z (v j) * conj (z j))
  refine ((sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hn)).mpr hn).trans ?_
  refine (sum_mul_sq_le_sq_mul_sq univ _ _).trans ?_
  rw [sq (∑ j, ‖z j‖^2),← mul_assoc]
  exact mul_le_mul_of_nonneg_right hvd (sum_nonneg fun _ _ => sq_nonneg _)

#print axioms riesz_bound

/-- Even when a frequency admits several signed representations, each
source subset has at most one matching target subset. -/
theorem matching_mass (hv : Function.Injective v) (a : G) (b : ℝ) (hb : 0 ≤ b) :
    (∑ k, ∑ j, if a + v k = v j then b else 0) ≤ (Fintype.card J:ℝ)*b := by
  have H (k : J) : (∑ j, if a + v k = v j then b else 0) ≤ b := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    apply mul_le_of_le_one_left hb
    norm_cast
    apply card_le_one.mpr
    intro i hi j hj
    exact hv ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
  simpa using sum_le_sum (s:=univ) (fun k _ => H k)

theorem absolute_mass (hg : Function.Injective g) (hf : flat g (autocorr x) (w:ℂ))
    (hx : ∀ i, 1 ≤ ‖x i‖) (hv : Function.Injective v) :
    (∑ i, ∑ k, ∑ j, if g i + v k = v j then ‖x i‖ else 0) ≤ (Fintype.card J:ℝ)*w := by
  refine le_trans (sum_le_sum (s:=univ) (fun i _ => matching_mass hv (g i) ‖x i‖ (norm_nonneg _))) ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (support_bounds hg hf hx).2 (by positivity)

variable [DecidableEq I] {S : Finset I}

def subsetFreq (g : I → G) (S : Finset I) (A : S.powerset) := ∑ i ∈ A.val, g i

omit [Fintype I] in
theorem distinct_subsets (hd : dissociated g S) : Function.Injective (subsetFreq g S) := by
  intro A B he
  have ha := mem_powerset.mp A.property
  have hb := mem_powerset.mp B.property
  let f := fun i => (if i ∈ A.val then (1:ℤ) else 0) - (if i ∈ B.val then (1:ℤ) else 0)
  have h1 (i : I) (_hi : i ∈ S) : -1 ≤ f i ∧ f i ≤ 1 := by
    dsimp [f]; split <;> split <;> decide
  have h0 : (∑ i ∈ S, f i • g i) = 0 := by
    simp only [f,sub_smul,ite_smul,one_smul,zero_smul,sum_sub_distrib]
    rw [← sum_filter,← sum_filter,filter_mem_eq_inter,filter_mem_eq_inter,
      inter_eq_right.mpr ha,inter_eq_right.mpr hb,sub_eq_zero]
    exact he
  apply Subtype.ext
  ext i
  by_cases hi : i ∈ S
  · have h := hd f h1 h0 i hi
    dsimp [f] at h
    split at h <;> split at h <;> simp_all only [iff_true,true_iff] <;> omega
  · exact iff_of_false (fun h => hi (ha h)) (fun h => hi (hb h))

def subsetAmp (u : I → ℂ) (S : Finset I) (A : S.powerset) := ∏ i ∈ A.val, u i

omit [Fintype I] [DecidableEq I] in
theorem subset_energy (u : I → ℂ) (S : Finset I) :
    (∑ A : S.powerset, ‖subsetAmp u S A‖^2) = ∏ i ∈ S, (1 + ‖u i‖^2) := by
  rw [prod_one_add, sum_subtype S.powerset (p:=fun A => A ∈ S.powerset) (fun _ => Iff.rfl)]
  simp only [subsetAmp,norm_prod,prod_pow]
  infer_instance

theorem riesz_product_bound (hf : flat g (autocorr x) (w:ℂ)) (hd : dissociated g S)
    (u : I → ℂ) :
    ‖∑ A : S.powerset, convolution g x (subsetFreq g S) (subsetAmp u S)
      (subsetFreq g S A) * conj (subsetAmp u S A)‖^2 ≤
      w * (∏ i ∈ S, (1 + ‖u i‖^2))^2 := by
  rw [← subset_energy]
  exact riesz_bound hf (distinct_subsets hd) (subsetAmp u S)

#print axioms absolute_mass
#print axioms riesz_product_bound
end Trinomial.LabelSupport
