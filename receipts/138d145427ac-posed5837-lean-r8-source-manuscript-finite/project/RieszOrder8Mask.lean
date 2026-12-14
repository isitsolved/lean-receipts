import LabelSupportLinear
import RieszOrder8

/-! §7. Damping each differing sign by a factor t is a convex
combination of leaving the phase alone and negating it. Iterating
on the finite support gives the Riesz bound on the diameter. -/
noncomputable section
namespace Trinomial.LabelSupport
open Finset
open scoped ComplexConjugate Classical
variable {I G : Type} [Fintype I] [DecidableEq I] [AddCommGroup G]
  {g : I → G} {x : I → ℂ} {w : ℝ} {S : Finset I}

def deltaSize (D A B : Finset I) :=
  (D ∩ (A \ B)).card + (D ∩ (B \ A)).card

def atom (g : I → G) (x u : I → ℂ) (i : I) (A B : Finset I) :=
  if g i + (∑ j ∈ B, g j) = ∑ j ∈ A, g j then
    x i * (∏ j ∈ B, u j) * conj (∏ j ∈ A, u j)
  else 0

def mask (g : I → G) (x u : I → ℂ) (S D : Finset I) (z : ℂ) :=
  ∑ A ∈ S.powerset, ∑ B ∈ S.powerset, ∑ i, atom g x u i A B * z^deltaSize D A B

def flipAt (u : I → ℂ) (i j : I) := (if j=i then (-1:ℂ) else 1) * u j

omit [Fintype I] in
lemma flip_prod (u : I → ℂ) (i : I) (A : Finset I) :
    (∏ j ∈ A, flipAt u i j) = (if i ∈ A then (-1:ℂ) else 1) * ∏ j ∈ A, u j := by
  simp only [flipAt,prod_mul_distrib,prod_ite_eq']

omit [Fintype I] in
lemma atom_interpolate (u : I → ℂ) {i : I} {D : Finset I} (hi : i ∉ D)
    (A B : Finset I) (j : I) (z : ℂ) :
    atom g x u j A B * z^deltaSize (insert i D) A B =
    ((1+z)/2) * (atom g x u j A B * z^deltaSize D A B) +
    ((1-z)/2) * (atom g x (flipAt u i) j A B * z^deltaSize D A B) := by
  unfold atom
  split
  · rw [flip_prod,flip_prod,map_mul]
    have hA : i ∉ D ∩ (A \ B) := fun h => hi (mem_inter.mp h).1
    have hB : i ∉ D ∩ (B \ A) := fun h => hi (mem_inter.mp h).1
    have eq (T : Finset I) : insert i D ∩ T =
        if i ∈ T then insert i (D ∩ T) else D ∩ T := by
      split <;> ext k <;> simp only [mem_insert,mem_inter] <;> grind
    simp only [deltaSize,eq]
    by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;>
      simp [ha,hb,card_insert_of_notMem,hA,hB,pow_add,pow_succ] <;> ring
  · ring

lemma mask_interpolate (g : I → G) (x u : I → ℂ) (S : Finset I)
    {i : I} {D : Finset I} (hi : i ∉ D) (z : ℂ) :
    mask g x u S (insert i D) z = ((1+z)/2)*mask g x u S D z +
      ((1-z)/2)*mask g x (flipAt u i) S D z := by
  simp only [mask,atom_interpolate _ hi,Finset.mul_sum,Finset.sum_add_distrib]

lemma mask_zero (g : I → G) (x u : I → ℂ) (S : Finset I) (z : ℂ) :
    mask g x u S ∅ z =
      ∑ A : S.powerset, convolution g x (subsetFreq g S) (subsetAmp u S)
        (subsetFreq g S A) * conj (subsetAmp u S A) := by
  simp only [mask,deltaSize,empty_inter,card_empty,zero_add,pow_zero,mul_one]
  rw [sum_subtype S.powerset (p:=fun A => A ∈ S.powerset) (fun _ => Iff.rfl)]
  apply sum_congr rfl
  intro A _
  rw [sum_subtype S.powerset (p:=fun A => A ∈ S.powerset) (fun _ => Iff.rfl)]
  simp only [atom,convolution,subsetFreq,subsetAmp,Finset.sum_mul]
  apply sum_congr rfl
  intro B _
  apply sum_congr rfl
  intro i _
  split <;> rename_i h <;> simp [h]


lemma mask_real (hf : flat g (autocorr x) (w:ℂ)) (hd : dissociated g S)
    (hw : 1 ≤ w) (D : Finset I) (t : ℝ) (ht : |t| ≤ 1) (u : I → ℂ)
    (hu : ∀ i, ‖u i‖ = 1) :
    ‖mask g x u S D (t:ℂ)‖ ≤ Real.sqrt w * 2^S.card := by
  induction D using Finset.induction_on generalizing u with
  | empty =>
    rw [mask_zero]
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt (by linarith)]
    simpa only [hu,one_pow,show (1:ℝ)+1=2 by norm_num,prod_const]
      using riesz_product_bound hf hd u
  | @insert i D hi ih =>
    have hf' (j : I) : ‖flipAt u i j‖ = 1 := by
      unfold flipAt
      split <;> simp [hu]
    obtain ⟨hl,hr⟩ := abs_le.mp ht
    rw [mask_interpolate g x u S hi]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,← Complex.ofReal_one,← Complex.ofReal_add,← Complex.ofReal_sub]
    have hc : ((2:ℝ):ℂ) = 2 := by norm_num
    rw [← hc,← Complex.ofReal_div,← Complex.ofReal_div,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ (1+t)/2),
      abs_of_nonneg (by linarith : 0 ≤ (1-t)/2)]
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left (ih u hu) (by linarith : 0 ≤ (1+t)/2))
      (mul_le_mul_of_nonneg_left (ih _ hf') (by linarith : 0 ≤ (1-t)/2))) ?_
    exact le_of_eq (by ring)

#print axioms mask_real

omit [DecidableEq I] in
lemma reverse_triple {R : Type} [AddCommMonoid R] (S : Finset I)
    (f : Finset I → Finset I → I → R) :
    (∑ A ∈ S.powerset, ∑ B ∈ S.powerset, ∑ i, f A B i) =
    ∑ i, ∑ B ∈ S.powerset, ∑ A ∈ S.powerset, f A B i := by
  rw [sum_comm, sum_comm (s:=univ) (t:=S.powerset)]
  apply sum_congr rfl
  intro B _
  rw [sum_comm]

lemma mask_disk (hg : Function.Injective g) (hf : flat g (autocorr x) (w:ℂ))
    (hx : ∀ i, 1 ≤ ‖x i‖) (hd : dissociated g S) (u : I → ℂ)
    (hu : ∀ i, ‖u i‖ = 1) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖mask g x u S S z‖ ≤ w * 2^S.card := by
  have ha := absolute_mass hg hf hx (distinct_subsets hd)
  rw [Fintype.card_coe,card_powerset,Nat.cast_pow,Nat.cast_ofNat,mul_comm] at ha
  rw [mask,reverse_triple]
  refine le_trans ?_ ha
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i _
  rw [sum_subtype S.powerset (p:=fun A => A ∈ S.powerset) (fun _ => Iff.rfl)]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro B _
  rw [sum_subtype S.powerset (p:=fun A => A ∈ S.powerset) (fun _ => Iff.rfl)]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro A _
  rw [norm_mul,norm_pow]
  refine (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)).trans ?_
  unfold atom subsetFreq
  split <;> simp [norm_prod,hu]


#print axioms mask_disk

end Trinomial.LabelSupport



