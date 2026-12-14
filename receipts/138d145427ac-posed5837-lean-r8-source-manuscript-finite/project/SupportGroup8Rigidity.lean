import SupportGroup8

/-! §7. Finite Fourier orthogonality forces every integer coordinate
preserving equal differences to be constant when the weight is coprime
to the group order. -/
noncomputable section
namespace Trinomial.LabelSupport
open Finset
open scoped ComplexConjugate Classical
variable {I G : Type} [Fintype I] [AddCommGroup G] [Fintype G]
  {g : I → G} {x : I → ℂ} {w : ℕ} {d : I → ℤ} {m : I → ℕ}

lemma fiber_parseval (hg : Function.Injective g) (hx : ∀ i, ‖x i‖^2 = (m i:ℝ))
    (d : I → ℤ) (t : ℤ) :
    (∑ χ : AddChar G ℂ, fiberFourier g x d χ t * conj (fiberFourier g x d χ t)) =
      (Fintype.card G : ℂ) * ↑(∑ i, if d i=t then m i else 0) := by
  simp only [fiberFourier,map_sum,sum_mul]
  simp only [mul_sum,Nat.cast_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  have h (j : I) :
      (∑ χ : AddChar G ℂ, (if d i=t then x i*χ (g i) else 0) *
        conj (if d j=t then x j*χ (g j) else 0)) =
      (if d i=t ∧ d j=t then x i * conj (x j) else 0) *
        (if g i-g j=0 then (Fintype.card G:ℂ) else 0) := by
    rw [← AddChar.sum_apply_eq_ite,mul_sum]
    apply sum_congr rfl
    intro χ _
    rw [AddChar.map_sub_eq_div,div_eq_mul_inv,AddChar.inv_apply_eq_conj]
    split_ifs <;> simp_all only [and_self, and_true, and_false, map_zero,
      map_mul,zero_mul,mul_zero,not_true_eq_false]
    ring
  simp_rw [h]
  rw [sum_eq_single_of_mem i (mem_univ i)]
  · simp [Complex.mul_conj',← Complex.ofReal_pow,hx, mul_comm]
  · intro j _ hji
    rw [if_neg (show g i-g j ≠ 0 by simpa [sub_eq_zero,hg.eq_iff] using hji.symm),mul_zero]

theorem fiber_weight_dvd [Nonempty I] (hg : Function.Injective g)
    (hf : flat g (autocorr x) (w:ℂ)) (hx : ∀ i, ‖x i‖^2 = (m i:ℝ))
    (hc : Nat.Coprime w (Fintype.card G)) (hd : Respects g d) (t : ℤ) :
    w ∣ ∑ i, if d i=t then m i else 0 := by
  have h := fiber_parseval hg hx d t
  simp_rw [fiber_value hf hd] at h
  rw [← sum_filter,sum_const,nsmul_eq_mul] at h
  apply hc.dvd_of_dvd_mul_left
  refine ⟨(univ.filter fun χ : AddChar G ℂ => fiberFourier g x d χ t ≠ 0).card,?_⟩
  rw [mul_comm w]
  exact_mod_cast h.symm

omit [Fintype G] in
lemma energy_total (hg : Function.Injective g) (hf : flat g (autocorr x) (w:ℂ))
    (hx : ∀ i, ‖x i‖^2 = (m i:ℝ)) : (∑ i, m i) = w := by
  have he := energy_at_zero (w:=(w:ℝ)) hg (by simpa using hf)
  simp_rw [hx] at he
  exact_mod_cast he

theorem constant_coordinate (hg : Function.Injective g)
    (hf : flat g (autocorr x) (w:ℂ)) (hx : ∀ i, ‖x i‖^2 = (m i:ℝ))
    (hm : ∀ i, 0 < m i) (hc : Nat.Coprime w (Fintype.card G))
    (hd : Respects g d) (a b : I) : d a = d b := by
  let _ : Nonempty I := ⟨a⟩
  have h := fiber_weight_dvd hg hf hx hc hd (d a)
  have hpos : 0 < ∑ i, if d i=d a then m i else 0 := by
    apply sum_pos' (fun _ _ => Nat.zero_le _)
    exact ⟨a,mem_univ _,by simp [hm]⟩
  have ht := Nat.le_of_dvd hpos h
  rw [← energy_total hg hf hx] at ht
  by_contra hh
  apply ht.not_gt
  apply sum_lt_sum
  · intro i _
    split
    · exact le_rfl
    · exact Nat.zero_le _
  · exact ⟨b,mem_univ _,by simp [Ne.symm hh,hm]⟩

#print axioms fiber_weight_dvd
#print axioms constant_coordinate
end Trinomial.LabelSupport
