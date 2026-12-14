import TraceLabels
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! §7. Rigid rotation of the label set kills precisely the powers
needed in (3). On the remaining terms H j - v_p(j) ≥ H r/2,
including p=2 and odd H r. -/
noncomputable section
open Polynomial Trinomial.WildBlock Finset
namespace Trinomial.FiniteApplication

variable {p H E L n r : ℕ} {s : ℤ}
variable {F : Type*} [Field F] {I : Finset F} {ω : F}

theorem fiber_power_vanish (hr : 0 < r) (hw : IsPrimitiveRoot ω r)
    (hω : ∀ ζ ∈ I, ω*ζ ∈ I) {j : ℕ} (hj : ¬r ∣ j) :
    ∑ ζ ∈ I, ζ^j = 0 := by
  classical
  have hinj : Function.Injective (fun z : F => ω*z) := fun _ _ => mul_left_cancel₀ (hw.ne_zero hr.ne')
  have he : I.image (fun z => ω*z) = I :=
    eq_of_subset_of_card_le (image_subset_iff.mpr hω) (card_image_of_injective _ hinj).ge
  have ht : ω^j * (∑ ζ ∈ I, ζ^j) = ∑ ζ ∈ I, ζ^j := by
    calc
      _ = ∑ ζ ∈ I.image (fun z => ω*z), ζ^j := by
        rw [sum_image hinj.injOn,mul_sum]
        simp only [mul_pow]
      _ = _ := by rw [he]
  have hne : ω^j ≠ 1 := mt (hw.pow_eq_one_iff_dvd j).mp hj
  apply (mul_eq_zero.mp _).resolve_left (sub_ne_zero.mpr hne)
  rw [sub_mul,one_mul,sub_eq_zero]
  exact ht

variable (v : AddValuation F (WithTop ℚ)) [CharZero F]

lemma trace_coefficient_half (hp : p.Prime) (hv : v p = 1)
    (hh : 0 < H) {j : ℕ} (hj : 0 < j) (hrj : r ≤ j) :
    ↑(((H*r+1)/2:ℕ):ℚ) ≤ v (((p:F)^H)^j / (j:F)) := by
  obtain ⟨b,_,hd,he⟩ := valuation_factor v hp hv hj
  have hb : 2*b ≤ j := (Nat.mul_le_mul_right b hp.two_le).trans
    ((Nat.mul_le_pow hp.ne_one b).trans (Nat.le_of_dvd hj hd))
  have hsize : (H*r+1)/2+b ≤ H*j := by
    have h1 := Nat.mul_le_mul_left H hrj
    have h2 := Nat.le_mul_of_pos_left j hh
    omega
  have hn : (j:F) ≠ 0 := by exact_mod_cast hj.ne'
  apply (WithTop.add_le_add_iff_right (show v (j:F) ≠ ⊤ from (v.ne_top_iff).mpr hn)).mp
  rw [← v.map_mul,div_mul_cancel₀ _ hn,he,← pow_mul,v.map_pow,hv,
    ← WithTop.coe_one,← WithTop.coe_nsmul,nsmul_eq_mul,mul_one,
    ← WithTop.coe_add,WithTop.coe_le_coe]
  exact_mod_cast hsize

variable [TopologicalSpace F]

theorem fiber_trace_divides (hp : p.Prime) (hv : v p = 1)
    (hh : 0 < H) (hs : s = 1 ∨ s = -1) (hl : ¬p ∣ L) (hlpos : 0 < L)
    (hc : IsClosed {x : F | ↑(((H*r+1)/2:ℕ):ℚ) ≤ v x})
    (hz : ∀ ζ ∈ I, ζ^L = -(s:F)) (hr : 0 < r)
    (hw : IsPrimitiveRoot ω r) (hω : ∀ ζ ∈ I, ω*ζ ∈ I)
    {offset z : ℤ}
    (h3 : HasSum (seriesTerm p H n (labelTerm I (blockCoefficient F L) E offset)) (z:F)) :
    (p:ℤ)^((H*r+1)/2) ∣ z := by
  apply valuation_divides v hp hv
  apply hc.mem_of_tendsto h3.tendsto_sum_nat
  apply Filter.Eventually.of_forall
  intro m
  apply v.map_le_sum
  intro i _
  by_cases hj : r ∣ i+1
  · have hC := fun j (_ : 0 < j) => blockCoefficient_integral v hp hv hl j
    have hI := label_integral (E:=E) v hs hlpos hz hC offset (i+1) (Nat.succ_pos _)
    rw [seriesTerm,v.map_mul,v.map_mul]
    exact (trace_coefficient_half v hp hv hh (Nat.succ_pos i) (Nat.le_of_dvd (Nat.succ_pos i) hj)).trans
      ((le_add_of_nonneg_left (nat_integral v n)).trans (le_add_of_nonneg_right hI))
  · rw [seriesTerm,labelTerm,fiber_power_vanish hr hw hω hj,zero_mul,mul_zero,v.map_zero]
    exact le_top

#print axioms fiber_power_vanish
#print axioms fiber_trace_divides
end Trinomial.FiniteApplication
