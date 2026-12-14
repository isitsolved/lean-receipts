import LabelSupportDual
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-! §7. Project directly onto a single free coordinate, twisting by each
character of the original finite group. This avoids a choice of splitting
for the universal group. -/
noncomputable section
namespace Trinomial.LabelSupport
open Finset
open scoped ComplexConjugate Classical
variable {I G : Type} [Fintype I] [AddCommGroup G] [Fintype G]
  {g : I → G} {x : I → ℂ} {w : ℕ} {d : I → ℤ}

def fiberFourier (g : I → G) (x : I → ℂ) (d : I → ℤ) (χ : AddChar G ℂ) (n : ℤ) :=
  ∑ i, if d i = n then x i * χ (g i) else 0

omit [Fintype G] in
lemma fiber_mem (χ : AddChar G ℂ) {n : ℤ} (h : fiberFourier g x d χ n ≠ 0) :
    n ∈ univ.image d := by
  by_contra hn
  have hne (i : I) : d i ≠ n := fun e => hn (mem_image.mpr ⟨i,mem_univ _,e⟩)
  exact h (by simp [fiberFourier,hne])

lemma fiber_flat [Nonempty I] (hf : flat g (autocorr x) (w:ℂ)) (hd : Respects g d)
    (χ : AddChar G ℂ) (k : ℤ) :
    ∑ n ∈ univ.image d, fiberFourier g x d χ n * conj (fiberFourier g x d χ (n-k)) =
    if k=0 then (w:ℂ) else 0 := by
  have hp : flat (fun i => (g i,d i)) (autocorr x) (w:ℂ) := by
    apply flat_transfer hf
    intro i j a b
    change (g i-g j,d i-d j) = (g a-g b,d a-d b) ↔ _
    exact ⟨fun h => congrArg Prod.fst h,fun h => Prod.ext h (hd _ _ _ _ h)⟩
  let φ := fun p : G × ℤ => if p.2 = k then χ p.1 else 0
  have hh := evaluate_flat hp φ
  have hv : (w:ℂ) * φ 0 = if k=0 then (w:ℂ) else 0 := by
    simp [φ,eq_comm]
  rw [← hv,← hh]
  simp only [fiberFourier,map_sum,sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_eq_single_of_mem (d i) (mem_image.mpr ⟨i,mem_univ _,rfl⟩)]
  · simp only [φ,Prod.fst_sub,Prod.snd_sub,if_true,autocorr,AddChar.map_sub_eq_div,
      div_eq_mul_inv,AddChar.inv_apply_eq_conj]
    by_cases h : d i - d j = k
    · rw [if_pos h,if_pos (show d j = d i-k by omega),map_mul]
      ring
    · rw [if_neg h,if_neg (show d j ≠ d i-k by omega),map_zero,mul_zero,mul_zero]
  · intro b _ hb
    rw [if_neg (Ne.symm hb),zero_mul]

/-- The extremal difference has only the pair (max,min) contributing. -/
theorem fiber_disjoint [Nonempty I] (hf : flat g (autocorr x) (w:ℂ))
    (hd : Respects g d) (χ : AddChar G ℂ) {r t : ℤ}
    (hr : fiberFourier g x d χ r ≠ 0) (ht : fiberFourier g x d χ t ≠ 0) : r=t := by
  let F := fiberFourier g x d χ
  let S := (univ.image d).filter (fun n => F n ≠ 0)
  have hm {n : ℤ} (h : F n ≠ 0) : n ∈ S := mem_filter.mpr ⟨fiber_mem χ h,h⟩
  have hne : S.Nonempty := ⟨r,hm hr⟩
  obtain ⟨a,ha,hmax⟩ := exists_max_image S id hne
  obtain ⟨b,hb,hmin⟩ := exists_min_image S id hne
  simp only [id_eq] at hmax hmin
  have he : a=b := by
    by_contra hab
    have h := fiber_flat hf hd χ (a-b)
    rw [if_neg (sub_ne_zero.mpr hab),sum_eq_single_of_mem a (mem_filter.mp ha).1] at h
    · rw [show a-(a-b)=b by omega] at h
      exact (mul_ne_zero (mem_filter.mp ha).2
        ((map_ne_zero_iff (conj : ℂ →+* ℂ) (starRingEnd ℂ).injective).mpr
          (mem_filter.mp hb).2)) h
    · intro n _ hn
      by_cases h1 : F n = 0
      · change F n * _ = _
        rw [h1,zero_mul]
      have h2 : F (n-(a-b)) = 0 := by
        by_contra h'
        have := hmax n (hm h1)
        have := hmin _ (hm h')
        omega
      change _ * conj (F (n-(a-b))) = _
      rw [h2,map_zero,mul_zero]
  have := hmax _ (hm hr)
  have := hmax _ (hm ht)
  have := hmin _ (hm hr)
  have := hmin _ (hm ht)
  omega

theorem fiber_value [Nonempty I] (hf : flat g (autocorr x) (w:ℂ))
    (hd : Respects g d) (χ : AddChar G ℂ) (t : ℤ) :
    fiberFourier g x d χ t * conj (fiberFourier g x d χ t) =
      if fiberFourier g x d χ t ≠ 0 then (w:ℂ) else 0 := by
  split
  next ht =>
    have h := fiber_flat hf hd χ 0
    simp only [sub_zero,if_true] at h
    rw [sum_eq_single_of_mem t (fiber_mem χ ht)] at h
    · exact h
    intro n _ hn
    have hz : fiberFourier g x d χ n = 0 := by
      by_contra hne
      exact hn (fiber_disjoint hf hd χ hne ht)
    rw [hz,zero_mul]
  next ht => simp [not_ne_iff.mp ht]

#print axioms fiber_disjoint
#print axioms fiber_value
end Trinomial.LabelSupport
