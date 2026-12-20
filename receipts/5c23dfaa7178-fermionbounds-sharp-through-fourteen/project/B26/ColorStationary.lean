import B26.ColorSign
import B26.ThreeForm

/-! First variations as equalities of complex vectors at a maximizing
exterior product. Both coordinates of a signed cut can be contracted. -/
namespace B26.Color
open Finset B26.Fock
open scoped ComplexConjugate
noncomputable section
variable {ι : Type} [LinearOrder ι] [Fintype ι]

def cut (z : State ι) (a b : Finset ι) : ℂ :=
  if Disjoint a b then sign a b * z (a ∪ b) else 0

def leftCut (v z : State ι) : State ι := fun a => ∑ b, conj (v b) * cut z a b
def rightCut (u z : State ι) : State ι := fun b => ∑ a, conj (u a) * cut z a b

omit [Fintype ι] in
lemma cut_card {n : ℕ} {z : State ι} (hz : Degree n z)
    {a b : Finset ι} (h : a.card + b.card ≠ n) : cut z a b = 0 := by
  unfold cut
  split
  next hd => rw [hz _ (by rw [card_union_of_disjoint hd]; exact h), mul_zero]
  next => rfl

lemma leftCut_degree {p q : ℕ} {v z : State ι}
    (hv : Degree q v) (hz : Degree (p+q) z) : Degree p (leftCut v z) := by
  intro a ha
  refine sum_eq_zero fun b _ => ?_
  by_cases h : b.card = q
  · rw [cut_card hz (by omega), mul_zero]
  · simp [hv b h]

lemma rightCut_degree {p q : ℕ} {u z : State ι}
    (hu : Degree p u) (hz : Degree (p+q) z) : Degree q (rightCut u z) := by
  intro b hb
  refine sum_eq_zero fun a _ => ?_
  by_cases h : a.card = p
  · rw [cut_card hz (by omega), mul_zero]
  · simp [hu a h]

lemma inner_leftCut (x y z : State ι) :
    innerC x (leftCut y z) = innerC (wedge x y) z := by
  unfold innerC leftCut wedge
  simp only [map_sum, sum_mul, mul_sum]
  have reform (s : Finset ι) (f : Finset ι → ℂ) :
      (∑ a ∈ s.powerset, f a) = ∑ a, if a ∈ s.powerset then f a else 0 := by
    rw [sum_ite_mem, univ_inter]
  simp_rw [reform]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  have h (b : Finset ι) :
      conj (x a) * (conj (y b) * cut z a b) =
      if Disjoint a b then conj (x a) * (conj (y b) * (sign a b * z (a∪b))) else 0 := by
    by_cases hd : Disjoint a b <;> simp [cut, hd]
  simp_rw [h]
  rw [← sum_filter, ← sum_filter]
  refine sum_bij' (fun b _ => a ∪ b) (fun s _ => s \ a)
    (fun b _ => mem_filter.mpr ⟨mem_univ _,mem_powerset.mpr subset_union_left⟩)
    (fun s _ => mem_filter.mpr ⟨mem_univ _,disjoint_sdiff⟩) ?_ ?_ ?_
  · intro b hb
    have hd := (mem_filter.mp hb).2
    ext i
    simp only [mem_sdiff, mem_union]
    have : i ∈ a → i ∉ b := fun hi => disjoint_left.mp hd hi
    tauto
  · intro s hs
    exact union_sdiff_of_subset (mem_powerset.mp (mem_filter.mp hs).2)
  · intro b hb
    have hd := (mem_filter.mp hb).2
    have he : (a ∪ b) \ a = b := by
      ext i
      simp only [mem_sdiff, mem_union]
      have : i ∈ a → i ∉ b := fun hi => disjoint_left.mp hd hi
      tauto
    simp only [he, map_mul, conj_sign]
    ring

lemma inner_rightCut (x y z : State ι) :
    innerC y (rightCut x z) = innerC (wedge x y) z := by
  rw [← inner_leftCut]
  simp only [innerC, rightCut, leftCut, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..

omit [LinearOrder ι] in
lemma from_variation {p : ℕ} {x u : State ι} (hx : Degree p x) (hu : Degree p u)
    (r : ℝ) (h : ∀ w, Degree p w → (innerC w u).re = r * ip w x) :
    u = r • x := by
  let w := u + (-r) • x
  have hw : Degree p w := fun a ha => by simp [w, hu a ha, hx a ha]
  have e : ip w u = r * ip w x := by simpa [innerC, Complex.re_sum, ip] using h w hw
  have hw0 : Fock.sq w = 0 := by
    change ip (u + (-r) • x) w = 0
    rw [ip_add, ip_smul, ip_comm u, ip_comm x, e]; ring
  have hw' := (sq_zero_iff w).mp hw0
  change u + (-r) • x = 0 at hw'
  rwa [neg_smul, ← sub_eq_add_neg, sub_eq_zero] at hw'

structure Maximizes (p q : ℕ) (x y : State ι) : Prop where
  dx : Degree p x
  dy : Degree q y
  nx : Fock.sq x = 1
  ny : Fock.sq y = 1
  bound : Bound ι p q (Fock.sq (wedge x y))

variable {p q : ℕ} {x y : State ι}

theorem Maximizes.left (h : Maximizes p q x y) :
    leftCut y (wedge x y) = Fock.sq (wedge x y) • x := by
  apply from_variation h.dx (leftCut_degree h.dy (wedge_deg h.dx h.dy))
  intro w hw
  rw [inner_leftCut]
  simpa [innerC, ip, Complex.re_sum] using best_left h.dx h.dy h.nx h.ny h.bound hw

theorem Maximizes.right (h : Maximizes p q x y) :
    rightCut x (wedge x y) = Fock.sq (wedge x y) • y := by
  apply from_variation h.dy (rightCut_degree h.dx (wedge_deg h.dx h.dy))
  intro w hw
  rw [inner_rightCut]
  simpa [innerC, ip, Complex.re_sum] using best_right h.dx h.dy h.nx h.ny h.bound hw

end
end B26.Color
