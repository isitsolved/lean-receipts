import B26.ColorSquare

/-!
At a maximizer, testing a merge against any transformation that only
mixes the first two copies multiplies the unmerged expectation by the
optimal value.
-/
namespace B26.Color
open Finset B26.Fock
open scoped ComplexConjugate
noncomputable section

def two (A : Mat ℂ) : Mat ℂ := fun i j =>
  if i = 2 then (if j = 2 then 1 else 0) else (if j = 2 then 0 else A i j)

set_option maxHeartbeats 600000 in
lemma two_minor (A : Mat ℂ) (a b c d e f : Bool) :
    minor (two A) (occupancy a b c) (occupancy d e f) =
      if f = c then minor (two A) (occupancy a b false) (occupancy d e false) else 0 := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    simp [minor, occupancy, top, pair, first, second, two]

variable {ι : Type} [LinearOrder ι] [Fintype ι]

lemma block_two (A : Mat ℂ) (a b c d e f : Finset ι) :
    block (two A) (a,b,c) (d,e,f) =
      if f = c then block (two A) (a,b,∅) (d,e,∅) else 0 := by
  unfold block
  simp only [site]
  conv_lhs =>
    arg 2
    ext i
    rw [two_minor]
  simp [Fintype.prod_ite_zero, Finset.ext_iff]

def tensor (u : Finset ι → Finset ι → ℂ) (z : State ι) : Vector ι :=
  fun s => shuffle s.1 s.2.1 s.2.2 * u s.1 s.2.1 * z s.2.2

lemma act_separate_all (A : Mat ℂ) (x y : State ι) :
    ∃ u, ∀ z, act (two A) (amp x y z) = tensor u z := by
  let K (a b d e : Finset ι) := block (two A) (a,b,∅) (d,e,∅)
  refine ⟨fun a b => ∑ d, ∑ e, sign a b * K a b d e * sign d e * x d * y e, ?_⟩
  intro z
  funext s
  rcases s with ⟨a,b,c⟩
  simp only [act, Fintype.sum_prod_type, block_two A a b c, ite_mul, zero_mul, sum_ite_eq',
    mem_univ, if_true, tensor, amp, mul_sum]
  simp only [sum_mul]
  refine sum_congr rfl fun d _ => sum_congr rfl fun e _ => ?_
  dsimp only [K]
  by_cases h : block (two A) (a,b,∅) (d,e,∅) = 0
  · simp [h]
  have eq : sign a c * sign b c = sign d c * sign e c := by
    unfold sign
    rw [prod_bit a, prod_bit b, prod_bit d, prod_bit e, ← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [← pow_add, ← pow_add, Nat.add_right_cancel (block_balance (two A) a b ∅ d e ∅ h i)]
  unfold shuffle
  calc
    _ = (sign d c * sign e c) * (block (two A) (a,b,∅) (d,e,∅) * sign d e * x d * y e * z c) := by ring
    _ = (sign a b * sign a b) * (sign a c * sign b c) *
        (block (two A) (a,b,∅) (d,e,∅) * sign d e * x d * y e * z c) := by
      rw [eq, sign_sq, one_mul]
    _ = _ := by ring

lemma act_separate (A : Mat ℂ) (x y z : State ι) :
    ∃ u, act (two A) (amp x y z) = tensor u z := by
  obtain ⟨u, hu⟩ := act_separate_all A x y
  exact ⟨u, hu z⟩

lemma dot_tensor_merged (u : Finset ι → Finset ι → ℂ) (v x y z : State ι) :
    dot (tensor u v) (merged x y z) =
      ∑ a, ∑ b, conj (u a b) * x a * leftCut v (wedge y z) b := by
  simp only [dot, Fintype.sum_prod_type, tensor, merged, leftCut, map_mul, conj_shuffle, mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
  calc
    _ = shuffle a b c * shuffle a b c *
          (conj (u a b) * x a * (conj (v c) * cut (wedge y z) b c)) := by ring
    _ = _ := by rw [shuffle_sq, one_mul]

lemma dot_tensor_amp (u : Finset ι → Finset ι → ℂ) (v x y z : State ι) :
    dot (tensor u v) (amp x y z) =
      ∑ a, ∑ b, conj (u a b) * x a * y b * innerC v z := by
  simp only [dot, Fintype.sum_prod_type, tensor, amp, innerC, map_mul, conj_shuffle, mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
  calc
    _ = shuffle a b c * shuffle a b c *
          (conj (u a b) * x a * y b * (conj (v c) * z c)) := by ring
    _ = _ := by rw [shuffle_sq, one_mul]

theorem Maximizes.mix_external {p q : ℕ} {x y : State ι} (h : Maximizes p q x y)
    (w : State ι) (A : Mat ℂ) :
    evaluate (mm (adj (two A)) link) (orbit w x y) =
      (Fock.sq (wedge x y) : ℂ) * evaluate (adj (two A)) (orbit w x y) := by
  obtain ⟨u,hu⟩ := act_separate A w x y
  rw [evaluate_orbit, act_mul, dot_adjoint, act_link, hu, dot_tensor_merged, h.left,
    evaluate_orbit, dot_adjoint, hu, dot_tensor_amp, innerC_self, h.ny]
  simp only [Pi.smul_apply, Complex.real_smul, mul_sum, Complex.ofReal_one, mul_one]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma Maximizes.swapped_sq {p q : ℕ} {x y : State ι} (h : Maximizes p q x y) :
    Fock.sq (wedge y x) = Fock.sq (wedge x y) := by
  rw [wedge_swap h.dy h.dx, sq_scale, pow_right_comm, neg_sq, one_pow, one_pow, one_mul]

lemma Maximizes.swap {p q : ℕ} {x y : State ι} (h : Maximizes p q x y) :
    Maximizes q p y x := by
  refine ⟨h.dy,h.dx,h.ny,h.nx,?_⟩
  rw [h.swapped_sq]
  exact h.bound.swap

theorem Maximizes.mix {p q : ℕ} {x y : State ι} (h : Maximizes p q x y)
    (A : Mat ℂ) :
    evaluate (mm (adj (two A)) link) (orbit x x y) =
      (Fock.sq (wedge x y) : ℂ) * evaluate (adj (two A)) (orbit x x y) := by
  exact h.mix_external x A

end
end B26.Color
