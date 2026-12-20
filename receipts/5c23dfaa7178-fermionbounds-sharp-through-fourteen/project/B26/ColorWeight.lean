import B26.ColorMix
import B26.ColorCross

/-! Row and column weights of the invariant polynomials, and the
rotation needed for complementing a copy of the repeated input. -/
namespace B26.Color
open Finset B26.Fock
open scoped ComplexConjugate
noncomputable section

def diagonal (u : Three → ℂ) : Mat ℂ := fun i j => if i = j then u i else 0
def mono (p q r : ℕ) (u : Three → ℂ) := u 0 ^ p * u 1 ^ q * u 2 ^ r
def bidegree (p q r : ℕ) (P : Poly Three) : Prop :=
  ∀ u v A, evaluate (mm (adj (diagonal u)) (mm A (diagonal v))) P =
    conj (mono p q r u) * (mono p q r v * evaluate A P)

set_option maxHeartbeats 600000 in
lemma diagonal_minor (u : Three → ℂ) (a b c d e f : Bool) :
    minor (diagonal u) (occupancy a b c) (occupancy d e f) =
      if (d,e,f) = (a,b,c)
        then (if a then u 0 else 1) * (if b then u 1 else 1) * (if c then u 2 else 1)
        else 0 := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    simp [minor, occupancy, top, pair, first, second, diagonal]
  ring

variable {ι : Type} [LinearOrder ι] [Fintype ι]

lemma block_diagonal (u : Three → ℂ) (a b c : Finset ι) (t : Config ι) :
    block (diagonal u) (a,b,c) t =
      if t = (a,b,c) then mono a.card b.card c.card u else 0 := by
  let w := fun i : ι => (if i ∈ a then u 0 else 1) * (if i ∈ b then u 1 else 1) *
    (if i ∈ c then u 2 else 1)
  have h (i : ι) : minor (diagonal u) (site i (a,b,c)) (site i t) =
      if flags ι t i = flags ι (a,b,c) i then w i else 0 := by
    unfold site
    rw [diagonal_minor]
    simp [w, flags]
  rw [block_select _ _ _ _ w h]
  have aux (s : Finset ι) (z : ℂ) :
      (∏ i, if i ∈ s then z else 1) = z^s.card := by
    rw [← prod_filter]; simp
  simp only [w, prod_mul_distrib, aux, mono]

lemma act_diagonal {x y z : State ι} {p q r : ℕ}
    (hx : Degree p x) (hy : Degree q y) (hz : Degree r z) (u : Three → ℂ) :
    act (diagonal u) (amp x y z) = mono p q r u • amp x y z := by
  funext s
  rcases s with ⟨a,b,c⟩
  simp only [act, block_diagonal, ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true,
    Pi.smul_apply, smul_eq_mul, amp]
  by_cases ha : a.card = p
  · by_cases hb : b.card = q
    · by_cases hc : c.card = r
      · rw [ha, hb, hc]
      · simp [hz _ hc]
    · simp [hy _ hb]
  · simp [hx _ ha]

theorem orbit_bidegree {x y z : State ι} {p q r : ℕ}
    (hx : Degree p x) (hy : Degree q y) (hz : Degree r z) :
    bidegree p q r (orbit x y z) := by
  intro u v A
  rw [evaluate_orbit, act_mul, dot_adjoint, act_mul,
    act_diagonal hx hy hz, act_diagonal hx hy hz, dot_smul_left, act_smul,
    dot_smul_right, evaluate_orbit]

def rotate (A : Mat ℂ) := mm (adj s23) (mm A s23)

theorem evaluate_rotate {y z : State ι} {q r : ℕ}
    (hy : Degree q y) (hz : Degree r z) (x : State ι) (A : Mat ℂ) :
    evaluate (rotate A) (orbit x y z) = evaluate A (orbit x z y) := by
  rw [evaluate_orbit, rotate, act_mul, dot_adjoint, act_mul, act23_amp x hy hz,
    dot_smul_left, act_smul, dot_smul_right, evaluate_orbit]
  simp [← mul_assoc, ← mul_pow]

theorem Maximizes.mix_other {p q : ℕ} {x y : State ι} (h : Maximizes p q x y)
    (A : Mat ℂ) :
    evaluate (rotate (mm (adj (two A)) link)) (orbit x x y) =
      (Fock.sq (wedge x y) : ℂ) * evaluate (rotate (adj (two A))) (orbit x x y) := by
  rw [evaluate_rotate h.dx h.dy, evaluate_rotate h.dx h.dy, h.swap.mix_external, h.swapped_sq]

theorem evaluate_complement {x y : State ι} {p q : ℕ} (hx : Degree p x) (hy : Degree q y)
    (A : Mat ℂ) (hA : A 2 2 = 1) :
    evaluate (rotate (pivot A)) (orbit x x y) = evaluate A (orbit x y (holes x)) := by
  rw [evaluate_rotate hx hy]
  exact cross_orbit _ A hA x y hx

end
end B26.Color
