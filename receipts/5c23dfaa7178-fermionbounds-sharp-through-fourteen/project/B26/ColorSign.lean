import B26.Dual

/-!
The signs from changing the order of modes. A column consists of three
colors, one orbital in each. We compare grouping modes by color with
grouping modes by orbital, including configurations with repeated sites.
-/
namespace B26.Color
open Finset B26.Fock
open scoped ComplexConjugate
noncomputable section
variable {ι : Type*} [LinearOrder ι]

def shuffle (a b c : Finset ι) := sign a b * sign a c * sign b c

lemma sign_sq (a b : Finset ι) : sign a b * sign a b = 1 := by
  simp [sign, ← prod_mul_distrib, phase_sq]

@[simp] lemma conj_sign (a b : Finset ι) : conj (sign a b) = sign a b := by
  simp [sign, phase]

@[simp] lemma conj_shuffle (a b c : Finset ι) :
    conj (shuffle a b c) = shuffle a b c := by simp [shuffle]

lemma shuffle_sq (a b c : Finset ι) :
    shuffle a b c * shuffle a b c = 1 := by
  unfold shuffle
  rw [mul_mul_mul_comm, sign_sq, mul_mul_mul_comm, sign_sq, sign_sq, one_mul, one_mul]

def shared (a b : Finset ι) : ℂ := ∏ i ∈ a, if i ∈ b then (-1 : ℂ) else 1

lemma shared_eq (a b : Finset ι) :
    shared a b = ∏ i ∈ a, ∏ j ∈ b, if i = j then (-1 : ℂ) else 1 := by
  simp [shared]

lemma sign_swap (a b : Finset ι) :
    sign a b * sign b a * shared a b = (-1 : ℂ) ^ (a.card * b.card) := by
  have hp (i : ι) (s : Finset ι) :
      phase i s = ∏ j ∈ s, if j < i then (-1 : ℂ) else 1 := by
    rw [← prod_filter, prod_const, phase]
  rw [shared_eq, sign, sign]
  simp_rw [hp]
  rw [prod_comm (s := b), ← prod_mul_distrib, ← prod_mul_distrib,
    Nat.mul_comm, pow_mul, ← prod_const]
  refine prod_congr rfl fun i _ => ?_
  rw [← prod_mul_distrib, ← prod_mul_distrib, ← prod_const]
  refine prod_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h|h|h
  · simp [h, h.ne, not_lt.mpr h.le]
  · simp [h]
  · simp [h, h.ne', not_lt.mpr h.le]

lemma shared_sq (a b : Finset ι) : shared a b * shared a b = 1 := by
  unfold shared
  rw [← prod_mul_distrib]
  exact prod_eq_one fun i _ => by split <;> simp

lemma swap12 (a b c : Finset ι) :
    shuffle a b c * shared a b = (-1 : ℂ) ^ (a.card * b.card) * shuffle b a c := by
  rw [← sign_swap a b, shuffle, shuffle]
  calc
    _ = sign b a * sign b a * (sign a b * sign a c * sign b c * shared a b) := by
      rw [sign_sq, one_mul]
    _ = _ := by ring

lemma swap23 (a b c : Finset ι) :
    shuffle a b c * shared b c = (-1 : ℂ) ^ (b.card * c.card) * shuffle a c b := by
  rw [← sign_swap b c, shuffle, shuffle]
  calc
    _ = sign c b * sign c b * (sign a b * sign a c * sign b c * shared b c) := by
      rw [sign_sq, one_mul]
    _ = _ := by ring

variable [Fintype ι]

def bit (i : ι) (a : Finset ι) : ℕ := if i ∈ a then 1 else 0

lemma prod_bit (a : Finset ι) (u : ι → ℂ) :
    (∏ i ∈ a, u i) = ∏ i, u i ^ bit i a := by
  have h (i : ι) : u i ^ bit i a = if i ∈ a then u i else 1 := by
    by_cases hi : i ∈ a <;> simp [bit, hi]
  simp_rw [h]
  rw [← prod_filter]
  simp

lemma phase_cancel (c f : Finset ι) (i : ι) :
    phase i c * phase i fᶜ = phase i f * phase i cᶜ := by
  have e (s : Finset ι) : phase i s * phase i sᶜ = phase i univ := by
    simpa only [compl_eq_univ_sdiff] using phase_join i (subset_univ s)
  calc
    _ = phase i f * phase i f * (phase i c * phase i fᶜ) := by rw [phase_sq, one_mul]
    _ = (phase i f * phase i fᶜ) * (phase i f * phase i c) := by ring
    _ = (phase i c * phase i cᶜ) * (phase i f * phase i c) := by rw [e f, e c]
    _ = phase i c * phase i c * (phase i f * phase i cᶜ) := by ring
    _ = _ := by rw [phase_sq, one_mul]

lemma product_balance (a b c d e f : Finset ι)
    (h : ∀ i, bit i a + bit i b + bit i c = bit i d + bit i e + bit i f)
    (u : ι → ℂ) (hu : ∀ i, u i * u i = 1) :
    (∏ i ∈ a, u i) * (∏ i ∈ b, u i) * ((∏ i ∈ d, u i) * ∏ i ∈ e, u i) =
      (∏ i ∈ c, u i) * ∏ i ∈ f, u i := by
  have hv (s : Finset ι) : (∏ i ∈ s, u i) * (∏ i ∈ s, u i) = 1 := by
    simp [← prod_mul_distrib, hu]
  have eq : (∏ i ∈ a, u i) * (∏ i ∈ b, u i) * (∏ i ∈ c, u i) =
      (∏ i ∈ d, u i) * (∏ i ∈ e, u i) * ∏ i ∈ f, u i := by
    rw [prod_bit a, prod_bit b, prod_bit c, prod_bit d, prod_bit e, prod_bit f]
    simp_rw [← prod_mul_distrib, ← pow_add, h]
  calc
    _ = (∏ i ∈ a, u i) * (∏ i ∈ b, u i) * (∏ i ∈ c, u i) *
        ((∏ i ∈ d, u i) * (∏ i ∈ e, u i) * ∏ i ∈ c, u i) := by
      rw [mul_mul_mul_comm _ (∏ i ∈ c, u i) _ (∏ i ∈ c, u i),hv,mul_one]
    _ = _ := by
      rw [eq, mul_mul_mul_comm _ (∏ i ∈ f, u i) _ (∏ i ∈ c, u i),
        mul_mul_mul_comm (∏ i ∈ d, u i) (∏ i ∈ e, u i) (∏ i ∈ d, u i) _,
        hv, hv, one_mul, one_mul, mul_comm]

def outside (c f : Finset ι) : ℂ := ∏ i ∈ c, if i ∈ f then 1 else (-1 : ℂ)

omit [Fintype ι] in
lemma outside_eq {c f : Finset ι} (h : c.card = f.card) :
    outside c f = sign c f * sign f c := by
  have h1 : outside c f * shared c f = (-1 : ℂ) ^ c.card := by
    rw [outside, shared, ← prod_mul_distrib, ← prod_const]
    exact prod_congr rfl fun i _ => by split <;> simp
  have hp (n : ℕ) : (-1 : ℂ) ^ (n*n) = (-1 : ℂ) ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.succ_mul, Nat.mul_succ, pow_add, pow_add, ih, ← mul_pow]
      simp
  calc
    _ = outside c f * shared c f * shared c f := by rw [mul_assoc, shared_sq, mul_one]
    _ = _ := by
      have he := sign_swap c f
      rw [← h, hp] at he
      rw [h1, ← he, mul_assoc, shared_sq, mul_one]

theorem cross_sign (a b c d e f : Finset ι)
    (h : ∀ i, bit i a + bit i b + bit i c = bit i d + bit i e + bit i f)
    (hcf : c.card = f.card) :
    shuffle a b c * shuffle d e f * outside c f =
      shuffle a b fᶜ * shuffle d e cᶜ * sign f fᶜ * sign c cᶜ := by
  let u := fun i => phase i c * phase i fᶜ
  have h1 (s : Finset ι) : (∏ i ∈ s, u i) = sign s c * sign s fᶜ := prod_mul_distrib
  have h2 (s : Finset ι) : (∏ i ∈ s, u i) = sign s f * sign s cᶜ := by
    simp only [u, phase_cancel c f, prod_mul_distrib, sign]
  have hu (i : ι) : u i * u i = 1 := by
    unfold u
    rw [mul_mul_mul_comm, phase_sq, phase_sq, mul_one]
  have eq := product_balance a b c d e f h u hu
  rw [h1 a, h1 b, h2 d, h2 e, h2 c, h1 f] at eq
  have H : shuffle a b c * shuffle d e f * (shuffle a b fᶜ * shuffle d e cᶜ) =
      outside c f * (sign f fᶜ * sign c cᶜ) := by
    rw [outside_eq hcf]
    unfold shuffle
    calc
      _ = sign a b * sign a b * (sign d e * sign d e) *
          (sign a c * sign a fᶜ * (sign b c * sign b fᶜ) *
            (sign d f * sign d cᶜ * (sign e f * sign e cᶜ))) := by ring
      _ = _ := by rw [sign_sq, sign_sq, one_mul, one_mul, eq]; ring
  have h3 : outside c f * outside c f = 1 := by
    rw [outside_eq hcf, mul_mul_mul_comm, sign_sq, sign_sq, mul_one]
  have h4 : (shuffle a b fᶜ * shuffle d e cᶜ) * (shuffle a b fᶜ * shuffle d e cᶜ) = 1 := by
    rw [mul_mul_mul_comm, shuffle_sq, shuffle_sq, mul_one]
  calc
    _ = shuffle a b c * shuffle d e f * (shuffle a b fᶜ * shuffle d e cᶜ) *
        (outside c f * (shuffle a b fᶜ * shuffle d e cᶜ)) := by
      rw [mul_mul_mul_comm _ (shuffle a b fᶜ * _) (outside _ _) _, h4, mul_one]
    _ = _ := by
      rw [H, mul_mul_mul_comm, h3, one_mul, mul_comm]
      ring

end
end B26.Color
