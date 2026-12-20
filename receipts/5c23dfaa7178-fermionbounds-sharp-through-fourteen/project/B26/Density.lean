import B26.Parity

/-!
The full reduced density matrix in quadratic-form coordinates. Each
column b contains the coefficients left after testing the first p
particles against x. All amplitudes of the input z are allowed.
-/
namespace B26.Fock
open Finset
open scoped ComplexConjugate
noncomputable section
variable {ι : Type*} [LinearOrder ι] [Fintype ι]

def residual (x z : State ι) : State ι := fun b =>
  ∑ s, if b ⊆ s then conj (sign (s \ b) b * x (s \ b)) * z s else 0

def rayleigh (x z : State ι) : ℝ := sq (residual x z)

def DensityBound (ι : Type*) [LinearOrder ι] [Fintype ι] (N p : ℕ) (B : ℝ) :=
  ∀ x z : State ι, Degree p x → Degree N z → rayleigh x z ≤ B * sq x * sq z

lemma residual_degree {p q : ℕ} {x z : State ι} (hx : Degree p x) (hz : Degree (p+q) z) :
    Degree q (residual x z) := by
  intro b hb
  refine sum_eq_zero fun s _ => ?_
  split
  next h =>
    have h' := card_sdiff_add_card_eq_card h
    by_cases e : s.card = p+q
    · rw [hx _ (by omega)]; simp
    · rw [hz _ e, mul_zero]
  next => rfl

lemma residual_pairing (x y z : State ι) :
    ip (wedge x y) z = ip y (residual x z) := by
  unfold ip wedge residual
  simp only [map_sum,sum_mul,mul_sum,Complex.re_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  have h (b : Finset ι) : (conj (y b) *
      (if b ⊆ s then conj (sign (s \ b) b * x (s \ b)) * z s else 0)).re =
      if b ∈ s.powerset then (conj (y b) * (conj (sign (s \ b) b * x (s \ b)) * z s)).re
      else 0 := by by_cases hb : b ⊆ s <;> simp [hb]
  simp only [h]
  rw [sum_ite_mem,univ_inter]
  refine sum_bij' (fun a _ => s \ a) (fun a _ => s \ a)
    (fun _ _ => mem_powerset.mpr sdiff_subset)
    (fun _ _ => mem_powerset.mpr sdiff_subset)
    (fun _ h => Finset.sdiff_sdiff_eq_self (mem_powerset.mp h))
    (fun _ h => Finset.sdiff_sdiff_eq_self (mem_powerset.mp h)) ?_
  intro a ha
  rw [Finset.sdiff_sdiff_eq_self (mem_powerset.mp ha),map_mul]
  congr 1; ring

/-- Equivalence with the unrestricted exterior-product inequality, with
no pairing, reality or sparsity hypothesis on any input. -/
theorem density_iff {p q : ℕ} {B : ℝ} (hb : 0 ≤ B) :
    DensityBound ι (p+q) p B ↔ Bound ι p q B := by
  constructor
  · intro h x y hx hy
    have h1 := h x _ hx (wedge_deg hx hy)
    have h2 := ip_sq y (residual x (wedge x y))
    rw [← residual_pairing] at h2
    rcases (sq_nn (wedge x y)).eq_or_lt with he | he
    · rw [← he]; exact mul_nonneg (mul_nonneg hb (sq_nn _)) (sq_nn _)
    apply le_of_mul_le_mul_right _ he
    rw [← pow_two]
    refine h2.trans ?_
    exact (mul_le_mul_of_nonneg_left h1 (sq_nn y)).trans_eq (by ring)
  · intro h x z hx hz
    have h1 := h _ _ hx (residual_degree hx hz)
    have h2 := ip_sq (wedge x (residual x z)) z
    rw [residual_pairing] at h2
    unfold rayleigh
    rcases (sq_nn (residual x z)).eq_or_lt with he | he
    · rw [← he]; exact mul_nonneg (mul_nonneg hb (sq_nn _)) (sq_nn _)
    apply le_of_mul_le_mul_right _ he
    rw [← pow_two]
    exact h2.trans ((mul_le_mul_of_nonneg_right h1 (sq_nn z)).trans_eq (by ring))

theorem density_step {m n k : ℕ} (hm : Fintype.card ι = 2*m) (hn : n ≤ m)
    (hk : 1 ≤ k) (hkn : k ≤ n)
    (h : DensityBound ι (2*n) (2*k-1) (catalogue m n (2*k-1))) :
    DensityBound ι (2*n) (2*k) (catalogue m n (2*k)) := by
  have hcat (j : ℕ) (hj : j ≤ 2*n) : 0 ≤ catalogue m n j := by
    rw [← yang_catalogue hn hj]; exact (yang_pos ..).le
  have aux (j : ℕ) (hj : j ≤ 2*n) :
      DensityBound ι (2*n) j (catalogue m n j) ↔ Bound ι j (2*n-j) (catalogue m n j) := by
    have e := density_iff (ι := ι) (p := j) (q := 2*n-j) (hcat j hj)
    rwa [Nat.add_sub_of_le hj] at e
  exact (aux _ (by omega)).mpr (catalogue_step hm hn hk hkn ((aux _ (by omega)).mp h))

/-- The same inequality on every finite mixture, including mixtures built
from superpositions with different patterns of singly occupied modes. -/
theorem density_mixed {N p : ℕ} {B : ℝ} (h : DensityBound ι N p B)
    {x : State ι} (hx : Degree p x) {α : Type*} (A : Finset α)
    (z : α → State ι) (w : α → ℝ)
    (hz : ∀ i ∈ A, Degree N (z i)) (hw : ∀ i ∈ A, 0 ≤ w i)
    (htr : ∑ i ∈ A, w i * sq (z i) = 1) :
    ∑ i ∈ A, w i * rayleigh x (z i) ≤ B * sq x := by
  calc
    _ ≤ ∑ i ∈ A, (B * sq x) * (w i * sq (z i)) := by
      refine sum_le_sum fun i hi => ?_
      exact (mul_le_mul_of_nonneg_left (h _ _ hx (hz i hi)) (hw i hi)).trans_eq (by ring)
    _ = _ := by rw [← mul_sum,htr,mul_one]

end
end B26.Fock
