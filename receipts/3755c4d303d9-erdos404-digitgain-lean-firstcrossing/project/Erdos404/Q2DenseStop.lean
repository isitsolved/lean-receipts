import Erdos404.Q2TransferLaw
open Erdos404.Foundations Finset
namespace Erdos404.Restart
noncomputable section

/-- Membership in the computed support, at the reduced precision d*m. -/
def ReducedHit (b n : ℕ) (d u m : ℤ) (T : ℤ → Prop) (x : ℤ) : Prop :=
  ∃ S : Finset ℕ, (∀ i ∈ S, i < n) ∧ ∃ y, T y ∧
    d*m ∣ x - ((∑ i ∈ S, risingProd b i) + d*u*y)

/-- Translation by one digit suffices when the finite test is an equality. -/
theorem shift_all {C : ℤ → Prop} {d : ℤ}
    (step : ∀ x, C x ↔ C (x+d)) {x : ℤ} (hx : C x) (j : ℤ) :
    C (x+d*j) := by
  have pos : ∀ a : ℕ, ∀ z, C z ↔ C (z+d*(a:ℤ)) := by
    intro a
    induction a with
    | zero => simp
    | succ a ih =>
      intro z
      rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc]
      exact (ih z).trans (step _)
  cases j with
  | ofNat a => exact (pos a x).mp hx
  | negSucc a =>
    apply (pos (a+1) _).mpr
    rw [Int.negSucc_eq]
    convert hx using 1
    push_cast
    ring

/-- A nonempty periodic suffix guarantee and the cyclic test imply saturation. -/
theorem dense_stop {p b n k : ℕ} {d u m N : ℤ} {T : ℤ → Prop}
    (size : (p:ℤ)^(k+1)=d*N) (depth : d ∣ (p:ℤ)^k)
    (factor : ∀ i : ℕ, n ≤ i → d ∣ risingProd b i)
    (unit : ∃ v w : ℤ, u*v=1+N*w)
    (seed : ∃ y, T y)
    (period : ∀ y z, T y → m ∣ z-y → T z)
    (test : ∀ x, ReducedHit b n d u m T x ↔ ReducedHit b n d u m T (x+d))
    (ht : Guaranteed b n (1*(d*u)) (d*N) T) :
    DigitSaturated p b k := by
  refine occupied_stop size depth factor ?_ ht
  intro x occ
  obtain ⟨z,⟨r,hr⟩,S,hS,y,hy,he⟩ := live_column (u:=u) seed occ
  have hz : ReducedHit b n d u m T z := by
    refine ⟨S,hS,y,hy,?_⟩
    rw [he, sub_self]
    exact dvd_zero _
  have hit := shift_all test hz (-r)
  rw [show z + d * -r = x by linear_combination hr] at hit
  obtain ⟨U,hU,t,ht',h⟩ := hit
  obtain ⟨q,hq,hfull⟩ := lift_block_target unit h
  refine ⟨U,fun i hi => ⟨Nat.zero_le i,hU i hi⟩,q,period t q ht' hq,?_⟩
  simpa only [one_mul] using hfull

end
end Erdos404.Restart
