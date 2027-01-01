import Erdos404.Q2TwoBlocks
open Erdos404.Foundations Finset
namespace Erdos404.Restart
noncomputable section

-- All values are in the coordinates of the earliest block. R is the product
-- of the earlier block multipliers. P describes guaranteed suffix targets.
def Guaranteed (b i : ℕ) (R M : ℤ) (P : ℤ → Prop) : Prop :=
  ∀ x, P x → ∃ S : Finset ℕ, (∀ r ∈ S, i ≤ r) ∧
    M ∣ (∑ r ∈ S, risingProd b r) - R*x

def BlockStep (b i j : ℕ) (R D M : ℤ) (P T : ℤ → Prop) : Prop :=
  ∀ x, P x → ∃ S : Finset ℕ, (∀ r ∈ S, i ≤ r ∧ r < j) ∧
    ∃ y, T y ∧ M ∣ R*x - ((∑ r ∈ S, risingProd b r) + (R*D)*y)

theorem guaranteed_step {b i j : ℕ} {R D M : ℤ} {P T : ℤ → Prop}
    (hij : i ≤ j) (hs : BlockStep b i j R D M P T) (ht : Guaranteed b j (R*D) M T) :
    Guaranteed b i R M P := by
  intro x hx
  obtain ⟨S,hS,y,hy,e⟩ := hs x hx
  obtain ⟨U,hU,d⟩ := ht y hy
  -- For empty S the interval order needs to be supplied independently.
  have ds : Disjoint S U := disjoint_left.mpr fun n hn hu =>
    (not_lt.mpr (hU n hu)) (hS n hn).2
  refine ⟨S ∪ U,?_,?_⟩
  · intro n hn
    rcases mem_union.mp hn with a|a
    · exact (hS n a).1
    · exact le_trans hij (hU n a)
  rw [sum_union ds]
  obtain ⟨u,hu⟩ := d
  obtain ⟨v,hv⟩ := e
  refine ⟨u-v,?_⟩
  linear_combination hu - hv

-- A congruence modulo d*m suffices even if the full modulus d*N is larger.
theorem lift_block_target {d u m N x a y : ℤ}
    (unit : ∃ v w : ℤ, u*v=1+N*w)
    (hit : d*m ∣ x-(a+d*u*y)) :
    ∃ z : ℤ, m ∣ z-y ∧ d*N ∣ x-(a+d*u*z) := by
  obtain ⟨v,w,hv⟩ := unit
  obtain ⟨q,hq⟩ := hit
  refine ⟨y+m*(v*q),by simp, -m*q*w,?_⟩
  linear_combination hq - d*m*q*hv

-- Only the low columns occupied by a prefix need to be filled.
def Occupied (b n : ℕ) (d x : ℤ) : Prop :=
  ∃ S : Finset ℕ, (∀ r ∈ S, r < n) ∧ d ∣ x-(∑ r ∈ S, risingProd b r)

theorem occupied_stop {p b n k : ℕ} {d u N : ℤ} {T : ℤ → Prop}
    (size : (p:ℤ)^(k+1)=d*N) (depth : d ∣ (p:ℤ)^k)
    (factor : ∀ i : ℕ, n ≤ i → d ∣ risingProd b i)
    (hs : BlockStep b 0 n 1 (d*u) (d*N) (Occupied b n d) T)
    (ht : Guaranteed b n (1*(d*u)) (d*N) T) :
    DigitSaturated p b k := by
  intro S z
  have low : Occupied b n d ((∑ i ∈ S, risingProd b i)+(p:ℤ)^k*z) := by
    refine ⟨S.filter (· < n), fun i hi => (mem_filter.mp hi).2, ?_⟩
    have right : d ∣ ∑ i ∈ S.filter (fun j => ¬j < n), risingProd b i :=
      dvd_sum fun i hi => factor i (not_lt.mp (mem_filter.mp hi).2)
    rw [← sum_filter_add_sum_filter_not S (· < n),add_assoc,add_sub_cancel_left]
    exact dvd_add right (dvd_mul_of_dvd_left depth z)
  obtain ⟨U,_,h⟩ := guaranteed_step (Nat.zero_le n) hs ht _ low
  rw [one_mul] at h
  rw [size]
  exact ⟨U,h⟩

-- An actual seed guarantees that a low column never disappears in the transition.
theorem live_column {b n : ℕ} {d u : ℤ} {T : ℤ → Prop}
    (seed : ∃ y, T y) {x : ℤ} (occ : Occupied b n d x) :
    ∃ z : ℤ, d ∣ z-x ∧ ∃ S : Finset ℕ, (∀ i ∈ S, i < n) ∧
      ∃ y, T y ∧ z = (∑ i ∈ S, risingProd b i)+d*u*y := by
  obtain ⟨y,hy⟩ := seed
  obtain ⟨S,hS,r,hr⟩ := occ
  refine ⟨(∑ i ∈ S, risingProd b i)+d*u*y,⟨u*y-r,?_⟩,S,hS,y,hy,rfl⟩
  linear_combination -hr

end
end Erdos404.Restart
