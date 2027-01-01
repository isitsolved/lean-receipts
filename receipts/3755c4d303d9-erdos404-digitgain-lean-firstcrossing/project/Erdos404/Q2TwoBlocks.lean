import Erdos404.Q2Saturation
open Erdos404.Foundations Finset
namespace Erdos404.Restart
noncomputable section

-- A low residue represented by an initial subset admits two different lifts modulo R*m.
def TwoLifts (b n : ℕ) (R m : ℤ) : Prop :=
  ∀ S : Finset ℕ, (∀ i ∈ S, i < n) →
    ∃ T : Finset ℕ, (∀ i ∈ T, i < n) ∧ ∃ z : ℤ, ¬m ∣ z ∧
      (∑ i ∈ T, risingProd b i) = (∑ i ∈ S, risingProd b i) + R*z

-- The normalized later sums can miss at most one class modulo m.
def TailCover (b n : ℕ) (R m : ℤ) : Prop :=
  ∃ c : ℤ, ∀ y : ℤ, ¬m ∣ y-c → ∃ T : Finset ℕ, (∀ i ∈ T, n ≤ i) ∧
    R^2 ∣ (∑ i ∈ T, risingProd b i) - R*y

theorem two_blocks_hit {b n : ℕ} {R m : ℤ}
    (lift : TwoLifts b n R m) (cover : TailCover b n R m)
    {S : Finset ℕ} (hs : ∀ i ∈ S, i < n) (y : ℤ) :
    ∃ U : Finset ℕ, R^2 ∣ (∑ i ∈ U, risingProd b i) -
      ((∑ i ∈ S, risingProd b i) + R*y) := by
  obtain ⟨c,h⟩ := cover
  have join (V : Finset ℕ) (hv : ∀ i ∈ V, i < n) (a : ℤ) (ha : ¬m ∣ a-c) :
      ∃ U : Finset ℕ, R^2 ∣ (∑ i ∈ U, risingProd b i) -
        ((∑ i ∈ V, risingProd b i) + R*a) := by
    obtain ⟨T,ht,hd⟩ := h a ha
    have ds : Disjoint V T := disjoint_left.mpr fun i hi hi' => (not_lt.mpr (ht i hi')) (hv i hi)
    refine ⟨V ∪ T,?_⟩
    rw [sum_union ds,add_sub_add_left_eq_sub]
    exact hd
  by_cases bad : m ∣ y-c
  · obtain ⟨V,hv,z,hz,e⟩ := lift S hs
    have good : ¬ m ∣ y-z-c := by
      intro hp
      have hc : m ∣ (y-c)-(y-z-c) := dvd_sub bad hp
      rw [show (y-c)-(y-z-c)=z by ring] at hc
      exact hz hc
    obtain ⟨U,hU⟩ := join V hv (y-z) good
    refine ⟨U,?_⟩
    rw [e] at hU
    convert hU using 1
    ring
  · exact join S hs y bad

theorem digit_of_two_blocks {p b n k : ℕ} {R m : ℤ}
    (target : (p:ℤ)^(k+1)=R^2) (low : R ∣ (p:ℤ)^k)
    (factor : ∀ i : ℕ, n ≤ i → R ∣ risingProd b i)
    (lift : TwoLifts b n R m) (cover : TailCover b n R m) :
    DigitSaturated p b k := by
  intro S z
  let A := S.filter (· < n)
  have left : ∀ i ∈ A, i < n := fun _ hi => (mem_filter.mp hi).2
  have right : R ∣ ∑ i ∈ S.filter (fun j => ¬j < n), risingProd b i :=
    dvd_sum fun i hi => factor i (not_lt.mp (mem_filter.mp hi).2)
  obtain ⟨y,hy⟩ := dvd_add right (dvd_mul_of_dvd_left low z)
  rw [target,← sum_filter_add_sum_filter_not S (· < n),add_assoc,hy]
  exact two_blocks_hit lift cover left y

theorem excludes_ternary_pair {a b : ℕ}
    (factor : ∀ i : ℕ, 27 ≤ i → (3:ℤ)^13 ∣ risingProd b i)
    (lift : TwoLifts b 27 (3^13) 9) (cover : TailCover b 27 (3^13) 9)
    (exactLevel : AbsoluteLevel 3 a (v 3 b+25)) : b ≤ a := by
  exact saturation_excludes (digit_of_two_blocks (by decide) (by decide) factor lift cover) exactLevel
end
end Erdos404.Restart
