import Erdos404.Q2Inverse
open Erdos404.Foundations Finset
namespace Erdos404.Restart
noncomputable section

def DigitSaturated (p b k : ℕ) : Prop :=
  ∀ (S : Finset ℕ) (z : ℤ), ∃ R : Finset ℕ,
    (p:ℤ)^(k+1) ∣ (∑ i ∈ R, risingProd b i) -
      ((∑ i ∈ S, risingProd b i) + (p:ℤ)^k*z)

theorem digit_extend {p a b k : ℕ} [hp : Fact p.Prime] (ha : a < b)
    (h : HasFactSumDiv p a (v p b+k)) (hb : DigitSaturated p b k) :
    HasFactSumDiv p a (v p b+k+1) := by
  obtain ⟨S,hs,hd⟩ := h
  let T := S.filter (· < b)
  let V := S.filter (fun i => ¬ i < b)
  let D := V.image (· - b)
  have split : ∑ i ∈ T, i.factorial + ∑ i ∈ V, i.factorial = ∑ i ∈ S, i.factorial :=
    sum_filter_add_sum_filter_not S (· < b) Nat.factorial
  have ev : D.image (b+·) = V := by
    ext n
    constructor
    · intro hn
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      have : ¬ j < b := (mem_filter.mp hj).2
      rwa [show b+(j-b)=j by omega]
    · intro hn
      have : ¬ n < b := (mem_filter.mp hn).2
      exact mem_image.mpr ⟨n-b,mem_image.mpr ⟨n,hn,rfl⟩,by omega⟩
  obtain ⟨u,hu⟩ := (show p^(v p b) ∣ b.factorial from pow_padicValNat_dvd)
  have hn : ¬ p ∣ u := by
    intro he
    apply pow_succ_padicValNat_not_dvd (p:=p) (Nat.factorial_ne_zero b)
    change p^(v p b+1) ∣ b.factorial
    rw [pow_succ,hu]
    exact Nat.mul_dvd_mul_left _ he
  have hz := Nat.gcd_eq_gcd_ab u p
  rw [(hp.out.coprime_iff_not_dvd.mpr hn).symm.gcd_eq_one] at hz
  push_cast at hz
  obtain ⟨q,hq⟩ := hd
  obtain ⟨R,r,hr⟩ := hb D (-Nat.gcdA u p * q)
  let U := R.image (b+·)
  have ds : Disjoint T U := by
    rw [disjoint_left]
    intro i hi hi'
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi'
    have := (mem_filter.mp hi).2
    omega
  refine ⟨T ∪ U,?_,?_⟩
  · intro i hi
    rcases mem_union.mp hi with hi|hi
    · exact hs _ (mem_filter.mp hi).1
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    omega
  have eval (A : Finset ℕ) : ∑ n ∈ A.image (b+·), (n.factorial:ℤ) =
      (b.factorial:ℤ)*∑ i ∈ A, risingProd b i := by
    rw [sum_image (by intro i _ j _ h;exact Nat.add_left_cancel h),mul_sum]
    exact sum_congr rfl fun i _ => (risingProd_nat_mul_factorial b i).symm
  rw [← split] at hq
  have prev : (a.factorial:ℤ)+((∑ n ∈ T, (n.factorial:ℤ)) + ∑ n ∈ V, (n.factorial:ℤ)) =
      (p:ℤ)^(v p b+k)*q := by exact_mod_cast hq
  rw [← ev,eval,hu,Nat.cast_mul,Nat.cast_pow,pow_add] at prev
  rw [sum_union ds]
  suffices goal : (p:ℤ)^(v p b+k+1) ∣ (a.factorial:ℤ)+
      ((∑ n ∈ T, (n.factorial:ℤ)) + ∑ n ∈ U, (n.factorial:ℤ)) by exact_mod_cast goal
  unfold U
  rw [eval,hu,Nat.cast_mul,Nat.cast_pow,pow_succ,pow_add]
  refine ⟨(u:ℤ)*r + Nat.gcdB u p*q,?_⟩
  rw [pow_succ] at hr
  linear_combination prev + (p:ℤ)^(v p b)*u*hr + (p:ℤ)^(v p b)*(p:ℤ)^k*q*hz

theorem saturation_excludes {p a b k : ℕ} [Fact p.Prime] (hs : DigitSaturated p b k)
    (h : AbsoluteLevel p a (v p b+k)) : b ≤ a :=
  le_of_not_gt fun ha => h.2 (digit_extend ha h.1 hs)
end
end Erdos404.Restart
