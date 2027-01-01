import Erdos404.Q2ReducedPower
import Mathlib.Combinatorics.SetFamily.Shatter
open scoped Classical
open Finset Erdos404.Strip
namespace Erdos404.Three.Reduced
noncomputable section
set_option maxHeartbeats 1400000

lemma weighted {U : Finset (Finset ℕ)} {E : Finset ℕ} {d : ℕ}
    (he : ∀ S ∈ U, S ⊆ E) (h : ∀ S ∈ U.shatterer, S.card ≤ d) :
    U.card * 200^E.card ≤ 201^E.card * 200^d := by
  have incl : U.shatterer ⊆ E.powerset := by
    intro S hs
    obtain ⟨t,ht,st⟩ := (mem_shatterer.mp hs).exists_superset
    exact mem_powerset.mpr (st.trans (he t ht))
  have total : ∑ S ∈ E.powerset, (200:ℕ)^(E \ S).card = 201^E.card := by
    have e := Finset.prod_add (fun _ : ℕ => (1:ℕ)) (fun _ => 200) E
    simpa only [prod_const_one,one_mul,prod_const,show (1:ℕ)+200=201 from rfl] using e.symm
  refine (Nat.mul_le_mul_right _ (card_le_card_shatterer U)).trans ?_
  rw [← Nat.nsmul_eq_mul,← sum_const,← total,sum_mul]
  refine le_trans (b:=∑ S ∈ U.shatterer, 200^(E \ S).card * 200^d) ?_
    (sum_le_sum_of_subset_of_nonneg incl (fun _ _ _ => Nat.zero_le _))
  apply sum_le_sum
  intro S hs
  rw [← pow_add,card_sdiff_of_subset (mem_powerset.mp (incl hs))]
  exact Nat.pow_le_pow_right (by decide) (by have := h S hs;omega)

lemma scale_choice {C n d : ℕ} (h : C*200^n ≤ 201^n*200^d) :
    C^220 ≤ 3^(n+1078*d) := by
  have a : 201^220 ≤ 3*200^220 := by decide +kernel
  have b : 200^220 ≤ 3^1078 := by decide +kernel
  have t := Nat.pow_le_pow_left h 220
  rw [mul_pow,mul_pow, pow_right_comm (201:ℕ) n, pow_right_comm (200:ℕ) d,
      pow_right_comm (200:ℕ) n] at t
  have u := t.trans (Nat.mul_le_mul (Nat.pow_le_pow_left a n) (Nat.pow_le_pow_left b d))
  rw [mul_pow,mul_right_comm,← pow_mul (3:ℕ) 1078,← pow_add] at u
  exact Nat.le_of_mul_le_mul_right u (by positivity)

lemma choices {Y M x : ℕ} (lo : 2147483649 ≤ Nat.log 3 Y)
    (eq : M = Nat.log 3 Y - 1 + 2*(Nat.log 3 Y / 4010 - 12))
    (rich : Rich Y M x) :
    ∃ S : Finset ℕ, 3*Nat.log 3 Y < 200*S.card ∧
      ∀ T ⊆ S, ∃ A : Finset ℕ, S ∩ A = T ∧
        (∀ n ∈ A, (x < n ∧ n ≤ x+3*M+5) ∧ ¬target M x ∣ n.factorial) ∧
        target M x ∣ x.factorial + ∑ n ∈ A, n.factorial := by
  obtain ⟨U,big,valid⟩ := rich
  let L := Nat.log 3 Y
  let E := Icc (x+1) (x+3*M+5)
  have inc (A) (ha : A ∈ U) : A ⊆ E := by
    intro n hn
    have e := (valid A ha).1 n hn
    exact mem_Icc.mpr ⟨e.1.1,e.1.2⟩
  have ex : ∃ S ∈ U.shatterer, 3*L < 200*S.card := by
    by_contra! no
    have small := scale_choice (weighted (d:=3*L/200) inc (fun S hs => by have := no S hs;omega))
    have len : E.card ≤ 3*M+5 := by unfold E;rw [Nat.card_Icc];omega
    have slack : (E.card+1078*(3*L/200))*10000 ≤ L*(873*220) := by
      unfold L at *
      omega
    have ub := Nat.pow_le_pow_left small 10000
    rw [pow_right_comm U.card,← pow_mul (3:ℕ)] at ub
    have base : 3^L ≤ Y := Nat.pow_log_le_self _ (by rintro rfl;simp at lo)
    have q := ub.trans (Nat.pow_le_pow_right (by decide : 0 < 3) slack)
    rw [pow_mul, pow_mul] at q
    exact (not_le_of_gt (Nat.pow_lt_pow_left big (by decide : 220 ≠ 0)))
      (q.trans (Nat.pow_le_pow_left (Nat.pow_le_pow_left base _) _))
  obtain ⟨S,hs,size⟩ := ex
  refine ⟨S,size,?_⟩
  intro T ht
  obtain ⟨A,ha,e⟩ := (mem_shatterer.mp hs) ht
  exact ⟨A,e,valid A ha⟩

def Flexible (Y M x : ℕ) := ∃ S : Finset ℕ, 3*Nat.log 3 Y < 200*S.card ∧
    ∀ T ⊆ S, ∃ A : Finset ℕ, S ∩ A = T ∧
      (∀ n ∈ A, (x < n ∧ n ≤ x+3*M+5) ∧ ¬target M x ∣ n.factorial) ∧
      target M x ∣ x.factorial + ∑ n ∈ A, n.factorial

theorem flexible3 {Y : ℕ} (h : 2147483649 ≤ Nat.log 3 Y) :
    let M := Nat.log 3 Y - 1 + 2*(Nat.log 3 Y / 4010 - 12)
    floorRate 3 2147483648 ≤ (((Icc 1 Y).filter (Flexible Y M)).card:ℝ)/Y := by
  intro M
  refine (rich3 h).trans (div_le_div_of_nonneg_right ?_ (by positivity))
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  obtain ⟨a,b⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨a,choices h rfl b⟩
end
end Erdos404.Three.Reduced
