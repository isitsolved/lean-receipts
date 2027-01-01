import Erdos404.Q2FixedTail
import Erdos404.Q2ZeroLift
open scoped Classical
open Finset Erdos404.Strip Erdos404.Three.Reduced
namespace Erdos404.Three.ZeroLift
noncomputable section
set_option maxHeartbeats 1600000

def old (L : ℕ) := L-1+2*(L/2660-12)
def newLevel (L : ℕ) := L-1+2*(L/2640-12)

theorem gain {L : ℕ} (h : 2147483649 ≤ L) :
    L/180000 ≤ newLevel L-old L ∧ 3*(newLevel L-old L)*100000 ≤ L*2 := by
  unfold old newLevel
  omega

lemma split_zero {J M x : ℕ} {A B : Finset ℕ} (h : J ≤ M)
    (tail : tailSet J x A = B)
    (hit : target M x ∣ x.factorial + ∑ n ∈ A, n.factorial) :
    target J x ∣ x.factorial + ∑ n ∈ A \ B, n.factorial ∧
    Sharper.digit J x (M-J) A = 0 := by
  have p : target M x = target J x * 3^(M-J) := by
    unfold target
    rw [← pow_add]
    congr 1
    omega
  have e := dvd_trans (show target J x ∣ target M x by rw [p];exact dvd_mul_right _ _) hit
  constructor
  · have sub : B ⊆ A := by rw [← tail];exact filter_subset _ _
    have hb : target J x ∣ ∑ n ∈ B, n.factorial := by
      rw [← tail]
      exact dvd_sum fun n hn => (mem_filter.mp hn).2
    rw [← sum_sdiff sub,← add_assoc] at e
    exact (Nat.dvd_add_left hb).mp e
  · unfold Sharper.digit
    obtain ⟨v,hv⟩ := hit
    rw [hv,p,mul_assoc,Nat.mul_div_cancel_left _ (by unfold target;positivity)]
    exact Nat.mod_eq_zero_of_dvd (dvd_mul_right _ _)

def Joint (Y J M x : ℕ) := ∃ B ⊆ band J M x, ∃ U : Finset (Finset ℕ),
    Y^8732 < U.card^100000 ∧
    (∀ A ∈ U, tailSet J x A = B ∧
      (∀ n ∈ A, (x < n ∧ n ≤ x+3*M+5) ∧ ¬target M x ∣ n.factorial) ∧
      target M x ∣ x.factorial + ∑ n ∈ A, n.factorial) ∧
    (∀ A ∈ U, target J x ∣ x.factorial + ∑ n ∈ A \ B, n.factorial ∧
      Sharper.digit J x (M-J) A = 0) ∧
    ∃ S : Finset ℕ, 3*Nat.log 3 Y < 200*S.card ∧ Disjoint S B ∧ U.Shatters S

lemma joint_of_fixed {Y M J x : ℕ} (lo : 2147483649 ≤ Nat.log 3 Y)
    (eq : M = newLevel (Nat.log 3 Y)) (hj : J ≤ M)
    (rich : Fixed Y J M x) : Joint Y J M x := by
  obtain ⟨B,hB,U,big,valid⟩ := rich
  refine ⟨B,hB,U,big,valid,fun A ha => split_zero hj (valid A ha).1 (valid A ha).2.2,?_⟩
  let L := Nat.log 3 Y
  let E := Icc (x+1) (x+3*M+5)
  have inc (A) (ha : A ∈ U) : A ⊆ E := by
    intro n hn
    have e := (valid A ha).2.1 n hn
    exact mem_Icc.mpr ⟨e.1.1,e.1.2⟩
  have ex : ∃ S ∈ U.shatterer, 3*L < 200*S.card := by
    by_contra! no
    have small := scale_choice (weighted (d:=3*L/200) inc (fun S hs => by have := no S hs;omega))
    have len : E.card ≤ 3*M+5 := by unfold E;rw [Nat.card_Icc];omega
    have slack : (E.card+1078*(3*L/200))*100000 ≤ L*(8732*220) := by
      unfold newLevel at eq
      unfold L at *
      omega
    have ub := Nat.pow_le_pow_left small 100000
    rw [pow_right_comm U.card,← pow_mul (3:ℕ)] at ub
    have base : 3^L ≤ Y := Nat.pow_log_le_self _ (by rintro rfl;simp at lo)
    have q := ub.trans (Nat.pow_le_pow_right (by decide : 0 < 3) slack)
    rw [pow_mul, pow_mul] at q
    exact (not_le_of_gt (Nat.pow_lt_pow_left big (by decide : 220 ≠ 0)))
      (q.trans (Nat.pow_le_pow_left (Nat.pow_le_pow_left base _) _))
  obtain ⟨S,hs,size⟩ := ex

  have sh := mem_shatterer.mp hs
  refine ⟨S,size,?_,sh⟩
  obtain ⟨A,hA,e⟩ := sh (empty_subset S)
  have sub : B ⊆ A := by rw [← (valid A hA).1]; exact filter_subset _ _
  exact Disjoint.mono_right sub (Finset.disjoint_iff_inter_eq_empty.mpr e)

theorem joint3 {Y : ℕ} (h : 2147483649 ≤ Nat.log 3 Y) :
    let L := Nat.log 3 Y
    floorRate 3 2147483648 ≤ (((Icc 1 Y).filter (Joint Y (old L) (newLevel L))).card:ℝ)/Y := by
  intro L
  have hy : 0 < Y := by by_contra! hh;rw [show Y=0 by omega] at h;simp at h
  have hj : old L ≤ newLevel L := by unfold old newLevel;omega
  refine (rich3 h).trans (div_le_div_of_nonneg_right ?_ (by positivity))
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  obtain ⟨a,b⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨a,joint_of_fixed h rfl hj (fixed_of_rich hy (gain h).2 b)⟩
end
end Erdos404.Three.ZeroLift
