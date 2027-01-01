import Erdos404.Q2EighthJoint
open scoped Classical
open Finset Erdos404.Strip Erdos404.Three.Reduced
namespace Erdos404.Three.Eighth
noncomputable section
set_option maxHeartbeats 1200000

theorem compare {L : ℕ} (h : 2147483649 ≤ L) :
    let J := ZeroLift.old L
    let P := Deep.newLevel L
    let M := newLevel L
    J ≤ P ∧ P ≤ M ∧ 110*(P-J) ≤ 100*(M-J) ∧ 100*(M-J) ≤ 111*(P-J) ∧ L/19500 ≤ M-P := by
  dsimp [ZeroLift.old,Deep.newLevel,newLevel]
  omega

lemma nested {J I x : ℕ} (h : J ≤ I) (A : Finset ℕ) :
    ZeroLift.tailSet I x (ZeroLift.tailSet J x A) = ZeroLift.tailSet I x A := by
  have dv : target J x ∣ target I x := pow_dvd_pow _ (by omega)
  ext n
  simp only [ZeroLift.tailSet,mem_filter]
  exact ⟨fun a => ⟨a.1.1,a.2⟩,fun a => ⟨⟨a.1,dvd_trans dv a.2⟩,a.2⟩⟩

-- The witnesses, the free positions and the master set B are chosen before I.
def Through (Y J M x : ℕ) := ∃ B ⊆ ZeroLift.band J M x, ∃ U : Finset (Finset ℕ),
    Y^8670 < U.card^100000 ∧
    (∃ S : Finset ℕ, 3*Nat.log 3 Y < 200*S.card ∧ Disjoint S B ∧ U.Shatters S) ∧
    ∀ I ∈ Icc J M, ∀ A ∈ U,
      ZeroLift.tailSet I x A = ZeroLift.tailSet I x B ∧
      target I x ∣ x.factorial + ∑ n ∈ A \ ZeroLift.tailSet I x B, n.factorial ∧
      Sharper.digit I x (M-I) A = 0 ∧
      (∀ n ∈ A, (x < n ∧ n ≤ x+3*M+5) ∧ ¬target M x ∣ n.factorial) ∧
      target M x ∣ x.factorial + ∑ n ∈ A, n.factorial

lemma through_of_joint {Y J M x : ℕ} (h : Joint Y J M x) : Through Y J M x := by
  obtain ⟨B,hb,U,c,hU,_,s⟩ := h
  refine ⟨B,hb,U,c,s,?_⟩
  intro I hi A ha
  obtain ⟨l,u⟩ := mem_Icc.mp hi
  obtain ⟨e,good,hit⟩ := hU A ha
  have t : ZeroLift.tailSet I x A = ZeroLift.tailSet I x B := by
    rw [← e,nested l]
  have z := ZeroLift.split_zero u t hit
  exact ⟨t,z.1,z.2,good,hit⟩

theorem through3 {Y : ℕ} (h : 2147483649 ≤ Nat.log 3 Y) :
    let L := Nat.log 3 Y
    floorRate 3 2147483648 ≤ (((Icc 1 Y).filter (Through Y (ZeroLift.old L) (newLevel L))).card:ℝ)/Y := by
  intro L
  refine (joint3 h).trans (div_le_div_of_nonneg_right ?_ (by positivity))
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  obtain ⟨a,b⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨a,through_of_joint b⟩
end
end Erdos404.Three.Eighth
