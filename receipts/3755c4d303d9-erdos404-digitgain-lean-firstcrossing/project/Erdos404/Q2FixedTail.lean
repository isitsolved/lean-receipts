import Erdos404.Q2Common
open scoped Classical
open Finset Erdos404.Three.Reduced
namespace Erdos404.Three.ZeroLift
noncomputable section
attribute [local instance] prime3
set_option maxHeartbeats 1400000

def tailSet (J x : ℕ) (A : Finset ℕ) :=
  A.filter fun n => target J x ∣ n.factorial

def band (J M x : ℕ) := (Icc (x+1) (x+3*M+5)).filter fun n =>
    target J x ∣ n.factorial ∧ ¬target M x ∣ n.factorial

lemma width (J M x : ℕ) : (band J M x).card ≤ 3*(M-J) := by
  let E := band J M x
  by_cases h : E.Nonempty
  · let a := E.min' h
    have ha : a ∈ E := min'_mem _ _
    have low := (mem_filter.mp ha).2.1
    unfold target at low
    rw [padicValNat_dvd_iff_le (Nat.factorial_ne_zero _)] at low
    have sub : E ⊆ Ico a (a+3*(M-J)) := by
      intro n hn
      refine mem_Ico.mpr ⟨min'_le _ _ hn,?_⟩
      by_contra! ge
      have hi := (mem_filter.mp hn).2.2
      unfold target at hi
      rw [padicValNat_dvd_iff_le (Nat.factorial_ne_zero _)] at hi
      have v := Erdos404.Restart.growth (p:=3) (a:=a) (b:=n) (t:=M-J) ge
      unfold Erdos404.Restart.v at v
      omega
    exact (card_le_card sub).trans (by rw [Nat.card_Ico];omega)
  · change E.card ≤ _
    rw [not_nonempty_iff_eq_empty.mp h,card_empty]
    exact Nat.zero_le _

lemma select {J M x : ℕ} (V : Finset (Finset ℕ))
    (sub : ∀ A ∈ V, tailSet J x A ⊆ band J M x) :
    ∃ B ⊆ band J M x, ∃ U ⊆ V, (∀ A ∈ U, tailSet J x A = B) ∧
       V.card ≤ 3^(3*(M-J))*U.card := by
  let E := (band J M x).powerset
  let F := fun B => (V.filter fun A => tailSet J x A = B).card
  have ne : E.Nonempty := ⟨∅,mem_powerset.mpr (empty_subset _)⟩
  obtain ⟨B,hB,h⟩ := exists_max_image E F ne
  refine ⟨B,mem_powerset.mp hB,V.filter (fun A => tailSet J x A = B),
    filter_subset _ _,fun A ha => (mem_filter.mp ha).2,?_⟩
  have e := sum_fiberwise_of_maps_to (s:=V) (t:=E) (g:=tailSet J x)
    (fun A ha => mem_powerset.mpr (sub A ha)) (fun _ => (1:ℕ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at e
  have u := sum_le_sum h
  rw [sum_const,nsmul_eq_mul] at u
  have bound : E.card ≤ 3^(3*(M-J)) := by
    unfold E
    rw [card_powerset]
    exact (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _).trans
      (Nat.pow_le_pow_right (by decide) (width J M x))
  exact e.symm.le.trans (u.trans (Nat.mul_le_mul_right _ bound))

lemma size {Y C V d : ℕ} (hy : 0 < Y) (hd : d*100000 ≤ Nat.log 3 Y*2)
    (big : Y^8734 < V^100000) (bound : V ≤ 3^d*C) : Y^8732 < C^100000 := by
  have e : (3^d)^100000 ≤ Y^2 := by
    rw [← pow_mul]
    refine (Nat.pow_le_pow_right (by decide : 0 < 3) hd).trans ?_
    rw [pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_log_le_self 3 hy.ne') _
  have t := big.trans_le (Nat.pow_le_pow_left bound 100000)
  rw [mul_pow,show 8734=2+8732 by decide,pow_add] at t
  exact Nat.lt_of_mul_lt_mul_left (t.trans_le (Nat.mul_le_mul_right _ e))

def Fixed (Y J M x : ℕ) := ∃ B ⊆ band J M x, ∃ U : Finset (Finset ℕ),
    Y^8732 < U.card^100000 ∧
    ∀ A ∈ U, tailSet J x A = B ∧
      (∀ n ∈ A, (x < n ∧ n ≤ x+3*M+5) ∧ ¬target M x ∣ n.factorial) ∧
      target M x ∣ x.factorial + ∑ n ∈ A, n.factorial

lemma fixed_of_rich {Y J M x : ℕ} (hy : 0 < Y)
    (hd : 3*(M-J)*100000 ≤ Nat.log 3 Y*2)
    (hr : Sharper.Rich Y M x) : Fixed Y J M x := by
  obtain ⟨V,big,h⟩ := hr
  have sub (A) (ha : A ∈ V) : tailSet J x A ⊆ band J M x := by
    intro n hn
    obtain ⟨i,j⟩ := mem_filter.mp hn
    obtain ⟨⟨lo,hi⟩,ne⟩ := (h A ha).1 n i
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨lo,hi⟩,j,ne⟩
  obtain ⟨B,hb,U,hu,same,card⟩ := select V sub
  exact ⟨B,hb,U,size hy hd big card,fun A ha => ⟨same A ha,h A (hu ha)⟩⟩
end
end Erdos404.Three.ZeroLift
