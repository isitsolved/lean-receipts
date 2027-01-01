import Erdos404.Q2EighthGain
open scoped Classical
open Finset Erdos404.Strip Erdos404.Three.Reduced Erdos404.Three.ZeroLift
namespace Erdos404.Three.Eighth
noncomputable section
set_option maxHeartbeats 1600000
lemma blocks (t : ℕ) : 3^(121*t) ∣ (243*t).factorial := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ,Nat.mul_succ,pow_add]
    exact dvd_trans (mul_dvd_mul ih (by decide +kernel : 3^121 ∣ Nat.factorial 243))
      (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

lemma width (J M x : ℕ) : (ZeroLift.band J M x).card ≤ 243*((M-J+120)/121) := by
  let E := ZeroLift.band J M x
  by_cases h : E.Nonempty
  · let a := E.min' h
    have ha : a ∈ E := min'_mem _ _
    have low := (mem_filter.mp ha).2.1
    have sub : E ⊆ Ico a (a+243*((M-J+120)/121)) := by
      intro n hn
      refine mem_Ico.mpr ⟨min'_le _ _ hn,?_⟩
      by_contra! ge
      have hi := (mem_filter.mp hn).2.2
      apply hi
      refine dvd_trans ?_ (dvd_trans (Nat.factorial_mul_factorial_dvd_factorial_add _ _) (Nat.factorial_dvd_factorial ge))
      refine dvd_trans ?_ (mul_dvd_mul low (blocks ((M-J+120)/121)))
      unfold target
      rw [← pow_add]
      exact pow_dvd_pow _ (by omega)
    exact (card_le_card sub).trans (by rw [Nat.card_Ico];omega)
  · change E.card ≤ _
    rw [not_nonempty_iff_eq_empty.mp h,card_empty]
    exact Nat.zero_le _

lemma select {J M x : ℕ} (V : Finset (Finset ℕ))
    (sub : ∀ A ∈ V, tailSet J x A ⊆ ZeroLift.band J M x) :
    ∃ B ⊆ ZeroLift.band J M x, ∃ U ⊆ V, (∀ A ∈ U, tailSet J x A = B) ∧
       V.card ≤ 3^(154*((M-J+120)/121))*U.card := by
  let E := (ZeroLift.band J M x).powerset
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
  have bound : E.card ≤ 3^(154*((M-J+120)/121)) := by
    unfold E
    rw [card_powerset]
    refine (Nat.pow_le_pow_right (by decide : 0 < 2) (width J M x)).trans ?_
    rw [pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by decide : 2^243 ≤ 3^154) _
  exact e.symm.le.trans (u.trans (Nat.mul_le_mul_right _ bound))

lemma size {Y C V d : ℕ} (hy : 0 < Y) (hd : d*100000 ≤ Nat.log 3 Y*69)
    (big : Y^8739 < V^100000) (bound : V ≤ 3^d*C) : Y^8670 < C^100000 := by
  have e : (3^d)^100000 ≤ Y^69 := by
    rw [← pow_mul]
    refine (Nat.pow_le_pow_right (by decide : 0 < 3) hd).trans ?_
    rw [pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_log_le_self 3 hy.ne') _
  have t := big.trans_le (Nat.pow_le_pow_left bound 100000)
  rw [mul_pow,show 8739=69+8670 by decide,pow_add] at t
  exact Nat.lt_of_mul_lt_mul_left (t.trans_le (Nat.mul_le_mul_right _ e))

def Fixed (Y J M x : ℕ) := ∃ B ⊆ ZeroLift.band J M x, ∃ U : Finset (Finset ℕ),
    Y^8670 < U.card^100000 ∧
    ∀ A ∈ U, tailSet J x A = B ∧
      (∀ n ∈ A, (x < n ∧ n ≤ x+3*M+5) ∧ ¬target M x ∣ n.factorial) ∧
      target M x ∣ x.factorial + ∑ n ∈ A, n.factorial

lemma fixed_of_rich {Y J M x : ℕ} (hy : 0 < Y)
    (hd : 154*((M-J+120)/121)*100000 ≤ Nat.log 3 Y*69)
    (hr : Eighth.Rich Y M x) : Fixed Y J M x := by
  obtain ⟨V,big,h⟩ := hr
  have sub (A) (ha : A ∈ V) : tailSet J x A ⊆ ZeroLift.band J M x := by
    intro n hn
    obtain ⟨i,j⟩ := mem_filter.mp hn
    obtain ⟨⟨lo,hi⟩,ne⟩ := (h A ha).1 n i
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨lo,hi⟩,j,ne⟩
  obtain ⟨B,hb,U,hu,same,card⟩ := Eighth.select V sub
  exact ⟨B,hb,U,size hy hd big card,fun A ha => ⟨same A ha,h A (hu ha)⟩⟩
lemma scale_choice {C n d : ℕ} (h : C*200^n ≤ 201^n*200^d) :
    C^220 ≤ 3^(n+1062*d) := by
  have a : 201^220 ≤ 3*200^220 := by decide +kernel
  have b : 200^220 ≤ 3^1062 := by decide +kernel
  have t := Nat.pow_le_pow_left h 220
  rw [mul_pow,mul_pow, pow_right_comm (201:ℕ) n, pow_right_comm (200:ℕ) d,
      pow_right_comm (200:ℕ) n] at t
  have u := t.trans (Nat.mul_le_mul (Nat.pow_le_pow_left a n) (Nat.pow_le_pow_left b d))
  rw [mul_pow,mul_right_comm,← pow_mul (3:ℕ) 1062,← pow_add] at u
  exact Nat.le_of_mul_le_mul_right u (by positivity)

def newLevel (L : ℕ) := L-1+2*(L/1555-12)

theorem gain {L : ℕ} (h : 2147483649 ≤ L) :
    L/1880 ≤ newLevel L-old L ∧ 154*((newLevel L-old L+120)/121)*100000 ≤ L*69 := by
  unfold old newLevel
  omega

def Joint (Y J M x : ℕ) := ∃ B ⊆ ZeroLift.band J M x, ∃ U : Finset (Finset ℕ),
    Y^8670 < U.card^100000 ∧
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
    have small := Eighth.scale_choice (weighted (d:=3*L/200) inc (fun S hs => by have := no S hs;omega))
    have len : E.card ≤ 3*M+5 := by unfold E;rw [Nat.card_Icc];omega
    have slack : (E.card+1062*(3*L/200))*100000 ≤ L*(8670*220) := by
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
  refine (Eighth.rich3 h).trans (div_le_div_of_nonneg_right ?_ (by positivity))
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  obtain ⟨a,b⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨a,joint_of_fixed h rfl hj (Eighth.fixed_of_rich hy (gain h).2 b)⟩
end
end Erdos404.Three.Eighth
