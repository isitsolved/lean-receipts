import Erdos404.Q2Extra
open scoped Classical
open Finset Erdos404.Strip Erdos404.Three.Reduced
namespace Erdos404.Three.Sharper
noncomputable section
set_option maxHeartbeats 1600000

def digit (M x d : ℕ) (A : Finset ℕ) :=
  ((x.factorial + ∑ n ∈ A, n.factorial) / target M x) % 3^d

def Common (M x d t : ℕ) := ∃ r < 3^d, ∃ S : Finset ℕ, t < S.card ∧
    ∀ T ⊆ S, ∃ A : Finset ℕ, S ∩ A = T ∧
      (∀ n ∈ A, (x < n ∧ n ≤ x+3*M+5) ∧ ¬target M x ∣ n.factorial) ∧
      target M x ∣ x.factorial + ∑ n ∈ A, n.factorial ∧ digit M x d A = r

lemma largest {α : Type} (V : Finset α) {q : ℕ} (hq : 0 < q) (f : α → ℕ)
    (hf : ∀ a ∈ V, f a < q) :
    ∃ r < q, V.card ≤ q * (V.filter fun a => f a = r).card := by
  let F := fun r => (V.filter fun a => f a = r).card
  obtain ⟨r,hr,h⟩ := exists_max_image (range q) F (nonempty_range_iff.mpr hq.ne')
  refine ⟨r,mem_range.mp hr,?_⟩
  have e := sum_fiberwise_of_maps_to (s:=V) (t:=range q) (g:=f)
    (fun a ha => mem_range.mpr (hf a ha)) (fun _ => (1:ℕ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at e
  have u := sum_le_sum h
  rw [sum_const,card_range,nsmul_eq_mul] at u
  exact e.symm.le.trans u

lemma common_of_rich {Y M x d t : ℕ} (hy : 0 < Y)
    (budget : (3*M+5+1078*t+220*d)*100000 ≤ Nat.log 3 Y*(8734*220))
    (rich : Rich Y M x) : Common M x d t := by
  obtain ⟨V,big,valid⟩ := rich
  obtain ⟨r,hr,large⟩ := largest V (by positivity : 0 < 3^d) (digit M x d)
    (fun _ _ => Nat.mod_lt _ (by positivity))
  let U := V.filter fun a => digit M x d a = r
  let E := Icc (x+1) (x+3*M+5)
  have inc (A) (ha : A ∈ U) : A ⊆ E := by
    intro n hn
    exact ((valid A (mem_filter.mp ha).1).1 n hn).1 |> fun h => mem_Icc.mpr ⟨h.1,h.2⟩
  have ex : ∃ S ∈ U.shatterer, t < S.card := by
    by_contra! no
    have small := scale_choice (weighted inc no)
    have len : E.card ≤ 3*M+5 := by unfold E;rw [Nat.card_Icc];omega
    have bound : V.card^220 ≤ 3^(E.card+1078*t+220*d) := by
      refine (Nat.pow_le_pow_left large 220).trans ?_
      rw [mul_pow,← pow_mul, Nat.mul_comm d,add_comm (E.card+1078*t),pow_add]
      exact Nat.mul_le_mul_left _ small
    have ub := Nat.pow_le_pow_left bound 100000
    rw [pow_right_comm V.card,← pow_mul (3:ℕ)] at ub
    have base := Nat.pow_log_le_self 3 hy.ne'
    have q := ub.trans (Nat.pow_le_pow_right (by decide : 0 < 3)
      ((Nat.mul_le_mul_right 100000 (Nat.add_le_add_right (Nat.add_le_add_right len (1078*t)) (220*d))).trans budget))
    rw [pow_mul, pow_mul] at q
    exact (not_le_of_gt (Nat.pow_lt_pow_left big (by decide : 220 ≠ 0)))
      (q.trans (Nat.pow_le_pow_left (Nat.pow_le_pow_left base _) _))
  obtain ⟨S,hs,size⟩ := ex
  refine ⟨r,hr,S,size,?_⟩
  intro T ht
  obtain ⟨A,ha,e⟩ := (mem_shatterer.mp hs) ht
  obtain ⟨va,da⟩ := mem_filter.mp ha
  exact ⟨A,e,(valid A va).1,(valid A va).2,da⟩

def Options (Y M x : ℕ) :=
  Common M x 0 (3*Nat.log 3 Y/200) ∧
  Common M x (Nat.log 3 Y/25) (17*Nat.log 3 Y/2500)

theorem options3 {Y : ℕ} (h : 2147483649 ≤ Nat.log 3 Y) :
    let M := Nat.log 3 Y - 1 + 2*(Nat.log 3 Y / 2660 - 12)
    floorRate 3 2147483648 ≤ (((Icc 1 Y).filter (Options Y M)).card:ℝ)/Y := by
  intro M
  have hy : 0 < Y := by by_contra! hh;rw [show Y=0 by omega] at h;simp at h
  refine (rich3 h).trans (div_le_div_of_nonneg_right ?_ (by positivity))
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  obtain ⟨a,b⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨a,common_of_rich hy (by omega) b,common_of_rich hy (by omega) b⟩
end
end Erdos404.Three.Sharper
