import Frankl78.CrownTailHistogram

namespace Frankl78
set_option maxHeartbeats 7000000
open scoped Classical

private theorem tail_tangent_v48 (k x : ℕ) : 2*k*x≤x*x+k*k := by
  nlinarith [sq_nonneg ((x:ℤ)-k)]

private theorem tail_arithmetic_v48 {B e : ℕ}
    (hd : (B=14 ∧ e=6) ∨ (B=15 ∧ e=6) ∨ (B=16 ∧ e=7) ∨ (B=17 ∧ e=7) ∨
          (B=18 ∧ e=9) ∨ (B=19 ∧ e=10) ∨ (B=20 ∧ e=11) ∨ (B=21 ∧ e=11) ∨
          (B=22 ∧ e=12) ∨ (B=23 ∧ e=13)) : TailFloorCheckV27 B e := by
  intro R a b c d hh
  generalize heq : B-1-a.val-b.val-c.val-d.val = x at hh
  rcases hh with ⟨hr,hpop,h3,h4,h5,h6,h3t,h4t,h5t,h6t,h7,h7',hcost,hpair⟩
  have hlt : R.val≤5 → a.val≤5 ∧ b.val≤1 ∧ c.val=0 := by
    intro h
    interval_cases R.val <;> norm_num [Nat.choose] at h4 h5 h6 <;> omega
  have h8 := tail_tangent_v48 8 x
  have h9 := tail_tangent_v48 9 x
  have h10 := tail_tangent_v48 10 x
  have h11 := tail_tangent_v48 11 x
  have h12 := tail_tangent_v48 12 x
  have hcases' : (a.val≤5 ∧ b.val=1 ∧ c.val=0) ∨ c.val=1 ∨ 1≤d.val ∨ (a.val≤1 ∧ b.val=0 ∧ c.val=0 ∧ x≤4) := by
    by_cases hl : R.val≤4
    · interval_cases R.val <;> norm_num [Nat.choose] at h3 h4 h5 h6 <;> omega
    · omega
  clear h3 h4 h5 h6 h3t h4t h5t heq
  clear hlt hr h6t h7 h7'
  omega

private theorem tailFloor_14 : TailFloorCheckV27 14 6 := tail_arithmetic_v48 (by decide)

private theorem tailFloor_15 : TailFloorCheckV27 15 6 := tail_arithmetic_v48 (by decide)

private theorem tailFloor_16 : TailFloorCheckV27 16 7 := tail_arithmetic_v48 (by decide)

private theorem tailFloor_17 : TailFloorCheckV27 17 7 := tail_arithmetic_v48 (by decide)

private theorem tailFloor_18 : TailFloorCheckV27 18 9 := tail_arithmetic_v48 (by decide)

private theorem tailFloor_19 : TailFloorCheckV27 19 10 := tail_arithmetic_v48 (by decide)

private theorem tailFloor_20 : TailFloorCheckV27 20 11 := tail_arithmetic_v48 (by decide)

private theorem tailFloor_21 : TailFloorCheckV27 21 11 := tail_arithmetic_v48 (by decide)

private theorem tailFloor_22 : TailFloorCheckV27 22 12 := tail_arithmetic_v48 (by decide)

private theorem tailFloor_23 : TailFloorCheckV27 23 13 := tail_arithmetic_v48 (by decide)

def tailFloorV27 (B : ℕ) : ℕ :=
  match B with
  | 14 => 6
  | 15 => 6
  | 16 => 7
  | 17 => 7
  | 18 => 9
  | 19 => 10
  | 20 => 11
  | 21 => 11
  | 22 => 12
  | 23 => 13
  | _ => 0

theorem tail_floor_v27 {α : Type*} [DecidableEq α] {T : Family α} {B W : ℕ}
    (hB : T.card=B) (hB2 : 2≤B) (hW : W≤15)
    (hU : UC T) (h0 : (∅ : Finset α)∈T) (hr : ∀ A∈T,A≠∅→3≤A.card)
    (hrW : ∀ A∈T,A.card≤W) : 3*(B-1)+tailFloorV27 B≤crownRankSum T := by
  by_cases h : 14≤B ∧ B≤23
  · have hlo:=h.1; have hhi:=h.2
    interval_cases B
    · exact tail_floor_of_check_v27 tailFloor_14 hB hB2 hW hU h0 hr hrW
    · exact tail_floor_of_check_v27 tailFloor_15 hB hB2 hW hU h0 hr hrW
    · exact tail_floor_of_check_v27 tailFloor_16 hB hB2 hW hU h0 hr hrW
    · exact tail_floor_of_check_v27 tailFloor_17 hB hB2 hW hU h0 hr hrW
    · exact tail_floor_of_check_v27 tailFloor_18 hB hB2 hW hU h0 hr hrW
    · exact tail_floor_of_check_v27 tailFloor_19 hB hB2 hW hU h0 hr hrW
    · exact tail_floor_of_check_v27 tailFloor_20 hB hB2 hW hU h0 hr hrW
    · exact tail_floor_of_check_v27 tailFloor_21 hB hB2 hW hU h0 hr hrW
    · exact tail_floor_of_check_v27 tailFloor_22 hB hB2 hW hU h0 hr hrW
    · exact tail_floor_of_check_v27 tailFloor_23 hB hB2 hW hU h0 hr hrW
  · have hf : tailFloorV27 B=0 := by
      unfold tailFloorV27; split <;> omega
    obtain ⟨E,hE,_⟩ := crown_tail_linear_v22 hU h0 hr
    rw [hB] at hE
    omega

end Frankl78
