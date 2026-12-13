import CapSupport101
import CapRoot101

/-!
# Integer majorants of split costs, with exact occupancy-tail comparison

The input cost is in units of atoms (unnormalized).  One integer scale covers
all splits of a finite configuration; no rate of convergence is assumed.
Every list sum respects repeated entries.
-/

namespace CapRound101
open Lean.Grind CapRank101 CapBinary101 CapWide101 CapRich101 CapShift101
  CapPlaced101 CapSupport101 CapRoot101

variable {α R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

theorem exists_upper (ha : Accumulates R) (x : R) : ∃ n : Nat, x ≤ cnt R n := by
  by_cases hp : 0 < x
  · have he : 1/x*x=1 := Field.div_mul_cancel (by grind)
    have hi : 0 < 1/x := by
      apply Classical.byContradiction
      intro hh
      have := OrderedRing.mul_le_mul_of_nonneg_right (by grind : 1/x ≤ 0) (by grind : 0 ≤ x)
      grind
    obtain ⟨n,hn⟩ := ha _ hi
    rw [← mul_cnt] at hn
    have := OrderedRing.mul_le_mul_of_nonneg_right hn (by grind : 0 ≤ x)
    have he' : (1/x*cnt R n)*x=cnt R n := by
      have he'' : 1/x*cnt R n*x=(1/x*x)*cnt R n := by grind
      rw [he'',he]
      grind
    exact ⟨n,by grind⟩
  · exact ⟨0,by rw [cnt_zero]; grind⟩

theorem exists_round (ha : Accumulates R) (x : R) :
    ∃ n : Nat, x ≤ cnt R n ∧ (0 ≤ x → cnt R n ≤ x+1) := by
  obtain ⟨n,hn⟩ := exists_upper ha x
  induction n with
  | zero => exact ⟨0,hn,by rw [cnt_zero]; grind⟩
  | succ n ih =>
    by_cases h : x ≤ cnt R n
    · exact ih h
    · exact ⟨n+1,hn,by rw [cnt_succ]; grind⟩

noncomputable def up (ha : Accumulates R) (x : R) : Nat :=
  Classical.choose (exists_round ha x)

theorem up_low (ha : Accumulates R) (x : R) : x ≤ cnt R (up ha x) :=
  (Classical.choose_spec (exists_round ha x)).1

theorem up_high (ha : Accumulates R) {x : R} (h : 0 ≤ x) : cnt R (up ha x) ≤ x+1 :=
  (Classical.choose_spec (exists_round ha x)).2 h

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem mass_cnt (s : List α) (c : α → Nat) :
    mass s (fun p => cnt R (c p)) = cnt R (s.map c).sum := by
  induction s with
  | nil => rw [mass_nil,List.map_nil,List.sum_nil,cnt_zero]
  | cons p s ih => rw [mass_cons,List.map_cons,List.sum_cons,cnt_add,ih]

theorem scaled_cost (ha : Accumulates R) (s : List α) (cost : α → R)
    (hn : ∀ p ∈ s, 0 ≤ cost p) (d : Nat) :
    ∃ c : α → Nat, (∀ p, cnt R d*cost p ≤ cnt R (c p)) ∧
      cnt R (s.map c).sum ≤ cnt R d*mass s cost + cnt R s.length := by
  let c := fun p => up ha (cnt R d*cost p)
  refine ⟨c,fun p => up_low ha _,?_⟩
  have h := mass_le s (f := fun p => cnt R (c p)) (g := fun p => cnt R d*cost p + 1)
    (fun p hp => up_high ha (OrderedRing.mul_nonneg (cnt_nonneg d) (hn p hp)))
  rw [mass_cnt,mass_add,mass_mul,mass_const] at h
  grind

theorem scale_bound (ha : Accumulates R) (s : List α) (cost : α → R)
    (hn : ∀ p ∈ s, 0 ≤ cost p) (B N : Nat) (hp : 0 < N)
    (hb : mass s cost ≤ cnt R B*cnt R N*cnt R N) :
    ∃ d : Nat, 0 < d ∧ ∃ c : α → Nat, (∀ p ∈ s, cnt R d*cost p ≤ cnt R (c p)) ∧
      (s.map c).sum ≤ (B+1)*(d*(N*N)) := by
  let d := s.length+1
  obtain ⟨c,hl,hu⟩ := scaled_cost ha s cost hn d
  refine ⟨d,by unfold d; omega,c,fun p _ => hl p,?_⟩
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_left hb (cnt_nonneg d)
  have hd : s.length ≤ d*(N*N) := by
    have h₂ := Nat.mul_le_mul_left d (by have := Nat.mul_pos hp hp; omega : 1 ≤ N*N)
    unfold d at *
    omega
  have h₂ := cnt_mono (R := R) hd
  rw [cnt_mul,cnt_mul] at h₂
  apply nat_le (R := R)
  rw [cnt_mul,cnt_succ,cnt_mul,cnt_mul]
  grind

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem count162 : cnt R 162 = 162 := by
  have h₂ : cnt R 2=2 := by rw [cnt_succ,cnt_succ,cnt_zero]; grind
  have h₃ : cnt R 3=3 := by rw [cnt_succ,h₂]; grind
  have h₉ : cnt R 9=9 := by rw [show 9=3*3 by decide,cnt_mul,h₃]; grind
  rw [show 162=2*(9*9) by decide,cnt_mul,cnt_mul,h₂,h₉]
  grind

theorem round_cost (ha : Accumulates R) (s : List Tag) (cost : Tag → R)
    (hn : ∀ p ∈ s, 0 ≤ cost p) {N : Nat} (hp : 0 < N)
    (hb : mass s cost ≤ 162*cnt R N*cnt R N) :
    ∃ d : Nat, 0 < d ∧ ∃ c : Tag → Nat, (∀ p ∈ s, cnt R d*cost p ≤ cnt R (c p)) ∧
      (s.map c).sum ≤ 163*(d*(N*N)) :=
  scale_bound ha s cost hn 162 N hp (by rw [count162]; exact hb)

variable {s t : List α} {cost : α → R} {c : α → Nat} {d k : Nat}

theorem lower_sum (hc : ∀ p ∈ s, cnt R d*cost p ≤ cnt R (c p)) (ht : t ⊆ s) :
    cnt R d*mass t cost ≤ cnt R (t.map c).sum := by
  have h := mass_le t (f := fun p => cnt R d*cost p) (g := fun p => cnt R (c p))
    (fun p hp => hc p (ht hp))
  rw [mass_mul,mass_cnt] at h
  exact h

theorem tail_only (hc : ∀ p ∈ s, cnt R d*cost p ≤ cnt R (c p)) (ht : t ⊆ s)
    (H : α → Nat) (hk : ∀ p ∈ t, k ≤ H p) :
    cnt R d*mass t cost ≤
      cnt R (((t.map (fun p => (⟨H p,c p⟩ : Cell))).map (tailCost k)).sum) := by
  rw [List.map_map]
  have he : t.map (tailCost k ∘ (fun p => (⟨H p,c p⟩ : Cell)))=t.map c := by
    apply List.map_congr_left
    intro p hp
    simp [tailCost,hk p hp]
  rw [he]
  exact lower_sum hc ht

theorem filter_tail (H c : α → Nat) (t : List α) (k : Nat) :
    ((choose t (fun p => k ≤ H p)).map c).sum =
      ((t.map (fun p => (⟨H p,c p⟩ : Cell))).map (tailCost k)).sum := by
  classical
  induction t with
  | nil => simp [choose]
  | cons p t ih =>
    by_cases hh : k ≤ H p
    · have he : choose (p::t) (fun p => k ≤ H p)=p::choose t (fun p => k ≤ H p) :=
        by simp [choose,hh]
      rw [he,List.map_cons,List.sum_cons,ih,List.map_cons,List.map_cons,List.sum_cons]
      simp [tailCost,hh]
    · have he : choose (p::t) (fun p => k ≤ H p)=choose t (fun p => k ≤ H p) :=
        by simp [choose,hh]
      rw [he,ih,List.map_cons,List.map_cons,List.sum_cons]
      simp [tailCost,hh]

theorem tail (hc : ∀ p ∈ s, cnt R d*cost p ≤ cnt R (c p)) (ht : t ⊆ s)
    (H : α → Nat) (k : Nat) :
    cnt R d*mass (choose t (fun p => k ≤ H p)) cost ≤
      cnt R (((t.map (fun p => (⟨H p,c p⟩ : Cell))).map (tailCost k)).sum) := by
  rw [← filter_tail]
  exact lower_sum hc (fun _ hp => ht ((mem_choose _ _).mp hp).1)

theorem real_tail (hc : ∀ p ∈ s, cnt R d*cost p ≤ cnt R (c p)) (ht : t ⊆ s)
    (hd : 0 < d) (H : α → Nat) {k q occ : Nat}
    (hb : q * (((t.map (fun p => (⟨H p,c p⟩ : Cell))).map (tailCost k)).sum) ≤ d*occ) :
    cnt R q*mass (choose t (fun p => k ≤ H p)) cost ≤ cnt R occ := by
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_left (tail hc ht H k) (cnt_nonneg (R := R) q)
  have h₂ := cnt_mono (R := R) hb
  rw [cnt_mul,cnt_mul] at h₂
  apply le_mul_cancel (cnt_pos (R := R) hd)
  grind

end CapRound101

#print axioms CapRound101.round_cost
#print axioms CapRound101.tail_only
#print axioms CapRound101.tail
#print axioms CapRound101.real_tail

