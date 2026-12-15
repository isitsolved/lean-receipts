import InvPool
namespace LF
open Classical
noncomputable section
def bz (m n : Nat) (z : Rat) (i : Nat) (w : W) :=
  z ^ bonus n w * flag i (w.count m)
def bz0 (m n : Nat) (z b : Rat) (i : Nat) (w : W) :=
  (if n ∈ w then 1 else b) * bz m n z i w
def oneVal (z : Rat) (i k : Nat) : Rat := if i<k then z else flag i k
def zeroVal (z b : Rat) (i k : Nat) : Rat :=
  if i<k then z + (i:Rat) * oneVal z (i+1) k else b * flag i k

variable {m n a b : Nat} {e : W} (z d : Rat)
theorem fork_full (ge : ∀ i ∈ e, n ≤ i) (h : 2 ≤ b) :
    fork m n b e = [e] := by
  induction e generalizing b with
  | nil => rfl
  | cons a e ih =>
    have u := fun i w => ge i (List.mem_cons_of_mem _ w)
    simp only [fork,if_neg (Nat.not_lt.mpr h),ih u h,ih u (show 2≤b+1 by omega)]
    split <;> simp_all
theorem fork_none (h : small n e) : fork m n b e = [e] := by
  induction e with
  | nil => rfl
  | cons a e ih =>
    have := h a List.mem_cons_self
    simp [fork,show a≠n by omega,ih (fun i w => h _ (List.mem_cons_of_mem _ w))]
theorem bz_skip (i : Nat) (w : W) (an : a ≠ n) (am : a ≠ m) :
    bz m n z i (a::w) = bz m n z i w := by
  simp [bz,bonus,an,List.count_cons_of_ne am]
theorem bz_down (i : Nat) (w : W) (mn : m<n) :
    bz m n z (i+1) (m::w) = bz m n z i w := by
  simp [bz,bonus,Nat.ne_of_lt mn,flag]
theorem bz_first (i : Nat) (mn : m<n) (ge : ∀ j ∈ e, n ≤ j) :
    bz m n z i (n::e) = z * flag i 0 := by
  have a : ∀ j ∈ n::e, n ≤ j := by simp; exact ge
  have b : m ∉ n::e := fun h => Nat.not_lt.mpr (a _ h) mn
  rw [bz,bonus_eq a,if_pos List.mem_cons_self,List.count_eq_zero.mpr b,Rat.pow_succ,
    Rat.pow_zero,Rat.one_mul]

theorem one_sum (mn : m<n) (ge : ∀ j ∈ e, n ≤ j) (i : Nat) :
    total (fork m n 1 e) (bz m n z i) = oneVal z i (e.count n) := by
  induction e generalizing i with
  | nil => simp [fork,bz,bonus,oneVal,flag,Rat.one_mul,Rat.add_zero]; grind
  | cons a e ih =>
    have g := fun j u => ge j (List.mem_cons_of_mem _ u)
    have h := ge a List.mem_cons_self
    by_cases an : a=n
    · subst a
      rw [fork,if_pos rfl,if_pos (by decide),fork_full (b:=2) g (by decide),total_app,total_map,
        List.map_singleton,total_cons,total_nil,Rat.add_zero,bz_first z i mn g,List.count_cons_self]
      cases i with
      | zero => simp [bz,flag,oneVal,Rat.mul_zero,Rat.mul_one,Rat.zero_add]
      | succ i =>
        simp only [bz_down z i _ mn,ih g,oneVal,flag,Nat.succ_lt_succ_iff,Nat.succ.injEq,
          Nat.succ_ne_zero,if_false,Rat.mul_zero,Rat.add_zero]
    · rw [fork,if_neg an,total_map,List.count_cons_of_ne an]
      simp only [bz_skip z _ _ an (show a≠m by omega),ih g]

theorem one_head (mn : m<n) (ge : ∀ j ∈ e, n ≤ j) (i : Nat) :
    total (fork m n 1 e) (fun w => bz m n z i (n::w)) =
    if i=0 then z else oneVal z i (e.count n) := by
  by_cases h : n ∈ e
  · have eq : total (fork m n 1 e) (fun w => bz m n z i (n::w)) =
        total (fork m n 1 e) (bz m n z i) := by
      apply total_congr
      intro w hw
      have u := ((fork_mem mn ge).mp hw).2.1
      have p : ¬small n w := by
        rw [← u] at h
        obtain ⟨j,hj,t⟩ := List.mem_map.mp h
        intro q; have := q j hj; omega
      simp [bz,bonus,p,List.count_cons_of_ne (Nat.ne_of_gt mn)]
    rw [eq,one_sum z mn ge]
    split
    · subst i; simp [oneVal,List.count_pos_iff.mpr h]
    · rfl
  · have q : small n e := by
      intro j hj; have := ge j hj; have : n ≠ j := by grind
      omega
    rw [fork_none q,total_cons,total_nil,Rat.add_zero,bz_first z i mn ge,List.count_eq_zero.mpr h]
    simp [oneVal,flag]; split <;> grind
theorem zero_sum (mn : m<n) (ge : ∀ j ∈ e, n ≤ j) (i : Nat) :
    total (fork m n 0 e) (bz0 m n z d i) = zeroVal z d i (e.count n) := by
  induction e generalizing i with
  | nil => simp [fork,bz0,bz,bonus,zeroVal,Rat.one_mul,Rat.add_zero]
  | cons a e ih =>
    have g := fun j u => ge j (List.mem_cons_of_mem _ u)
    have h := ge a List.mem_cons_self
    by_cases an : a=n
    · subst a
      rw [fork,if_pos rfl,if_pos (by decide),total_app,total_map,total_map,List.count_cons_self]
      have r (w : W) : bz0 m n z d i (n::w) = bz m n z i (n::w) := by
        simp [bz0,Rat.one_mul]
      simp only [r,one_head z mn g]
      cases i with
      | zero => simp [bz0,bz,flag,zeroVal,Rat.mul_zero,Rat.zero_mul,Rat.zero_add,Rat.add_zero]
      | succ i =>
        have u (w : W) : bz0 m n z d (i+1) (m::w) = bz0 m n z d i w := by
          simp [bz0,bz_down z i w mn,Nat.ne_of_gt mn]
        simp only [u,ih g,zeroVal,Nat.succ_lt_succ_iff,Nat.succ_ne_zero,if_false]
        by_cases k : i < e.count n
        · rw [if_pos k,if_pos k]
          simp [oneVal,flag]; grind
        · simp [oneVal,flag,k]; grind
    · rw [fork,if_neg an,total_map,List.count_cons_of_ne an]
      have u (w : W) : bz0 m n z d i (a::w) = bz0 m n z d i w := by
        simp [bz0,bz_skip z _ _ an (show a≠m by omega),Ne.symm an]
      simp only [u,ih g]
end
end LF
