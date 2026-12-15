import History
namespace LF
def stake (v : Params) (f : Mark) (p : Six) :=
  if v.c ≤ p.u then f p.h * v.x^p.a.x * v.z^p.a.z * v.t^(p.a.t+1) else 0
def takeVal (v : Params) (f : Mark) (k : Nat) (p : Six) :=
  stake v f p * flag (k+1) p.a.k
def ht (v : Params) (s : W) :=
  tally v.z (histories s) (fun f w => stake v f (record s w)) (fun w => (record s w).a.k)

theorem total_const (l : W) (f : Nat → Rat) (a : Rat) (h : ∀ i ∈ l, f i = a) :
    total l f = (l.length : Rat)*a := by
  induction l with
  | nil => simp [Rat.zero_mul]
  | cons i l ih =>
    rw [total_cons,h _ List.mem_cons_self,ih (fun _ u => h _ (List.mem_cons_of_mem _ u)),
      List.length_cons,Rat.natCast_add]; grind

theorem single_sum (i k : Nat) (f : Nat → Rat) (h : ∀ j, i ≠ j → f j=0) :
    total (List.range k) f = if i<k then f i else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ,total_app,ih,total_cons,total_nil]
    by_cases v : i=k
    · subst k; simp [Rat.zero_add,Rat.add_zero]
    · rw [h _ v]; grind

variable (v : Params) (m n : Nat) (s w : W) (f : Mark)
theorem block_sum (k : Nat) :
    total (grow (record (n::s) w).a.k w) (fun y => takeVal v f k (record (m::n::s) y)) =
    takeVal v f k (move m n (record (n::s) w) 0 0) +
    if k<(record (n::s) w).a.k then
      total (wraps w k) (fun y => takeVal v f k (record (m::n::s) y)) else 0 := by
  rw [grow,total_cons,total_flat,single_sum k]
  · rfl
  · intro j ne
    rw [← total_zero (wraps w j)]
    apply total_congr
    intro y h
    obtain ⟨i,u,_,rfl⟩ := wraps_mem.mp h
    simp [record,takeVal,move,show i≠0 by omega,flag,ne,Rat.mul_zero]

theorem leaf_weight (a : Six) (p : 0<n) (h : n≤a.u) (i : Nat) :
    takeVal v f i (move m n a 0 0) =
    gate v.c n v.t * (stake v (reset m n f) a * flag i a.a.k) := by
  simp [takeVal,stake,move,gate,reset,flag,Rat.pow_succ]
  by_cases e : a.h=n <;> simp [e] <;> grind

theorem wrap_weight (a : Six) (i j : Nat) (p : 0<j) :
    takeVal v f i (move m n a (i+1) j) =
    (if j=1 then v.x * stake v f a else stake v (reset m n f) a) *
    (if i+1<a.a.k ∨ j=i+1 then v.z else 1) := by
  simp only [takeVal,stake,move,if_neg (show j≠0 by omega),reset,flag,if_true,Rat.mul_one]
  by_cases e : j=1 <;> by_cases b : i+1<a.a.k ∨ j=i+1 <;>
    simp only [b,if_true,if_false] <;> simp only [e,if_true,if_false,Nat.add_zero,Rat.pow_succ] <;> grind

theorem wraps_total (i : Nat) :
    let a := record (n::s) w
    let P := stake v f a
    let Q := stake v (reset m n f) a
    let z := if i+2<a.a.k then v.z else 1
    total (wraps w (i+1)) (fun y => takeVal v f (i+1) (record (m::n::s) y)) =
      v.x * P * z + (Q * v.z + (i:Rat) * (Q * z)) := by
  rw [wraps,total_cons,total_cons,total_map]
  simp only [record,wrap_weight v m n f _ _ 1 (by decide),
    wrap_weight v m n f _ _ (i+2) (by omega)]
  have u (a : Six) (j : Nat) (h : j<i) :
      takeVal v f (i+1) (move m n a (i+2) (j+2)) =
        stake v (reset m n f) a * (if i+2<a.a.k then v.z else 1) := by
    rw [wrap_weight v m n f _ _ _ (by omega)]
    simp [show j≠i by omega]
  rw [total_const (List.range i) _ _ (fun j h => u _ j (List.mem_range.mp h)),List.length_range]
  simp
end LF
