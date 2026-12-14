import Inverse
namespace CS
open Tree
-- true for descending runs, false for ascending runs.
def fits (d : Bool) (x : Nat) : Word → Bool
 | [] => true
 | y::_ => if d then decide (y<x) else decide (x<y)
def lead (d : Bool) : Word → Nat
 | [] => 0
 | x::w => (if fits d x w then lead d w else 0)+1
def rest (d : Bool) (f : Test) : Word → Nat
 | [] => 0
 | x::w => rest d f w + (if fits d x w then 0 else f (lead d w))
def runs (d : Bool) (f : Test) (w : Word) := rest d f w + f (lead d w)
def mnd := runs true half
def mna := runs false half

variable {d : Bool} (f : Test) {a b : Word}
theorem broken (ne : a ≠ []) (h : ∀ i ∈ a, fits d i b = false) :
    lead d (a++b) = lead d a ∧ rest d f (a++b) = rest d f a + runs d f b := by
  induction a with
  | nil => contradiction
  | cons i a ih =>
    cases a with
    | nil => simp [lead,rest,runs,h i List.mem_cons_self,show fits d i [] = true from rfl]
    | cons j a =>
      obtain ⟨l,r⟩ := ih (by simp) (fun u v => h u (List.mem_cons_of_mem _ v))
      rw [List.cons_append,lead.eq_2,lead.eq_2 d i (j::a),rest.eq_2,rest.eq_2 d f i (j::a),l,r]
      have eq : fits d i ((j::a)++b) = fits d i (j::a) := rfl
      rw [eq]; omega

theorem fits_shift (d : Bool) (k i : Nat) (w : Word) :
    fits d (k+i) (shift k w) = fits d i w := by
  cases w <;> simp [shift,fits]
theorem shift_runs (d : Bool) (k : Nat) (w : Word) :
    lead d (shift k w) = lead d w ∧ rest d f (shift k w) = rest d f w := by
  induction w with
  | nil => exact ⟨rfl,rfl⟩
  | cons i w ih =>
    rw [show shift k (i::w) = (k+i)::shift k w from rfl,lead.eq_2,lead.eq_2 d i w,rest.eq_2,
      rest.eq_2 d f i w,fits_shift,ih.1,ih.2]
    exact ⟨rfl,rfl⟩

theorem prepend_up {i : Nat} {w : Word} (h : higher i w) :
    lead false (i::w) = lead false w + 1 ∧ rest false f (i::w) = rest false f w := by
  have t : fits false i w = true := by
    cases w with
    | nil => rfl
    | cons j w => simp [fits,h j List.mem_cons_self]
  simp [lead,rest,t]

theorem prepend_down {i : Nat} {w : Word} (h : lower i w) :
    lead true (i::w) = lead true w + 1 ∧ rest true f (i::w) = rest true f w := by
  have t : fits true i w = true := by
    cases w with
    | nil => rfl
    | cons j w => simp [fits,h j List.mem_cons_self]
  simp [lead,rest,t]

theorem des_split {k : Nat} (z : f 0=0) (l : lower k a) (r : higher k b) :
    lead true (k::(a++b)) = lead true a + 1 ∧
    rest true f (k::(a++b)) = rest true f a + runs true f b := by
  have e : rest true f ((k::a)++b) = rest true f (k::a) + runs true f b ∧
      lead true ((k::a)++b) = lead true (k::a) := by
    cases b with
    | nil => simp [runs,rest,lead,z]
    | cons j b =>
      have t := r j List.mem_cons_self
      apply And.symm
      apply broken f (by simp)
      intro i u
      have p : i≤k := by rcases List.mem_cons.mp u with rfl|v; omega; exact Nat.le_of_lt (l i v)
      simp [fits]; omega
  rw [← List.cons_append,e.1,e.2,(prepend_down f l).1,(prepend_down f l).2]
  exact ⟨rfl,rfl⟩

theorem inv_tail (s : Nat) (a b : Tree) :
    let w := 1 :: shift (size a+1) (invFrom s (read s b))
    lead false w = lead false (invFrom s (read s b)) + 1 ∧
    rest false f w = rest false f (invFrom s (read s b)) := by
  have h : higher 1 (shift (size a+1) (invFrom s (read s b))) := by
    intro i u; have := shift_pos (size a+1) s (read s b) i u; omega
  obtain ⟨x,y⟩ := prepend_up f h
  obtain ⟨u,v⟩ := shift_runs f false (size a+1) (invFrom s (read s b))
  exact ⟨x.trans (congrArg Nat.succ u),y.trans v⟩

theorem inv_long (s : Nat) (a b : Tree) (h : size a > 0) :
    let i := invFrom s (read s a)
    let j := invFrom (s+size a+1) (read (s+size a+1) b)
    let w := invFrom s (read s (N a b))
    lead false w = lead false i ∧
    rest false f w = rest false f i + (rest false f j + f (lead false j + 1)) := by
  let i := invFrom s (read s a)
  let j := invFrom (s+size a+1) (read (s+size a+1) b)
  have ne : shift 1 i ≠ [] := by
    intro u; have t := congrArg List.length u; simp [i] at t; omega
  have t : ∀ x ∈ shift 1 i, fits false x (1::shift (size a+1) j) = false := by
    intro x u
    have := shift_pos 1 s (read s a) x u
    simp [fits]; omega
  obtain ⟨x,y⟩ := broken f ne t
  obtain ⟨u,v⟩ := shift_runs f false 1 i
  obtain ⟨p,q⟩ := inv_tail f (s+size a+1) a b
  rw [inv_split]
  exact ⟨x.trans u,by rw [y,v,runs]; unfold j; rw [p,q]⟩
end CS
