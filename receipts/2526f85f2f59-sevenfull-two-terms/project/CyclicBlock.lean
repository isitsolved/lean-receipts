import EncodeGraph

/-!
Circulant blocks on 2p vertices. Take h nearest neighbors in
each direction and all opposite pairs except (0,p). Thus exactly
0 and p are deficient by one.
-/
namespace Prizmic.Construct

theorem row_congr {n : ℕ} {f g : ℕ → ℕ} (h : ∀ i < n, f i = g i) :
    rowSum n f = rowSum n g := by
  unfold rowSum
  rw [List.map_congr_left (fun i hi => h i (List.mem_range.mp hi))]

theorem row_plus (n : ℕ) (f g : ℕ → ℕ) :
    rowSum n (fun i => f i+g i) = rowSum n f + rowSum n g := by
  unfold rowSum
  induction List.range n with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    omega

theorem row_split (m n : ℕ) (f : ℕ → ℕ) :
    rowSum (m+n) f = rowSum m f + rowSum n (fun i => f (m+i)) := by
  unfold rowSum
  rw [List.range_add,List.map_append,List.sum_append,List.map_map]
  rfl

theorem row_succ (n : ℕ) (f : ℕ → ℕ) : rowSum (n+1) f = rowSum n f + f n := by
  simp [rowSum,List.range_succ]

theorem row_zero (n : ℕ) : rowSum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [row_succ,ih]

theorem row_single (n x : ℕ) :
    rowSum n (fun y => if y=x then 1 else 0) = if x<n then 1 else 0 := by
  induction n with
  | zero => simp [rowSum]
  | succ n ih => rw [row_succ,ih]; split_ifs <;> omega

theorem row_interval (n a b : ℕ) :
    rowSum n (fun y => if a ≤ y ∧ y < b then 1 else 0) = min n b - a := by
  induction n with
  | zero => simp [rowSum]
  | succ n ih => rw [row_succ,ih]; split_ifs <;> omega

def forward (p h x y : ℕ) : ℕ :=
  if (x < y ∧ y ≤ x+h) ∨ y+2*p ≤ x+h then 1 else 0

def opposite (p x y : ℕ) : ℕ :=
  if (x+p=y ∧ x ≠ 0) ∨ (y+p=x ∧ y ≠ 0) then 1 else 0

def cyclic (p h x y : ℕ) := forward p h x y + forward p h y x + opposite p x y

def deficient (p x : ℕ) := if x=0 ∨ x=p then 1 else 0

theorem forward_sum {p h x : ℕ} (hh : h < p) (hx : x < 2*p) :
    rowSum (2*p) (forward p h x) = h := by
  rw [row_congr (g:=fun y => (if x+1 ≤ y ∧ y < x+h+1 then 1 else 0) +
    (if 0 ≤ y ∧ y < x+h+1-2*p then 1 else 0)) (by
      intro y hy; dsimp only; unfold forward; split_ifs <;> omega)]
  rw [row_plus,row_interval,row_interval]
  omega

theorem backward_sum {p h x : ℕ} (hh : h < p) (hx : x < 2*p) :
    rowSum (2*p) (fun y => forward p h y x) = h := by
  rw [row_congr (g:=fun y => (if x-h ≤ y ∧ y < x then 1 else 0) +
    (if x+2*p-h ≤ y ∧ y < 2*p then 1 else 0)) (by
      intro y hy; dsimp only; unfold forward; split_ifs <;> omega)]
  rw [row_plus,row_interval,row_interval]
  omega

theorem opposite_sum {p x : ℕ} (hx : x < 2*p) :
    rowSum (2*p) (opposite p x) + deficient p x = 1 := by
  unfold deficient
  split
  · next h =>
    rw [row_congr (g:=fun _ => 0) (by intro y hy; dsimp only; unfold opposite; split <;> omega),
      row_zero]
  · next h =>
    by_cases h' : x < p
    · rw [row_congr (g:=fun y => if y=x+p then 1 else 0)
        (by intro y hy; dsimp only; unfold opposite; split_ifs <;> omega),row_single]
      split <;> omega
    · rw [row_congr (g:=fun y => if y=x-p then 1 else 0)
        (by intro y hy; dsimp only; unfold opposite; split_ifs <;> omega),row_single]
      split <;> omega

theorem cyclic_sum {p h x : ℕ} (hh : h < p) (hx : x < 2*p) :
    rowSum (2*p) (cyclic p h x) + deficient p x = 2*h+1 := by
  unfold cyclic
  rw [row_plus,row_plus,forward_sum hh hx,backward_sum hh hx]
  have := opposite_sum hx
  omega

theorem cyclic_symm (p h x y : ℕ) : cyclic p h x y = cyclic p h y x := by
  unfold cyclic opposite
  split_ifs <;> omega

theorem cyclic_diag {p h : ℕ} (hh : h < p) (x : ℕ) : cyclic p h x x = 0 := by
  unfold cyclic forward opposite
  split_ifs <;> omega

theorem cyclic_bit {p h x y : ℕ} (hh : h < p) (hx : x < 2*p) (hy : y < 2*p) :
    cyclic p h x y ≤ 1 := by
  unfold cyclic forward opposite
  split_ifs <;> omega

theorem cyclic_next {p h x : ℕ} (hh : h < p) (hpos : 0 < h) (hx : x+1 < 2*p) :
    cyclic p h x (x+1) = 1 := by
  have h₁ := cyclic_bit hh (show x < 2*p by omega) hx
  have h₂ : forward p h x (x+1) = 1 := by unfold forward; split <;> omega
  unfold cyclic at h₁ ⊢
  omega

end Prizmic.Construct
#print axioms Prizmic.Construct.cyclic_sum

