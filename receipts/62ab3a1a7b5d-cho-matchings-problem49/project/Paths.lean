import Rails
namespace Cho
def bit (b : Bool) : Nat := if b then 1 else 0
@[simp] theorem bt : bit true=1 := rfl
@[simp] theorem bf : bit false=0 := rfl
theorem bn (b : Bool) : bit (!b) + bit b = 1 := by cases b <;> rfl
structure Tile (k : Nat) where
  a : Bool
  i : Nat
  bd : i ≤ k
  deriving Repr
variable {n k h : Nat}
-- Reverse the rank coordinate for a decorated left endpoint.
def Tile.rank (u : Tile k) := if u.a then k-u.i else u.i
def Tile.cost (u : Tile k) := u.rank + if u.a then k else 0
def Tile.rev (u : Tile k) : Tile k := ⟨!u.a,u.i,u.bd⟩
@[simp] theorem Tile.rr (u : Tile k) : u.rev.rev=u := by simp [rev]
theorem Tile.total (u : Tile k) : u.cost + u.rev.cost=2*k := by
  rcases u with ⟨_|_,i,bd⟩ <;> simp [cost,rank,rev] <;> omega
def tiles (k : Nat) : Pool (Tile k) :=
  (bits.prod (small (k+1))).via (fun (b,i) => ⟨b,i.val,Nat.le_of_lt_succ i.isLt⟩)
    (fun ⟨b,i,bd⟩ => ⟨(b,⟨i,Nat.lt_succ_of_le bd⟩),rfl⟩)

inductive H : Nat → Nat → Type where
 | nil : H 0 0
 | up {n k : Nat} : H n k → H (n+1) (k+1)
 | dn {n k : Nat} : H n (k+1) → Tile k → Bool → H (n+1) k
  deriving Repr
open H
def val {n k : Nat} : H n k → W
 | nil => ⟨0,0,0⟩
 | up p => (val p).raise (2*(val p).c)
 | dn p t b => ⟨(val p).a+bit t.a,(val p).c+bit b,(val p).w+t.cost⟩
def downs {n k : Nat} : H n k → Nat
 | nil => 0
 | up p => downs p
 | dn p _ _ => downs p+1
theorem lengthH (x : H n k) : n=k+2*downs x := by
  induction x <;> simp only [downs] <;> omega
theorem dc (x : H n k) : (val x).c ≤ downs x := by
  induction x with
  | nil => exact Nat.le_refl 0
  | up p ih => exact ih
  | dn p t b ih => cases b <;> simp [val,downs] <;> omega
def pool : (n k : Nat) → Pool (H n k)
 | 0,0 => ⟨[nil],by intro x; cases x; simp⟩
 | 0,_+1 => ⟨[],by intro x; cases x⟩
 | n+1,0 => ((pool n 1).prod ((tiles 0).prod bits)).via
    (fun (p,t,b) => dn p t b) (by intro x; cases x; exact ⟨(_,_,_),rfl⟩)
 | n+1,k+1 => ((pool n k).sum ((pool n (k+2)).prod ((tiles (k+1)).prod bits))).via
    (Sum.elim up (fun (p,t,b) => dn p t b)) (by
      intro x; cases x
      · exact ⟨.inl _,rfl⟩
      · exact ⟨.inr (_,_,_),rfl⟩)
def dual {n k : Nat} : H n k → H n k
 | nil => nil
 | up p => up (dual p)
 | dn p t b => dn (dual p) t.rev (!b)
def path {n k : Nat} : H n k → List Bool
 | nil => []
 | up p => true :: path p
 | dn p _ _ => false :: path p
@[simp] theorem dual_dual (p : H n k) : dual (dual p)=p := by
  induction p <;> simp [dual, *]
theorem dual_path (p : H n k) : path (dual p)=path p := by
  induction p <;> simp [dual,path, *]
def deg (k m : Nat) := m*(2*k+m-1)
theorem reciprocity (p : H n k) :
    (val p).a + (val (dual p)).a = downs p ∧
    (val p).c + (val (dual p)).c = downs p ∧
    (val p).w + (val (dual p)).w = deg k (downs p) := by
  induction p with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | @up n k p ih =>
    have e : deg (k+1) (downs p) = deg k (downs p)+2*downs p := by
      cases h : downs p with
      | zero => simp [deg]
      | succ m =>
        unfold deg
        rw [show 2*(k+1)+(m+1)-1=2*k+(m+1)-1+2 by omega,Nat.mul_add]
        omega
    simp only [dual,val,W.raise,downs]; omega
  | @dn n k p t b ih =>
    have e : deg k (downs p+1) = deg (k+1) (downs p)+2*k := by
      unfold deg
      rw [show 2*(k+1)+downs p-1=2*k+(downs p+1)-1+1 by omega,Nat.mul_add,Nat.add_mul]
      omega
    have := t.total
    have := bn b
    have := bn t.a
    simp only [dual,val,downs,Tile.rev] at *; omega
end Cho
