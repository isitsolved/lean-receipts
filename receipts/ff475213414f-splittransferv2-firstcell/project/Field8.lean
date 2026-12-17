import Std
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Fano8

structure F where
  code : Fin 8
deriving DecidableEq, Repr

namespace F

instance (P : F → Prop) [DecidablePred P] : Decidable (∀ a, P a) :=
  decidable_of_iff (∀ a : Fin 8, P ⟨a⟩) ⟨fun h a => h a.code, fun h a => h ⟨a⟩⟩

def elt (n : Nat) : F := ⟨⟨n % 8, by omega⟩⟩
def nat (n : Nat) : F := ⟨⟨n%2, by omega⟩⟩
def dbl (x : Nat) := if 2*x < 8 then 2*x else (2*x) ^^^ 11
def mul (a b : F) : F :=
  let x := a.code.val
  let y := b.code.val
  elt ((x*(y%2)) ^^^ (dbl x * (y/2%2)) ^^^ (dbl (dbl x) * (y/4%2)))

instance : Add F := ⟨fun x y => elt (x.code.val ^^^ y.code.val)⟩
instance : Mul F := ⟨mul⟩
instance : Neg F := ⟨id⟩
instance : Sub F := ⟨fun x y => x+y⟩
instance : NatCast F := ⟨nat⟩
instance (n : Nat) : OfNat F n := ⟨nat n⟩
instance : IntCast F := ⟨fun i => nat i.natAbs⟩
instance : SMul Nat F := ⟨fun n a => nat n * a⟩
instance : SMul Int F := ⟨fun n a => nat n.natAbs * a⟩
def power (x : F) : Nat → F
  | 0 => 1
  | n+1 => power x n * x
instance : HPow F Nat F := ⟨power⟩

theorem nat_succ (n : Nat) : nat (n+1) = nat n + 1 := by
  have cmp (i j : Nat) (e : i%2 = j%2) : nat i = nat j := by
    unfold nat; congr 2
  have h : n%2=0 ∨ n%2=1 := by omega
  rcases h with t|t
  · rw [cmp (n+1) 1 (by omega), cmp n 0 (by omega)]
    rfl
  · rw [cmp (n+1) 0 (by omega), cmp n 1 (by omega)]
    rfl

instance : Lean.Grind.CommRing F where
  add_zero := by decide +kernel
  add_comm := by decide +kernel
  add_assoc := by decide +kernel
  mul_assoc := by decide +kernel
  mul_comm := by decide +kernel
  mul_one := by decide +kernel
  one_mul := by decide +kernel
  left_distrib := by decide +kernel
  right_distrib := by decide +kernel
  zero_mul := by decide +kernel
  mul_zero := by decide +kernel
  pow_zero := by intro; rfl
  pow_succ := by intros; rfl
  ofNat_succ := nat_succ
  neg_add_cancel := by decide +kernel
  sub_eq_add_neg := by intros; rfl
  neg_zsmul := by
    intro i a
    change nat (-i).natAbs * a = nat i.natAbs * a
    rw [Int.natAbs_neg]
  intCast_neg := by
    intro i
    change nat (-i).natAbs = nat i.natAbs
    rw [Int.natAbs_neg]

instance : Lean.Grind.IsCharP F 2 where
  ofNat_ext_iff := by
    intro x y
    change nat x = nat y ↔ x%2 = y%2
    exact ⟨fun e => congrArg (fun t => t.code.val) e,
      fun e => by unfold nat; congr 2⟩

def inv (x : F) := power x 6

theorem nz : ∀ a : F, a ≠ 0 → inv a * a = 1 := by decide +kernel
theorem nozero : ∀ a b : F, a*b = 0 ↔ a=0 ∨ b=0 := by decide +kernel
theorem cube : ∀ a : F, a*a*a=1 → a=1 := by decide +kernel

example (a b c : F) : (a+b)*c + (a*c + b*c) = 0 := by grind
end F

end Fano8

