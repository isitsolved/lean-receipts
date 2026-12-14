import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

set_option linter.unusedSectionVars false
namespace Necklace
open Matrix
variable {K : Type} [Field K] {n k : ℕ} [NeZero n]

abbrev Sub (n k : ℕ) := {s : Finset (ZMod n) // s.card=k}
noncomputable def ix (s : Sub n k) : Fin k ≃ s.val :=
  (Finset.equivFinOfCardEq s.property).symm
noncomputable def atS (s : Sub n k) (i : Fin k) : ZMod n := (ix s i).val
theorem inj (s : Sub n k) : Function.Injective (atS s) :=
  fun _ _ h => (ix s).injective (Subtype.ext h)
theorem rangeS (s : Sub n k) (a : ZMod n) : a ∈ s.val ↔ ∃ i, atS s i=a := by
  constructor
  · intro h; exact ⟨(ix s).symm ⟨a,h⟩,by simp [atS]⟩
  · rintro ⟨i,rfl⟩; exact (ix s i).property
def weight (s : Sub n k) := ∑ x ∈ s.val, x
theorem sumS (s : Sub n k) : ∑ i, atS s i=weight s :=
  ((ix s).sum_comp (fun j => j.val)).trans (Finset.sum_finset_coe id s.val)

noncomputable def χ (ζ : K) (z : ZMod n) := ζ ^ z.val
theorem chi_nat {ζ : K} (h : IsPrimitiveRoot ζ n) (i : ℕ) :
    χ ζ (i : ZMod n)=ζ^i := by
  rw [χ,ZMod.val_natCast]
  conv => rhs; rw [← Nat.mod_add_div i n,pow_add,pow_mul,h.pow_eq_one,one_pow,mul_one]
theorem chi_add {ζ : K} (h : IsPrimitiveRoot ζ n) (x y : ZMod n) :
    χ ζ (x+y)=χ ζ x * χ ζ y := by
  have a := chi_nat h (x.val+y.val)
  rw [Nat.cast_add,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,pow_add] at a
  exact a
theorem chi_inj {ζ : K} (h : IsPrimitiveRoot ζ n) : Function.Injective (χ ζ : ZMod n → K) :=
  fun x y e => ZMod.val_injective n (h.pow_inj x.val_lt y.val_lt e)
theorem chi_mul {ζ : K} (h : IsPrimitiveRoot ζ n) (x y : ZMod n) :
    χ ζ (x*y)=(χ ζ x)^y.val := by
  have a := chi_nat h (x.val*y.val)
  rw [Nat.cast_mul,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,pow_mul] at a
  exact a

noncomputable def kernel (ζ : K) (x y : Fin k → ZMod n) :=
  Matrix.of (fun i j => χ ζ (x i * y j))
noncomputable def minor (ζ : K) (x y : Fin k → ZMod n) := (kernel ζ x y).det
noncomputable def base (n k : ℕ) : Fin k → ZMod n := fun i => i.val
theorem standard {ζ : K} (h : IsPrimitiveRoot ζ n) (le : k ≤ n) (x : Fin k → ZMod n)
    (hx : Function.Injective x) : minor ζ x (base n k) ≠ 0 := by
  have a : kernel ζ x (base n k) = Matrix.vandermonde (χ ζ ∘ x) := by
    ext i j
    simp [kernel,base,chi_mul h,ZMod.val_natCast,Nat.mod_eq_of_lt (lt_of_lt_of_le j.isLt le)]
  rw [minor,a]; exact Matrix.det_vandermonde_ne_zero_iff.mpr ((chi_inj h).comp hx)
end Necklace
