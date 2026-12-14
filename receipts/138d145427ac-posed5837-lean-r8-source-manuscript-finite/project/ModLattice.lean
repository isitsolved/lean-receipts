import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

noncomputable section
open Module

namespace Trinomial.ModLattice
variable {L : Type*} [CommRing L] [Module.Finite ℤ L] [Module.Free ℤ L]
variable {p e : ℕ}

abbrev Carrier (p : ℕ) (L : Type*) [CommRing L] := Fin (finrank ℤ L) → ZMod p

/-- Coordinate reduction for the chosen integral basis. -/
def red (p : ℕ) (x : L) : Carrier p L :=
  (Int.castRingHom (ZMod p)) ∘ (Module.finBasis ℤ L).equivFun x

lemma red_surjective (p : ℕ) : Function.Surjective (red (L:=L) p) := by
  intro z
  choose a ha using fun i => ZMod.intCast_surjective (z i)
  refine ⟨(Module.finBasis ℤ L).equivFun.symm a, ?_⟩
  unfold red
  rw [LinearEquiv.apply_symm_apply]
  exact funext ha

lemma red_zero_iff (x : L) : red p x = 0 ↔ ∃ w : L, x = (p:L) * w := by
  let b := Module.finBasis ℤ L
  have hmul (w : L) (i : Fin (finrank ℤ L)) :
      b.equivFun ((p:L)*w) i = (p:ℤ) * b.equivFun w i := by
    rw [← nsmul_eq_mul, map_nsmul, Pi.smul_apply, nsmul_eq_mul]
  constructor
  · intro hz
    have h (i : Fin (finrank ℤ L)) : (p:ℤ) ∣ b.equivFun x i := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
      exact congrFun hz i
    choose a ha using h
    refine ⟨b.equivFun.symm a,b.equivFun.injective ?_⟩
    funext i
    rw [hmul, LinearEquiv.apply_symm_apply, ha]
  · rintro ⟨w,rfl⟩
    funext i
    change ((b.equivFun ((p:L)*w) i : ℤ) : ZMod p) = 0
    rw [hmul,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,zero_mul]

/-- Multiplication by an element of the lattice, reduced modulo p. -/
def op (p : ℕ) (x : L) : Module.End (ZMod p) (Carrier p L) :=
  let b := Module.finBasis ℤ L
  ((LinearMap.toMatrix b b (Algebra.lmul ℤ L x)).map (Int.castRingHom (ZMod p))).toLin'

lemma op_red (p : ℕ) (x y : L) : op p x (red p y) = red p (x*y) := by
  let b := Module.finBasis ℤ L
  let f := Int.castRingHom (ZMod p)
  let a := Algebra.lmul ℤ L x
  funext i
  change (((LinearMap.toMatrix b b a).map f).toLin' (f ∘ b.equivFun y)) i = f (b.equivFun (a y) i)
  rw [Matrix.toLin'_apply,← RingHom.map_mulVec,Basis.equivFun_apply,LinearMap.toMatrix_mulVec_repr,
    Basis.equivFun_apply]

lemma op_pow_red (p : ℕ) (x y : L) (m : ℕ) :
    (op p x ^ m) (red p y) = red p (x^m * y) := by
  induction m with
  | zero => rw [pow_zero,Module.End.one_apply,pow_zero,one_mul]
  | succ m ih =>
    rw [pow_succ',Module.End.mul_apply,ih,op_red,pow_succ',mul_assoc]

lemma op_charpoly (p : ℕ) (x : L) :
    (op p x).charpoly = (Algebra.lmul ℤ L x).charpoly.map (Int.castRingHom (ZMod p)) := by
  unfold op
  dsimp only
  rw [Matrix.charpoly_toLin',Matrix.charpoly_map,LinearMap.charpoly_toMatrix]

lemma ker_lift [Fact (Nat.Prime p)] (he : 0 < e) (T U W : L)
    (hT : T^e = (p:L)*U) (hW : U*W = 1) :
    LinearMap.ker (op p T) ≤ LinearMap.range (op p T ^ (e-1)) := by
  intro v hv
  obtain ⟨y,rfl⟩ := red_surjective p v
  rw [LinearMap.mem_ker,op_red,red_zero_iff] at hv
  obtain ⟨w,hw⟩ := hv
  have hp : (p:ℤ) ≠ 0 := by exact_mod_cast (Fact.out : Nat.Prime p).ne_zero
  have hy : U*y = T^(e-1)*w := by
    apply smul_right_injective L hp
    simp only [zsmul_eq_mul, Int.cast_natCast]
    calc (p:L)*(U*y) = T^(e-1)*(T*y) := by
            rw [← mul_assoc, ← hT, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel he]
         _ = (p:L)*(T^(e-1)*w) := by
            rw [hw,mul_left_comm]
  refine LinearMap.mem_range.mpr ⟨red p (w*W), ?_⟩
  rw [op_pow_red, ← mul_assoc, ← hy, mul_right_comm U y W, hW, one_mul]

/-- A free finite integral ring with T^e equal to p times a unit reduces to a
finite field module on which every Jordan block of multiplication by T has
length e. All multiplication operators commute, with the expected reduction
of the characteristic polynomial. -/
theorem exists_reduction [Fact (Nat.Prime p)] (he : 0 < e) (x T U W : L)
    (hT : T^e = (p:L)*U) (hW : U*W=1) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module (ZMod p) V)
      (_ : Module.Finite (ZMod p) V) (X S : Module.End (ZMod p) V),
      Commute X S ∧ S^e=0 ∧ LinearMap.ker S ≤ LinearMap.range (S^(e-1)) ∧
      X.charpoly=(Algebra.lmul ℤ L x).charpoly.map (Int.castRingHom (ZMod p)) := by
  refine ⟨Carrier p L, inferInstance, inferInstance, inferInstance, op p x, op p T,
    ?_, ?_, ker_lift he T U W hT hW, op_charpoly p x⟩
  · change op p x * op p T = op p T * op p x
    apply LinearMap.ext
    intro v
    obtain ⟨y,rfl⟩ := red_surjective p v
    rw [Module.End.mul_apply,Module.End.mul_apply,op_red,op_red,op_red,op_red,
      mul_left_comm]
  · apply LinearMap.ext
    intro v
    obtain ⟨y,rfl⟩ := red_surjective p v
    rw [op_pow_red,LinearMap.zero_apply,hT,red_zero_iff]
    exact ⟨U*y,mul_assoc _ _ _⟩

#print axioms exists_reduction

end Trinomial.ModLattice
