import Mathlib.RingTheory.Polynomial.Wronskian
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic

namespace SquarePencil
open Polynomial

theorem common {A B D : ℚ[X]} {x y : ℚ} (hne : y ≠ x)
    (hx : D ∣ A+C x*B) (hy : D ∣ A+C y*B) : D ∣ A ∧ D ∣ B := by
  have h := dvd_sub hy hx
  have hf : (A+C y*B)-(A+C x*B) = C (y-x)*B := by rw [map_sub]; ring
  rw [hf] at h
  have hu : IsUnit (C (y-x) : ℚ[X]) := isUnit_C.mpr (sub_ne_zero.mpr hne).isUnit
  have hB := hu.dvd_mul_left.mp h
  refine ⟨?_,hB⟩
  simpa using dvd_sub hx (dvd_mul_of_dvd_right hB (C x))

theorem four_constant {A B : ℚ[X]} (hAB : IsCoprime A B)
    (c : Fin 4 → ℚ) (hc : Function.Injective c) (y : Fin 4 → ℚ[X])
    (hy : ∀ i, y i^2=A+C (c i)*B) : A.derivative=0 ∧ B.derivative=0 := by
  apply hAB.wronskian_eq_zero_iff.mp
  by_contra hw
  let W := wronskian A B
  have we (i j : Fin 4) : wronskian (y i^2) (y j^2) = C (c j-c i)*W := by
    rw [hy,hy]
    simp [W,wronskian,derivative_add,derivative_mul] <;> ring
  have nz (i : Fin 4) : y i ≠ 0 := by
    intro h
    have he := congrArg (fun q : ℚ[X] => wronskian q B) (hy i)
    simp [h,wronskian,derivative_mul] at he
    apply hw; unfold wronskian
    linear_combination -he
  have co : Pairwise (fun i j => IsCoprime (y i) (y j)) := by
    intro i j hij
    apply isCoprime_of_dvd _ _ (fun h => nz i h.1)
    intro d hd _ hi hj
    have hi' := dvd_pow hi (by decide : 2 ≠ 0)
    have hj' := dvd_pow hj (by decide : 2 ≠ 0)
    rw [hy] at hi' hj'
    obtain ⟨hda,hdb⟩ := common (hc.ne hij.symm) hi' hj'
    exact hd (hAB.isUnit_of_dvd' hda hdb)
  have hd (i : Fin 4) : y i ∣ W := by
    have h : W = wronskian (y i^2) B := by
      rw [hy]; simp [W,wronskian,derivative_mul]; ring
    rw [h,wronskian,derivative_pow]
    use y i*derivative B-C 2*(y i).derivative*B
    simp; ring
  have hp := natDegree_le_of_dvd (Fintype.prod_dvd_of_coprime co hd) hw
  rw [Polynomial.natDegree_prod _ _ (fun i _ => nz i)] at hp
  simp only [Fin.sum_univ_four] at hp
  have upper (i j : Fin 4) (hij : i ≠ j) :
      W.natDegree < 2*(y i).natDegree+2*(y j).natDegree := by
    have hne : c j-c i ≠ 0 := sub_ne_zero.mpr (hc.ne hij.symm)
    have h : wronskian (y i^2) (y j^2) ≠ 0 := by
      rw [we]; exact mul_ne_zero (C_ne_zero.mpr hne) hw
    have hh := natDegree_wronskian_lt_add h
    rw [we,natDegree_C_mul hne,natDegree_pow,natDegree_pow] at hh
    simpa [Nat.mul_comm] using hh
  have he := upper 0 1 (by decide)
  have hf := upper 2 3 (by decide)
  change _ ≤ W.natDegree at hp
  omega
end SquarePencil
