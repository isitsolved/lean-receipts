import CubeLarge
import CubeMark
import CubeNorm
import CubeRoots

noncomputable section
open Polynomial Finset
namespace Trinomial.Cubic

set_option maxHeartbeats 1600000


namespace Data
variable {d q : ℕ} {A B : ℤ[X]} (h : Data d q A B)
include h

theorem absurd_factor (hq : q = 3 ∨ q = 5 ∨ q = 7) : False := by
  have hs : diff A = 0 := by
    rcases hq with rfl|hq'
    · by_contra hn
      obtain ⟨t,ht,htn,htm,htv,hsp⟩ := h.unique_stray hn
      exact h.norm_absurd ht htn htm htv hsp
    · exact h.large_symmetric hq'
  have hsym : A.reverse = C (A.coeff 0) * A := sub_eq_zero.mp hs
  let i := Int.castRingHom ℂ
  have hi : i (A.coeff 0) ≠ 0 := by rcases h.hu with u|u <;> simp [u]
  have hdeg : (A.map i).degree ≠ 0 := by
    have hnd : (A.map i).natDegree ≠ 0 := by rw [h.hm.natDegree_map]; exact Nat.ne_of_gt h.ha
    simpa using (degree_ne_of_natDegree_ne hnd)
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root (A.map i) hdeg
  have hzero : A.eval₂ i z = 0 := by rwa [← eval_map]
  have aux (x : ℂ) (hx : A.eval₂ i x = 0) : x * (x^d + 1)^3 = (q:ℂ) := by
    have hh : (tri d q).eval₂ i x = 0 := by rw [h.hf,eval₂_mul,hx,zero_mul]
    unfold tri at hh
    simpa [eval₂_sub,eval₂_mul,eval₂_add,eval₂_pow,sub_eq_zero,i] using hh
  have hp := aux z hzero
  have hn : z ≠ 0 := by
    intro heq
    rw [heq,zero_mul] at hp
    have : (0:ℕ) = q := by exact_mod_cast hp
    omega
  let _ : Invertible z := invertibleOfNonzero hn
  have hr := (eval₂_reverse_eq_zero_iff i z A).mpr hzero
  rw [invOf_eq_inv,hsym,eval₂_mul,eval₂_C] at hr
  exact no_cube_inverse d q (by omega) (by omega) z hn hp
    (aux _ ((mul_eq_zero.mp hr).resolve_left hi))

end Data

/-- The three small constants, with no parity or coprimality restriction on d. -/
theorem irreducible_small (d q : ℕ) (hd : 0 < d) (hq : q = 3 ∨ q = 5 ∨ q = 7) :
    Irreducible (X * (X^d + 1)^3 - C (q:ℚ) : ℚ[X]) := by
  have hp : Nat.Prime q := by rcases hq with rfl|rfl|rfl <;> decide
  obtain ⟨hm,hdeg⟩ := tri_monic (d:=d) (q:=q) (by omega)
  by_contra hn
  have hr : ¬ Irreducible ((tri d q).map (Int.castRingHom ℚ)) := by
    simpa [tri] using hn
  obtain ⟨A,B,ha,hb,hda,hdb,hf⟩ :=
    exists_monic_int_factors_of_not_irreducible hm (by omega) hr
  have hc : A.coeff 0 * B.coeff 0 = -(q:ℤ) := by
    rw [coeff_zero_eq_eval_zero,coeff_zero_eq_eval_zero,← eval_mul,← hf]
    simp [tri]
  have hc' : (A.coeff 0).natAbs * (B.coeff 0).natAbs = q := by
    simpa [Int.natAbs_mul] using congrArg Int.natAbs hc
  rcases hp.eq_one_or_self_of_dvd (A.coeff 0).natAbs
    ⟨(B.coeff 0).natAbs,hc'.symm⟩ with h1|hp'
  · exact Data.absurd_factor (d:=d) (q:=q) ⟨hd,ha,hb,hda,hdb,hf,by omega⟩ hq
  · rw [hp'] at hc'
    have hu : (B.coeff 0).natAbs = 1 := Nat.eq_of_mul_eq_mul_left hp.pos (hc'.trans (mul_one _).symm)
    exact Data.absurd_factor (d:=d) (q:=q) ⟨hd,hb,ha,hdb,hda,hf.trans (mul_comm _ _),by omega⟩ hq

#print axioms irreducible_small
end Trinomial.Cubic
