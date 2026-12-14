import GeneralInverse
import GeneralEdges
import GeneralFactor
import BinomialEnergy

noncomputable section
open Polynomial Finset
namespace Trinomial
open Cubic BinEnergy

lemma asymmetric {A B : ℤ[X]} {d e p h : ℕ} (hp : Nat.Prime p) (he : 3 ≤ e)
    (hcop : Nat.Coprime e h) (ha : A.Monic) (had : 1 ≤ A.natDegree)
    (hf : poly d e (p^h) = A*B) (hu : A.coeff 0 = 1 ∨ A.coeff 0 = -1) :
    diff A ≠ 0 := by
  intro hs
  have hsym : A.reverse = C (A.coeff 0) * A := sub_eq_zero.mp hs
  let i := Int.castRingHom ℂ
  have hi : i (A.coeff 0) ≠ 0 := by rcases hu with u|u <;> simp [u]
  have hdeg : (A.map i).degree ≠ 0 := by
    have hnd : (A.map i).natDegree ≠ 0 := by rw [ha.natDegree_map]; omega
    simpa using (degree_ne_of_natDegree_ne hnd)
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root (A.map i) hdeg
  have hzero : A.eval₂ i z = 0 := by rwa [← eval_map]
  have aux (x : ℂ) (hx : A.eval₂ i x = 0) : x * (1+x^d)^e = (p:ℂ)^h := by
    have hh : (poly d e (p^h)).eval₂ i x = 0 := by rw [hf,eval₂_mul,hx,zero_mul]
    rw [add_comm]
    simpa [poly,eval₂_sub,eval₂_mul,eval₂_add,eval₂_pow,sub_eq_zero,i] using hh
  have hroot := aux z hzero
  have hn : z ≠ 0 := by
    intro heq
    rw [heq,zero_mul] at hroot
    exact pow_ne_zero h (by exact_mod_cast hp.ne_zero : (p:ℂ) ≠ 0) hroot.symm
  let _ : Invertible z := invertibleOfNonzero hn
  have hr := (eval₂_reverse_eq_zero_iff i z A).mpr hzero
  rw [invOf_eq_inv,hsym,eval₂_mul,eval₂_C] at hr
  exact no_inverse_general he hp hcop hn hroot (aux _ ((mul_eq_zero.mp hr).resolve_left hi))

theorem asymmetric_factor {d e p h : ℕ} (hd : 0 < d) (hp : Nat.Prime p)
    (hh : 0 < h) (he : 3 ≤ e) (hcop : Nat.Coprime e h)
    (hn : ¬ Irreducible (X * (X^d+1)^e - C ((p:ℚ)^h) : ℚ[X])) :
    ∃ A B : ℤ[X], A.Monic ∧ B.Monic ∧ poly d e (p^h) = A*B ∧
      (A.coeff 0 = 1 ∨ A.coeff 0 = -1) ∧ diff A ≠ 0 := by
  obtain ⟨A,B,ha,hb,had,_,hf,hu⟩ := unit_factor_of_reducible d e p h hd hp hh hn
  have hF : poly d e (p^h) = A*B := by simpa only [poly,Nat.cast_pow] using hf
  exact ⟨A,B,ha,hb,hF,hu,asymmetric hp he hcop ha had hF hu⟩

#print axioms asymmetric_factor
end Trinomial
