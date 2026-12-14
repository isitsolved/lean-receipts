import GeneralEdges
import BinomialEnergy
import GeneralFactor

/-! The first change is constrained by a central binomial coefficient. -/
noncomputable section
open Polynomial Finset

namespace Trinomial
open Cubic BinEnergy

lemma bin_degree (d e q : ℕ) (hd : 0 < d) : (poly d e q).natDegree = d*e+1 := by
  have hm : (X^d + 1 : ℤ[X]).Monic := by
    simpa using (monic_X_pow_add_C (1:ℤ) (n:=d) hd.ne')
  have hb : (X^d+1 : ℤ[X]).natDegree = d := by
    simpa only [map_one] using (natDegree_X_pow_add_C (r := (1:ℤ)) (n:=d))
  rw [poly,natDegree_sub_C,natDegree_mul X_ne_zero (hm.pow e).ne_zero,natDegree_X,
    natDegree_pow,hb,mul_comm e d,add_comm]

lemma size_of_change {S : ℕ} {f c : ℤ} {q : ℕ} (_hf : 0 ≤ f)
    (he : (f-(q:ℤ)*c)^2 ≤ (S:ℤ)) :
    q*c.natAbs ≤ f.natAbs + Nat.sqrt S := by
  have hs : (f-(q:ℤ)*c).natAbs ≤ Nat.sqrt S := by
    rw [Nat.le_sqrt]
    have hp : ((f-(q:ℤ)*c)^2).natAbs ≤ S := by
      have := sq_nonneg (f-(q:ℤ)*c)
      omega
    simpa [pow_two, Int.natAbs_mul] using hp
  rw [← Int.natAbs_natCast q, ← Int.natAbs_mul]
  omega

theorem reduced_bound {d e q : ℕ} {A B : ℤ[X]} (hd : 0 < d)
    (ha : A.Monic) (hb : B.Monic) (hf : poly d e q = A*B)
    (hu : A.coeff 0 = 1 ∨ A.coeff 0 = -1) (hne : diff A ≠ 0) :
    ∃ j, 0 < j ∧ j ≤ d*e+1 ∧ (∀ i < j, (diff A).coeff i = 0) ∧
      (diff A).coeff j ≠ 0 ∧
      q*((diff A).coeff j).natAbs ≤ ((poly d e q).coeff j).natAbs + Nat.sqrt (Nat.choose (2*e) e) := by
  obtain ⟨j,hj,hj',hl,hn,hE⟩ := first_energy ha hb hf (bin_degree _ _ _ hd)
    (BinEnergy.coeff_zero _ _ _) hu (energy _ _ _ hd) hne
  exact ⟨j,hj,hj',hl,hn,size_of_change (bound _ _ _ _ hd hj).1 hE⟩

lemma uniform_bound {d e q : ℕ} {A B : ℤ[X]} (hd : 0 < d)
    (ha : A.Monic) (hb : B.Monic) (hf : poly d e q = A*B)
    (hu : A.coeff 0 = 1 ∨ A.coeff 0 = -1) (hne : diff A ≠ 0) :
    q ≤ Nat.choose e (e/2) + Nat.sqrt (Nat.choose (2*e) e) := by
  obtain ⟨j,hj,_,_,hn,hE⟩ := reduced_bound hd ha hb hf hu hne
  have hlow := Nat.le_mul_of_pos_right q (show 0 < ((diff A).coeff j).natAbs by omega)
  obtain ⟨h1,h2⟩ := bound d e q j hd hj
  omega

#print axioms uniform_bound
end Trinomial
