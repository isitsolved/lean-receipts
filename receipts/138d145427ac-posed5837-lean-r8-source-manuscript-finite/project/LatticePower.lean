import IntegralCompanion
import LatticeSpan
import LatticeCharpoly
import FilterCharpoly
import ModLattice
import PowerFirst
import BinomialBound

/-!
# A lattice proof of full multiplicity after reduction

The characteristic polynomial of the root on the integral lattice is the
chosen factor. Multiplication by T gives e identical layers modulo p.
There is no squarefreeness assumption on X^d+1 and no restriction on h
other than positivity and coprimality with e.
-/

noncomputable section
open Polynomial
namespace Trinomial
open Cubic BinEnergy

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

theorem lattice_power {d e p h : ℕ} [Fact p.Prime] (he : 3 ≤ e)
    (hh : 0 < h) (hc : Nat.Coprime e h)
    (A : ℤ[X]) (ha : A.Monic) (hu : A.coeff 0 = 1 ∨ A.coeff 0 = -1)
    (hdv : A ∣ X * (X^d+1)^e - C ((p:ℤ)^h)) :
    ∃ R : (ZMod p)[X], R.Monic ∧ A.map (Lifting.red p) = R^e := by
  obtain ⟨T,U,W,hx,ht,hu',hw,hT,hW⟩ :=
    integral_companion d e p h Fact.out he hh hc A ha hu hdv
  obtain ⟨L,hfin,hfree,hspan,x,t,u,w,hxr,htr,hwr⟩ :=
    integral_lattice (ha.map (Int.castRingHom ℚ)) T U W hx ht hu' hw hT hW
  have hl := lattice_root_charpoly A ha L hspan x hxr
  obtain ⟨V,hV,hM,hF,X',S,hcm,hn,hk,hX⟩ :=
    ModLattice.exists_reduction (p:=p) (e:=e) (by omega) x t u w htr hwr
  obtain ⟨R,hr,heq⟩ := Filtration.charpoly_pow X' S (e:=e) (by omega) hcm hn hk
  refine ⟨R,hr,?_⟩
  have hm := congrArg (Polynomial.map (Lifting.red p)) hl.symm
  exact hm.trans (hX.symm.trans heq)

theorem lattice_window {d e p h : ℕ} [Fact p.Prime] (hd : 0 < d) (he : 3 ≤ e)
    (hh : 0 < h) (hc : Nat.Coprime e h) (hpe : ¬p ∣ e)
    {A B : ℤ[X]} (ha : A.Monic) (hf : poly d e (p^h) = A*B)
    (hu : A.coeff 0 = 1 ∨ A.coeff 0 = -1)
    (hn : ∃ j, ¬(p:ℤ) ∣ (diff A).coeff j) :
    ∃ i ≤ d, ¬(p:ℤ) ∣ (diff A).coeff i := by
  have hdv : A ∣ X * (X^d+1)^e - C ((p:ℤ)^h) := by
    exact ⟨B,by simpa only [poly,Nat.cast_pow] using hf⟩
  obtain ⟨R,hr,hR⟩ := lattice_power he hh hc A ha hu hdv
  have hN : A.natDegree = e*R.natDegree := by
    rw [← ha.natDegree_map (Lifting.red p),hR,natDegree_pow]
  have hle : A.natDegree ≤ d*e+1 := by
    have h0 : poly d e (p^h) ≠ 0 := by
      intro hz
      have := bin_degree d e (p^h) hd
      rw [hz,natDegree_zero] at this
      omega
    rw [← bin_degree d e (p^h) hd]
    exact natDegree_le_of_dvd ⟨B,hf⟩ h0
  have hrd : R.natDegree ≤ d := by
    by_contra! hg
    have := Nat.mul_le_mul_left e (show d+1 ≤ R.natDegree by omega)
    rw [Nat.mul_add,mul_one,mul_comm e d] at this
    omega
  exact Lifting.power_window hpe ha hu hr hrd hR hn

#print axioms lattice_power
#print axioms lattice_window
end Trinomial
