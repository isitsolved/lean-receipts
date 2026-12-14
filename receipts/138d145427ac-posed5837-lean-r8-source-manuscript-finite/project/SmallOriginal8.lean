import BinaryDegree8
import BinarySeven8
import BinaryChecks8
import EightDegree8
import TenDegree8
import OriginalEasy8
import Candidates8

/-! The remaining small cases. The modular obstruction depends on the
degree only, so p and k stay unrestricted throughout these tests. -/
noncomputable section
open Polynomial
namespace Trinomial.FiniteApplication
variable {p m k : ℕ}

theorem eight_irreducible (hp : p.Prime) (hp3 : 3 ≤ p) (hk : 0 < k) :
    Irreducible (X*(X^2+1)^8+C ((p:ℚ)^k) : ℚ[X]) := by
  by_contra hred
  have hr : (p,8,k) ∈ counterexamples := ⟨hp,hp3,by decide,hk,hred⟩
  obtain ⟨A,B,hA,hB,ha,hb,he⟩ := eight_degree hr
  obtain ⟨hc,hd⟩ := residue8_degree
  obtain ⟨h4,h6,h12⟩ := certificate8
  have hi := binary_degree hc hd h4 h6 h12
  let r := Int.castRingHom (ZMod 2)
  have ht : (X^17+X^16+1 : (ZMod 2)[X]) = A.map r * B.map r := by
    rw [← Polynomial.map_mul,← he]
    exact (map_binary hp hp3).symm
  have hv : residue8 ∣ A.map r * B.map r :=
    ⟨X^5+X+1,ht.symm.trans binary_factor_eight⟩
  rcases hi.prime.dvd_or_dvd hv with hl|hl
  · have := natDegree_le_of_dvd hl (hA.map r).ne_zero
    rw [hA.natDegree_map,ha,hd] at this
    omega
  · have := natDegree_le_of_dvd hl (hB.map r).ne_zero
    rw [hB.natDegree_map,hb,hd] at this
    omega

theorem ten_irreducible (hp : p.Prime) (hp3 : 3 ≤ p) (hk : 0 < k) :
    Irreducible (X*(X^2+1)^10+C ((p:ℚ)^k) : ℚ[X]) := by
  by_contra hred
  have hr : (p,10,k) ∈ counterexamples := ⟨hp,hp3,by decide,hk,hred⟩
  exact ten_binary hr (binary_seven certificate10.1 certificate10.2)

/-- Uniform for every odd prime p and every positive k. -/
theorem irreducible_m_le_eleven (hp : p.Prime) (hp3 : 3 ≤ p) (hm : 0 < m) (hu : m ≤ 11)
    (hk : 0 < k) : Irreducible (X*(X^2+1)^m+C ((p:ℚ)^k) : ℚ[X]) := by
  by_contra hred
  have hr : (p,m,k) ∈ counterexamples := ⟨hp,hp3,hm,hk,hred⟩
  have h8 := eight_le_m hr
  have hd := Nat.gcd_dvd_left m k
  rw [small_filter_gcd_two hr hu] at hd
  rcases (show m = 8 ∨ m = 10 by omega) with rfl|rfl
  · exact hred (eight_irreducible hp hp3 hk)
  · exact hred (ten_irreducible hp hp3 hk)

theorem twelve_le_m (hr : (p,m,k) ∈ counterexamples) : 12 ≤ m := by
  by_contra! h
  exact hr.2.2.2.2 (irreducible_m_le_eleven hr.1 hr.2.1 hr.2.2.1 (by omega) hr.2.2.2.1)

/-- Effective finite list for a fixed m, applying the binary exclusions
before the height and radius filters. -/
def remainingSlice (m : ℕ) : Finset (ℕ × ℕ) :=
  if m ≤ 11 then ∅ else posedCandidates m

theorem remainingSlice_complete {p m k : ℕ} (hp : p.Prime) (h4 : p%4=3)
    (hm : 0<m) (hk : 0<k)
    (hr : ¬ Irreducible (X*(X^2+1)^m+C ((p:ℚ)^k) : ℚ[X])) :
    (p,k) ∈ remainingSlice m := by
  have h : (p,m,k) ∈ counterexamples := ⟨hp,by omega,hm,hk,hr⟩
  rw [remainingSlice,if_neg (show ¬ m ≤ 11 by have := twelve_le_m h; omega)]
  exact Finset.mem_filter.mpr ⟨mem_candidates h,h4⟩

#print axioms remainingSlice_complete
#print axioms eight_irreducible
#print axioms ten_irreducible
#print axioms irreducible_m_le_eleven
#print axioms twelve_le_m
end Trinomial.FiniteApplication
