import OriginalFilter8
import RadiusApplication
import FinitenessTrinomials8

/-! Effective finite slices. The two bounds depend only on the requested m.
Membership is only a necessary test for reducibility. -/
open Polynomial
namespace Trinomial.FiniteApplication

def candidates (m : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (2*m+1)) ×ˢ (Finset.range m)).filter fun x =>
    let p := x.1
    let k := x.2
    let g := m.gcd k
    let e := m/g
    let D := ordCompl[p] g
    p.Prime ∧ 3 ≤ p ∧ 0 < k ∧ 3*k < 2*m ∧ 1 < D ∧
    p^(k/D) ≤ 2*m ∧ 4 ≤ e ∧ 2*m < cap e ∧
    p^(k/g) ≤ energyRadius e + 1

def posedCandidates (m : ℕ) : Finset (ℕ × ℕ) :=
  (candidates m).filter fun x => x.1 % 4 = 3

theorem mem_candidates {p m k : ℕ} (hr : (p,m,k) ∈ counterexamples) :
    (p,k) ∈ candidates m := by
  obtain ⟨hD,hQ⟩ := original_filter hr
  obtain ⟨he,hg⟩ := radius_restrictions hr
  have hpm := prime_linear_bound hr
  have hkm := (small_constants hr).1
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hpm),Finset.mem_range.mpr hkm⟩,
    hr.1,hr.2.1,hr.2.2.2.1,(original_slope hr).1,hD,hQ,he,effective_original hr,hg⟩

theorem irreducible_off_candidates {p m k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hm : 0 < m) (hk : 0 < k) (hn : (p,k) ∉ candidates m) :
    Irreducible (X*(X^2+1)^m+C ((p:ℚ)^k) : ℚ[X]) := by
  by_contra hred
  exact hn (mem_candidates ⟨hp,hp3,hm,hk,hred⟩)

/-- For the original conjecture one need only test these slices. This
does not assert that a surviving candidate is reducible. -/
theorem check_posed_slice {m : ℕ} (hm : 0 < m)
    (check : ∀ p k : ℕ, (p,k) ∈ posedCandidates m →
      Irreducible (X*(X^2+1)^m+C ((p:ℚ)^k) : ℚ[X])) :
    ∀ p k : ℕ, p.Prime → p%4 = 3 → 0 < k →
      Irreducible (X*(X^2+1)^m+C ((p:ℚ)^k) : ℚ[X]) := by
  intro p k hp h4 hk
  by_contra hred
  exact hred (check p k (Finset.mem_filter.mpr
    ⟨mem_candidates ⟨hp,by omega,hm,hk,hred⟩,h4⟩))

theorem check_posed_through_bound {B : ℕ} (hb : degreeBound B)
    (check : ∀ m, 0 < m → m ≤ B/2 → ∀ p k : ℕ, (p,k) ∈ posedCandidates m →
      Irreducible (X*(X^2+1)^m+C ((p:ℚ)^k) : ℚ[X])) :
    ∀ p m k : ℕ, p.Prime → p%4 = 3 → 0 < m → 0 < k →
      Irreducible (X*(X^2+1)^m+C ((p:ℚ)^k) : ℚ[X]) := by
  apply of_search_box hb
  intro p m k hp h4 hm hk hb' _ _ _ _
  exact check_posed_slice hm (check m hm hb') p k hp h4 hk

theorem some_bound : ∃ B, degreeBound B := exists_degreeBound remaining_finite

#print axioms mem_candidates
#print axioms irreducible_off_candidates
#print axioms check_posed_slice
#print axioms check_posed_through_bound
#print axioms some_bound
end Trinomial.FiniteApplication
