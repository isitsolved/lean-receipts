import Cert
import PackComparison

/-!
Both ranges of Theorem 1. For p.val = ν+1, the coefficient row uses
the homogeneous degree 2N part evaluated at (z,w) = (X,1), with the
factorial scaling in BesselGeneral.entry.
-/
namespace BesselGeneral

theorem checked_comparisons (p : Param) : certificates p 50 := by
  intro k m hm ht hp
  obtain ⟨d,h⟩ := Pack.valid (m+1) (by omega) (by omega)
  exact Pack.to_comparison p k m hp d h

theorem published_ranges (p : Param) (N : ℕ)
    (hb : p.val ≤ 51 ∨ N ≤ 52) : rowLC p N :=
  published_ranges_reduction p N (checked_comparisons p) hb

theorem coefficient_inequality (ν : ℝ) (hν : -(1:ℝ)/2 < ν) (N i : ℕ)
    (h : ν ≤ 50 ∨ N ≤ 52) (hl : 1 ≤ i) (hr : i < 2*N) :
    let p : Param := ⟨ν+1, by linarith⟩
    entry p N (i-1) * entry p N (i+1) ≤ entry p N i ^ 2 := by
  let p : Param := ⟨ν+1, by linarith⟩
  have hb : p.val ≤ 51 ∨ N ≤ 52 := by
    rcases h with hh | hh
    · left; change ν+1 ≤ 51; linarith
    · exact .inr hh
  exact published_ranges p N hb i hl hr

end BesselGeneral
#print axioms BesselGeneral.checked_comparisons
#print axioms BesselGeneral.published_ranges
#print axioms BesselGeneral.coefficient_inequality
