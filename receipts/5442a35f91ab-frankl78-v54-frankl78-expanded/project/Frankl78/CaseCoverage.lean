import Frankl78.Foundations

/-! V2: arithmetic coverage of v21 §13.4--13.5, for d ≥ 6.
    The assumptions are upstream mathematical obligations, not imported axioms.
    The route predicates describe inputs, NOT successful search verdicts. -/
namespace Frankl78

def HighCommonDomain (k j d h g t : ℕ) : Prop :=
  k ≤ 38 ∧ 7 ≤ j ∧ 6 ≤ d ∧ 2*d+6 ≤ h ∧ h ≤ k ∧
    5 ≤ g ∧ 5 ≤ t ∧ h+j+g+t = k+1

def Route1316 (k j d h g t : ℕ) : Prop := d = 6 ∧ h = 18

def Route1317 (k j d h g t : ℕ) : Prop := d = 6 ∧ 19 ≤ h ∧ h ≤ 22

def Route1318 (k j d h g t : ℕ) : Prop := k = 38 ∧ d = 7 ∧ h = 20

def Route1319 (k j d h g t : ℕ) : Prop :=
  (k = 36 ∧ j = 7 ∧ d = 7 ∧ h = 20 ∧ g = 5 ∧ t = 5) ∨
  (k = 37 ∧ j = 8 ∧ d = 7 ∧ h = 20 ∧ g = 5 ∧ t = 5) ∨
  (k = 37 ∧ j = 7 ∧ d = 7 ∧ h = 21 ∧ g = 5 ∧ t = 5) ∨
  (k = 38 ∧ j = 8 ∧ d = 7 ∧ h = 21 ∧ g = 5 ∧ t = 5) ∨
  (k = 38 ∧ j = 7 ∧ d = 7 ∧ h = 22 ∧ g = 5 ∧ t = 5)

def Route1320 (k j d h g t : ℕ) : Prop :=
  (k = 37 ∧ j = 7 ∧ d = 7 ∧ h = 20 ∧ g = 5 ∧ t = 6) ∨
  (k = 38 ∧ j = 7 ∧ d = 7 ∧ h = 21 ∧ g = 5 ∧ t = 6) ∨
  (k = 38 ∧ j = 7 ∧ d = 8 ∧ h = 22 ∧ g = 5 ∧ t = 5)

def Route1321 (k j d h g t : ℕ) : Prop :=
  (k = 37 ∧ j = 7 ∧ d = 7 ∧ h = 20 ∧ g = 6 ∧ t = 5) ∨
  (k = 38 ∧ j = 7 ∧ d = 7 ∧ h = 21 ∧ g = 6 ∧ t = 5)

/-- No dimensions above eight remain in this scalar domain. -/
theorem high_common_dimension {k j d h g t : ℕ}
    (H : HighCommonDomain k j d h g t) : 6 ≤ d ∧ d ≤ 8 ∧ h ≤ 22 := by
  rcases H with ⟨hk,hj,hd,hh,hk',hg,ht,hs⟩
  omega

/-- Every scalar state routes to one of v21 Props. 13.16--13.21.
    This does not prove the routes' geometric enumerations. -/
theorem high_common_route_coverage {k j d h g t : ℕ}
    (H : HighCommonDomain k j d h g t) :
    Route1316 k j d h g t ∨ Route1317 k j d h g t ∨
    Route1318 k j d h g t ∨ Route1319 k j d h g t ∨
    Route1320 k j d h g t ∨ Route1321 k j d h g t := by
  rcases H with ⟨hk,hj,hd,hh,hk',hg,ht,hs⟩
  by_cases h6 : d = 6
  · by_cases h18 : h = 18
    · exact Or.inl ⟨h6, h18⟩
    · exact Or.inr (Or.inl ⟨h6, by omega, by omega⟩)
  right; right
  by_cases h8 : d = 8
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (by omega)))))
  have h7 : d = 7 := by omega
  by_cases h38 : k = 38 ∧ h = 20
  · exact Or.inl ⟨h38.1,h7,h38.2⟩
  right
  by_cases hg6 : 6 ≤ g
  · right; right
    unfold Route1321
    by_cases he : k = 37
    · left; omega
    · right; omega
  by_cases ht6 : 6 ≤ t
  · right; left
    unfold Route1320
    by_cases he : k = 37
    · left; omega
    · right; left; omega
  left
  unfold Route1319
  by_cases he : k = 36
  · left; omega
  right
  by_cases he' : k = 37
  · by_cases h20 : h = 20
    · left; omega
    · right; left; omega
  right; right
  by_cases h21 : h = 21
  · left; omega
  · right; omega

/-- Anchor cardinalities for CP21 (d=7, h=20), from the upper-frequency
    lower bound d and the actual lower half-point and total cap. -/
theorem cp21_anchor_range (k b M : ℕ) (hk : 20 ≤ k) (hb : 7 ≤ b)
    (hhalf : 2*k+1-20 ≤ 2*M) (hcap : b+M ≤ k) :
    b = 7 ∨ b = 8 ∨ b = 9 := by omega

/-- CP22 (d=7, h=21), if lower count is exactly half. Higher offsets
    are NOT included in this equality hypothesis. -/
theorem cp22_exact_half_anchor_range (k b M : ℕ) (hk : 21 ≤ k) (hb : 7 ≤ b)
    (hhalf : 2*M = 2*k+1-21) (hcap : b+M ≤ k) :
    b = 7 ∨ b = 8 ∨ b = 9 ∨ b = 10 := by omega

#print axioms high_common_dimension
#print axioms high_common_route_coverage
#print axioms cp21_anchor_range
#print axioms cp22_exact_half_anchor_range
end Frankl78
