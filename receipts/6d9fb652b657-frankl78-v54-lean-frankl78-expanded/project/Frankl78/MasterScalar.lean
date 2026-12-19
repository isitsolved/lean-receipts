import Frankl78.NearSaturation

/-! Exact scalar entrance conditions of §§7,9,11--13.
These are conditional on the stated structural reductions, not substitutes
for them. Arithmetic is expressed using additive equalities to avoid hidden
Nat subtraction. -/
namespace Frankl78

/-- §9.1 (the crown). a,b,B are actual exclusive/tail populations in the
intended model; equations below are additive, including their nonnegativity. -/
def CrownScalar (k j n r h g w a b B : ℕ) : Prop :=
  k ≤ 38 ∧ j ≤ 1 ∧ 13 ≤ n ∧ 2*(n-1-j)+8 ≤ h ∧ h ≤ w ∧ w ≤ k ∧
  (2*k+2-h)/2 + (n-1-j) + r ≤ w ∧
  (if j = 0 then g = 0 else 5 ≤ g ∧ h+g ≤ k) ∧
  a+n+r = h+j ∧ b+n+r = w ∧ B+n+1+a+b+r = 2*k+1

theorem crown_tail_lower_bound {k j n r h g w a b B : ℕ}
    (H : CrownScalar k j n r h g w a b B) : n-j+r ≤ B := by
  rcases H with ⟨hk,hj,hn,hh,hw,hk',hr,hg,ha,hb,hB⟩
  omega

theorem crown_scalar_bounds {k j n r h g w a b B : ℕ}
    (H : CrownScalar k j n r h g w a b B) :
    13 ≤ n ∧ n ≤ 17 ∧ 30 ≤ h ∧ 32 ≤ k ∧ r ≤ 7 := by
  rcases H with ⟨hk,hj,hn,hh,hw,hk',hr,hg,ha,hb,hB⟩
  by_cases h0 : j=0
  · simp [h0] at hg
    omega
  · have h1 : j=1 := by omega
    simp [h1] at hg
    omega

/-- Exact §11.5 scalar list, before the geometric exclusions. -/
def TwoCommonScalar (k d h g t : ℕ) : Prop :=
  k ≤ 38 ∧ 10 ≤ d ∧ 2*d+8 ≤ h ∧ 5 ≤ g ∧ 2 ≤ t ∧ h+g+t+1=k

theorem two_common_scalar_classification {k d h g t : ℕ}
    (H : TwoCommonScalar k d h g t) :
    (k=36 ∧ d=10 ∧ h=28 ∧ g=5 ∧ t=2) ∨
    (k=37 ∧ d=10 ∧ h=28 ∧ g=5 ∧ t=3) ∨
    (k=37 ∧ d=10 ∧ h=28 ∧ g=6 ∧ t=2) ∨
    (k=37 ∧ d=10 ∧ h=29 ∧ g=5 ∧ t=2) ∨
    (k=38 ∧ d=10 ∧ h=28 ∧ g=5 ∧ t=4) ∨
    (k=38 ∧ d=10 ∧ h=28 ∧ g=6 ∧ t=3) ∨
    (k=38 ∧ d=10 ∧ h=28 ∧ g=7 ∧ t=2) ∨
    (k=38 ∧ d=10 ∧ h=29 ∧ g=5 ∧ t=3) ∨
    (k=38 ∧ d=10 ∧ h=29 ∧ g=6 ∧ t=2) ∨
    (k=38 ∧ d=10 ∧ h=30 ∧ g=5 ∧ t=2) ∨
    (k=38 ∧ d=11 ∧ h=30 ∧ g=5 ∧ t=2) := by
  rcases H with ⟨hk,hd,hh,hg,ht,hs⟩
  by_cases h_k36 : k = 36
  · left; omega
  · by_cases h_k37 : k = 37
    · by_cases h_h28 : h = 28
      · by_cases h_g5 : g = 5
        · right; left; omega
        · right; right; left; omega
      · right; right; right; left; omega
    · by_cases h_h28 : h = 28
      · by_cases h_g5 : g = 5
        · right; right; right; right; left; omega
        · by_cases h_g6 : g = 6
          · right; right; right; right; right; left; omega
          · right; right; right; right; right; right; left; omega
      · by_cases h_h29 : h = 29
        · by_cases h_g5 : g = 5
          · right; right; right; right; right; right; right; left; omega
          · right; right; right; right; right; right; right; right; left; omega
        · by_cases h_d10 : d = 10
          · right; right; right; right; right; right; right; right; right; left; omega
          · right; right; right; right; right; right; right; right; right; right; omega

/-- Common scalar domain of §12.2. Deliberately does not use stronger
near-saturation for d=9, since the 310 count is for the earlier domain. -/
def ThreeCommonScalar (k d h g t : ℕ) : Prop :=
  k ≤ 38 ∧ 9 ≤ d ∧ 2*d+3 ≤ h ∧ h < 2^d ∧
  (h%2=0 → 2*d+4 ≤ h) ∧ (10 ≤ d → 2*d+8 ≤ h) ∧ 5 ≤ g ∧ h+3+g+t=k+1

theorem three_common_scalar_bounds {k d h g t : ℕ}
    (H : ThreeCommonScalar k d h g t) : 9 ≤ d ∧ d ≤ 15 ∧ h ≤ 31 := by
  rcases H with ⟨hk,hd,hh,hpow,hpar,hbig,hg,hs⟩
  omega

/-- §13.4 entrance after the small slack and minimum-frequency lemmas. -/
def HighCommonScalar (k j d h g t : ℕ) : Prop :=
  k ≤ 38 ∧ 7 ≤ j ∧ d+j+1 ≥ 13 ∧ 13 ≤ h ∧ 2*d+3 ≤ h ∧ h < 2^d ∧
  (h%2=0 → 2*d+4 ≤ h) ∧ (5 ≤ d → 2*d+6 ≤ h) ∧
  (10 ≤ d → 2*d+8 ≤ h) ∧ 5 ≤ g ∧ 5 ≤ t ∧ h+j+g+t=k+1

theorem high_common_scalar_route {k j d h g t : ℕ}
    (H : HighCommonScalar k j d h g t) :
    d=4 ∨ d=5 ∨ Route1316 k j d h g t ∨ Route1317 k j d h g t ∨
      Route1318 k j d h g t ∨ Route1319 k j d h g t ∨ Route1320 k j d h g t ∨ Route1321 k j d h g t := by
  rcases H with ⟨hk,hj,hn,h13,hh,hpow,hpar,hnear,hbig,hg,ht,hs⟩
  by_cases hd : d ≤ 3
  · have hc : d=0 ∨ d=1 ∨ d=2 ∨ d=3 := by omega
    rcases hc with e|e|e|e <;> subst d <;> norm_num at hpow <;> omega
  by_cases he : d=4
  · exact Or.inl he
  by_cases hf : d=5
  · exact Or.inr (Or.inl hf)
  have h6 : 6 ≤ d := by omega
  have hdom : HighCommonDomain k j d h g t := ⟨hk,hj,h6,hnear (by omega),by omega,hg,ht,hs⟩
  exact Or.inr (Or.inr (high_common_route_coverage hdom))

/-- Actual root slack in additive form. This is only used for j ≥ 1. -/
def ActualSlack {α : Type*} [DecidableEq α] {F : Family α} (R : Root F) (t : ℕ) : Prop :=
  R.h+R.j+R.g+t=R.k+1

/-- Explicit intermediate scalar domain for j=4,5,6. -/
def MiddleCommonScalar (k j d h g t : ℕ) : Prop :=
  k ≤ 38 ∧ 4 ≤ j ∧ j ≤ 6 ∧ d+j+1 ≥ 13 ∧ 13 ≤ h ∧
  2*d+3 ≤ h ∧ h < 2^d ∧ (h%2=0 → 2*d+4 ≤ h) ∧
  (5 ≤ d → 2*d+6 ≤ h) ∧ (10 ≤ d → 2*d+8 ≤ h) ∧
  5 ≤ g ∧ 4 ≤ t ∧ h+j+g+t=k+1

/-- The intermediate obligations which the current Lean source does NOT
yet establish unconditionally. All are stated on actual Root F objects. -/
structure MasterStructuralObligations (α : Type*) [DecidableEq α] : Prop where
  smallGround : SmallGround12 α
  largeDimension : ∀ (F : Family α) (R : Root F), 10 ≤ R.d → 2*R.d+8 ≤ R.h
  slackFour : ∀ (F : Family α) (R : Root F) (t : ℕ),
    4 ≤ R.j → ActualSlack R t → 4 ≤ t
  slackFive : ∀ (F : Family α) (R : Root F) (t : ℕ),
    7 ≤ R.j → ActualSlack R t → 5 ≤ t

structure MasterTerminalObligations (α : Type*) [DecidableEq α] : Prop where
  crown : ∀ (F : Family α) (R : Root F),
    13 ≤ (activeGround F).card → R.j ≤ 1 → 2*R.d+8 ≤ R.h → False
  two : ∀ (F : Family α) (R : Root F) (t : ℕ),
    R.j=2 → TwoCommonScalar R.k R.d R.h R.g t → ActualSlack R t → False
  three : ∀ (F : Family α) (R : Root F) (t : ℕ),
    R.j=3 → ThreeCommonScalar R.k R.d R.h R.g t → 2 ≤ t → False
  middle : ∀ (F : Family α) (R : Root F) (t : ℕ),
    MiddleCommonScalar R.k R.j R.d R.h R.g t → False
  high : ∀ (F : Family α) (R : Root F) (t : ℕ),
    HighCommonScalar R.k R.j R.d R.h R.g t → False

/-- Refined global assembly: derives exact scalar entrance conditions from
the same root. A checked version of this theorem would still be conditional
on S and E. In particular it does not turn a finite output log into a proof. -/
theorem target78_of_refined_obligations {α : Type*} [DecidableEq α]
    (S : MasterStructuralObligations α) (E : MasterTerminalObligations α) : Target78 α := by
  classical
  by_contra hn
  obtain ⟨F,⟨R⟩⟩ := root_exists hn
  have hn13 := root_n_ge_13 R S.smallGround
  have hnEq := root_n_identity R
  have hk := R.kBound
  by_cases h01 : R.j ≤ 1
  · have hd : 10 ≤ R.d := by omega
    exact E.crown F R hn13 h01 (S.largeDimension F R hd)
  have hj2 : 2 ≤ R.j := by omega
  obtain ⟨t,ht⟩ := root_common_slack R (by omega)
  have hslack : ActualSlack R t := ht
  have hg := root_g_ge_five R
  have hpar := root_parity_bound R
  have hp := root_strict_power_bound R
  have hlarge := S.largeDimension F R
  have hnear := root_near_saturation_v13 R
  have ht2 := root_slack_two R t hj2 ht
  by_cases he2 : R.j=2
  · have hd : 10 ≤ R.d := by omega
    exact E.two F R t he2 ⟨hk,hd,hlarge hd,hg,ht2,by omega⟩ hslack
  by_cases he3 : R.j=3
  · have hd : 9 ≤ R.d := by omega
    exact E.three F R t he3 ⟨hk,hd,hpar.1,hp,hpar.2,hlarge,hg,by omega⟩ ht2
  have hj4 : 4 ≤ R.j := by omega
  have h13 := root_min_frequency R
  have ht4 := S.slackFour F R t hj4 hslack
  by_cases hj6 : R.j ≤ 6
  · exact E.middle F R t ⟨hk,hj4,hj6,by omega,h13,hpar.1,hp,hpar.2,hnear,hlarge,hg,ht4,ht⟩
  have hj7 : 7 ≤ R.j := by omega
  have ht5 := S.slackFive F R t hj7 hslack
  exact E.high F R t ⟨hk,hj7,by omega,h13,hpar.1,hp,hpar.2,hnear,hlarge,hg,ht5,ht⟩

#print axioms target78_of_refined_obligations
#print axioms crown_tail_lower_bound
#print axioms two_common_scalar_classification
#print axioms high_common_scalar_route
end Frankl78
