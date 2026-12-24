import Mathlib.Data.Int.Basic

namespace Letac.Third

abbrev Record := ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ

def restrictPair (c : Record) : Prop :=
  let (x,y,z,p,q,v,e₀,e₁,e₂,d₀,d₁,d₂,k) := c
  (x,y,z,p,q,v) = (0,0,1,1,-2,1) ∨ (x,y,z,p,q,v) = (-1,3,-2,0,-1,2) ∨
  ∀ l m s r t L M S R T D : ℤ,
  (0 ≤ l ∧ 0 ≤ m ∧ 0 ≤ s ∧ 0 ≤ r ∧ 0 ≤ t) →
  (0 ≤ L ∧ 0 ≤ M ∧ 0 ≤ S ∧ 0 ≤ R ∧ 0 ≤ T ∧ 0 ≤ D) →
  m+s+x*r+p*t = e₀ →
  l-m-s+y*r+q*t = e₁ →
  s+z*r+v*t = e₂ →
  (k=0 → D=l+m) →
  (k≠2 → M+S+x*R+p*T+(x-z)*r+v*t+s = d₀) →
  (k≠2 → L-M-S+y*R+q*T+D+(y-x+2*z)*r+(p-2*v)*t-s = d₁) →
  (k≠2 → S+z*R+v*T-D+(-y)*r+(q+v)*t = d₂) → False

set_option maxHeartbeats 4000000

private theorem case0 : restrictPair (-1, 5, -5, 1, -4, 4, -20, 30, 10, -7, 18, -8, 1) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case1 : restrictPair (0, 1, -1, 1, -4, 4, -6, 10, 2, -1, 4, -2, 1) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case2 : restrictPair (0, 1, -1, 1, -3, 3, -4, 7, 1, 0, 2, -1, 1) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case3 : restrictPair (0, 1, -1, 1, -2, 2, -2, 4, 0, 1, 0, 0, 1) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case4 : restrictPair (1, -4, 4, -1, 5, -5, 19, -26, -12, 10, -21, 9, 1) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case5 : restrictPair (1, -4, 4, 0, 1, -1, 5, -6, -4, 4, -7, 3, 1) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case6 : restrictPair (1, -3, 3, 0, 1, -1, 3, -3, -3, 3, -5, 2, 1) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case7 : restrictPair (1, -2, 2, 0, 1, -1, 1, 0, -2, 2, -3, 1, 1) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case8 : restrictPair (1, -1, 1, 1, -2, 2, -2, 4, 0, 1, 0, 0, 1) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case9 : restrictPair (-1, -9, 19, 1, 8, -17, 37, -65, 1, 11, -29, 20, 1) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case10 : restrictPair (0, -1, 2, 1, 0, -1, 2, -3, 0, 2, -3, 2, 1) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case11 : restrictPair (0, -1, 2, 1, 1, -3, 2, -3, 0, 2, -3, 2, 1) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case12 : restrictPair (0, -1, 2, 1, 2, -5, 2, -3, 0, 2, -3, 2, 1) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case13 : restrictPair (0, -1, 2, 1, 3, -7, 2, -3, 0, 2, -3, 2, 1) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case14 : restrictPair (0, -1, 2, 1, 4, -9, 2, -3, 0, 2, -3, 2, 1) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case15 : restrictPair (0, -1, 2, 1, 5, -11, 2, -3, 0, 2, -3, 2, 1) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case16 : restrictPair (0, -1, 2, 1, 6, -13, 2, -3, 0, 2, -3, 2, 1) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case17 : restrictPair (0, -1, 2, 1, 7, -15, 2, -3, 0, 2, -3, 2, 1) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case18 : restrictPair (0, -1, 2, 1, 8, -17, 2, -3, 0, 2, -3, 2, 1) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case19 : restrictPair (1, -1, 1, 0, -1, 2, -2, 4, 0, 1, 0, 0, 1) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case20 : restrictPair (1, 0, -1, 0, -1, 2, -2, 4, 0, 1, 0, 0, 1) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case21 : restrictPair (1, 1, -3, 0, -1, 2, -2, 4, 0, 1, 0, 0, 1) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case22 : restrictPair (1, 2, -5, 0, -1, 2, -2, 4, 0, 1, 0, 0, 1) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case23 : restrictPair (1, 3, -7, 0, -1, 2, -2, 4, 0, 1, 0, 0, 1) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case24 : restrictPair (1, 4, -9, 0, -1, 2, -2, 4, 0, 1, 0, 0, 1) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case25 : restrictPair (1, 5, -11, 0, -1, 2, -2, 4, 0, 1, 0, 0, 1) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case26 : restrictPair (1, 6, -13, 0, -1, 2, -2, 4, 0, 1, 0, 0, 1) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case27 : restrictPair (1, 7, -15, 0, -1, 2, -2, 4, 0, 1, 0, 0, 1) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case28 : restrictPair (1, 8, -17, -1, -9, 19, -37, 66, -1, -8, 26, -18, 1) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case29 : restrictPair (1, 8, -17, 0, -1, 2, -2, 4, 0, 1, 0, 0, 1) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case30 : restrictPair (-3, 6, -1, 2, -4, 1, 1, -20, 33, -8, 12, 6, 1) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case31 : restrictPair (0, 0, 1, 1, -2, 1, 0, 0, 1, 1, -1, 1, 1) := by
  unfold restrictPair
  dsimp only
  exact Or.inl rfl

private theorem case32 : restrictPair (0, 0, 1, 1, -2, 2, -2, 4, 0, 1, 0, 0, 1) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case33 : restrictPair (1, -2, 1, -1, 2, 0, 0, 4, -6, 3, -4, 0, 1) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case34 : restrictPair (1, -2, 1, 0, 0, 1, -1, 4, -3, 2, -2, 0, 1) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case35 : restrictPair (1, -2, 2, 0, 0, 1, 1, 0, -2, 2, -3, 1, 1) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case36 : restrictPair (2, -4, 1, -3, 6, -1, -2, 24, -35, 11, -15, -5, 1) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case37 : restrictPair (2, -4, 1, -1, 2, 0, -2, 12, -14, 5, -6, -2, 1) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case38 : restrictPair (0, -5, 9, 0, 4, -7, 16, -27, -1, 6, -14, 9, 1) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case39 : restrictPair (0, -1, 2, 0, 0, 1, 2, -3, 0, 2, -3, 2, 1) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case40 : restrictPair (0, -1, 2, 0, 1, -1, 2, -3, 0, 2, -3, 2, 1) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case41 : restrictPair (0, -1, 2, 0, 2, -3, 2, -3, 0, 2, -3, 2, 1) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case42 : restrictPair (0, -1, 2, 0, 3, -5, 2, -3, 0, 2, -3, 2, 1) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case43 : restrictPair (0, -1, 2, 0, 4, -7, 2, -3, 0, 2, -3, 2, 1) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case44 : restrictPair (0, 0, 1, 0, -1, 2, -2, 4, 0, 1, 0, 0, 1) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case45 : restrictPair (0, 1, -1, 0, -1, 2, -2, 4, 0, 1, 0, 0, 1) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case46 : restrictPair (0, 2, -3, 0, -1, 2, -2, 4, 0, 1, 0, 0, 1) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case47 : restrictPair (0, 3, -5, 0, -1, 2, -2, 4, 0, 1, 0, 0, 1) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case48 : restrictPair (0, 4, -7, 0, -5, 9, -16, 28, 1, -3, 11, -7, 1) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case49 : restrictPair (0, 4, -7, 0, -1, 2, -2, 4, 0, 1, 0, 0, 1) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case50 : restrictPair (-3, 6, -1, 2, -4, 1, 1, -20, 33, -8, 12, 6, 1) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case51 : restrictPair (0, 0, 1, 1, -2, 1, 0, 0, 1, 1, -1, 1, 1) := by
  unfold restrictPair
  dsimp only
  exact Or.inl rfl

private theorem case52 : restrictPair (1, -2, 1, -1, 2, 0, 0, 4, -6, 3, -4, 0, 1) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case53 : restrictPair (1, -2, 1, 0, 0, 1, -1, 4, -3, 2, -2, 0, 1) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case54 : restrictPair (1, -2, 1, 1, -2, 2, -2, 4, 0, 1, 0, 0, 1) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case55 : restrictPair (1, -2, 2, 1, -2, 1, 1, 0, -2, 2, -3, 1, 1) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case56 : restrictPair (2, -4, 1, -3, 6, -1, -2, 24, -35, 11, -15, -5, 1) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case57 : restrictPair (2, -4, 1, -1, 2, 0, -2, 12, -14, 5, -6, -2, 1) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case58 : restrictPair (-1, -1, 5, 1, 0, -3, 9, -17, 3, 3, -7, 6, 1) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case59 : restrictPair (0, -1, 2, 1, -2, 1, 2, -3, 0, 2, -3, 2, 1) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case60 : restrictPair (0, -1, 2, 1, -1, -1, 2, -3, 0, 2, -3, 2, 1) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case61 : restrictPair (0, -1, 2, 1, 0, -3, 2, -3, 0, 2, -3, 2, 1) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case62 : restrictPair (1, -2, 1, 0, -1, 2, -2, 4, 0, 1, 0, 0, 1) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case63 : restrictPair (1, -1, -1, 0, -1, 2, -2, 4, 0, 1, 0, 0, 1) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case64 : restrictPair (1, 0, -3, -1, -1, 5, -9, 18, -3, 0, 4, -4, 1) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case65 : restrictPair (1, 0, -3, 0, -1, 2, -2, 4, 0, 1, 0, 0, 1) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case66 : restrictPair (-5, 10, -2, 4, -8, 2, 1, -32, 54, -14, 21, 9, 2) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case67 : restrictPair (-3, 6, -1, 2, -4, 1, 1, -20, 33, -8, 12, 6, 2) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case68 : restrictPair (1, -2, 1, -1, 2, 0, 0, 4, -6, 3, -4, 0, 2) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case69 : restrictPair (1, -2, 2, -1, 2, 0, 1, 0, -2, 2, -3, 1, 2) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case70 : restrictPair (2, -4, 1, -3, 6, -1, -2, 24, -35, 11, -15, -5, 2) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case71 : restrictPair (2, -4, 1, -1, 2, 0, -2, 12, -14, 5, -6, -2, 2) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case72 : restrictPair (2, -4, 2, -1, 2, 0, 0, 4, -6, 3, -4, 0, 2) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case73 : restrictPair (3, -6, 2, -1, 2, 0, -1, 8, -10, 4, -5, -1, 2) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case74 : restrictPair (4, -8, 2, -5, 10, -2, -2, 36, -56, 17, -24, -8, 2) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case75 : restrictPair (4, -8, 2, -1, 2, 0, -2, 12, -14, 5, -6, -2, 2) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case76 : restrictPair (-1, 3, -2, 0, -1, 2, -2, 4, 0, 1, 0, 0, 2) := by
  unfold restrictPair
  dsimp only
  exact Or.inr (Or.inl rfl)

private theorem case77 : restrictPair (-1, 3, -2, 1, -4, 4, -5, 7, 4, -1, 4, -1, 2) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case78 : restrictPair (0, -1, 2, -1, 2, 0, 2, -3, 0, 2, -3, 2, 2) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case79 : restrictPair (0, -1, 2, -1, 3, -2, 2, -3, 0, 2, -3, 2, 2) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case80 : restrictPair (1, -4, 4, -1, 3, -2, 5, -6, -4, 4, -7, 3, 2) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case81 : restrictPair (-7, 13, -1, 6, -11, 1, 24, -113, 125, -29, 35, 30, 0) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case82 : restrictPair (-3, 7, -3, 1, -2, 1, -4, 1, 11, -3, 7, 0, 0) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case83 : restrictPair (-3, 7, -3, 4, -9, 4, -16, -3, 55, -19, 35, 0, 0) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case84 : restrictPair (-2, 5, -2, 1, -2, 1, -3, 1, 8, -2, 5, 0, 0) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case85 : restrictPair (-1, -9, 19, 1, 8, -17, 350, -619, 9, 91, -261, 180, 0) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case86 : restrictPair (-1, 1, 2, 1, -1, -1, 9, -20, 8, 1, -4, 6, 0) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case87 : restrictPair (-1, 3, -1, 1, -2, 1, -2, 1, 5, -1, 3, 0, 0) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case88 : restrictPair (-1, 5, -5, 1, -4, 4, -28, 41, 15, -11, 27, -12, 0) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case89 : restrictPair (0, -1, 2, 1, 0, -1, 3, -5, 0, 2, -3, 2, 0) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case90 : restrictPair (0, -1, 2, 1, 1, -3, 7, -12, 0, 3, -6, 4, 0) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case91 : restrictPair (0, -1, 2, 1, 2, -5, 11, -19, 0, 4, -9, 6, 0) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case92 : restrictPair (0, -1, 2, 1, 3, -7, 15, -26, 0, 5, -12, 8, 0) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case93 : restrictPair (0, -1, 2, 1, 4, -9, 19, -33, 0, 6, -15, 10, 0) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case94 : restrictPair (0, -1, 2, 1, 5, -11, 23, -40, 0, 7, -18, 12, 0) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case95 : restrictPair (0, -1, 2, 1, 6, -13, 27, -47, 0, 8, -21, 14, 0) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case96 : restrictPair (0, -1, 2, 1, 7, -15, 31, -54, 0, 9, -24, 16, 0) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case97 : restrictPair (0, -1, 2, 1, 8, -17, 35, -61, 0, 10, -27, 18, 0) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case98 : restrictPair (0, 0, 1, 1, -1, -1, 3, -6, 2, 1, -2, 2, 0) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case99 : restrictPair (0, 1, -1, 1, -4, 4, -7, 11, 3, -2, 6, -3, 0) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case100 : restrictPair (0, 1, -1, 1, -3, 3, -5, 8, 2, -1, 4, -2, 0) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case101 : restrictPair (0, 1, -1, 1, -2, 2, -3, 5, 1, 0, 2, -1, 0) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case102 : restrictPair (1, -4, 4, -1, 5, -5, 27, -38, -16, 13, -28, 12, 0) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case103 : restrictPair (1, -4, 4, 0, 1, -1, 6, -8, -4, 4, -7, 3, 0) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case104 : restrictPair (1, -3, 3, 0, 1, -1, 4, -5, -3, 3, -5, 2, 0) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case105 : restrictPair (1, -2, 1, -3, 7, -3, 3, 2, -12, 5, -8, 0, 0) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case106 : restrictPair (1, -2, 1, -2, 5, -2, 2, 2, -9, 4, -6, 0, 0) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case107 : restrictPair (1, -2, 1, -1, 3, -1, 1, 2, -6, 3, -4, 0, 0) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case108 : restrictPair (1, -2, 1, 0, 1, 0, 0, 2, -3, 2, -2, 0, 0) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case109 : restrictPair (1, -2, 2, 0, 1, -1, 2, -2, -2, 2, -3, 1, 0) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case110 : restrictPair (1, -1, -1, -1, 1, 2, -10, 23, -9, 1, 3, -6, 0) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case111 : restrictPair (1, -1, -1, 0, 0, 1, -4, 9, -3, 1, 1, -2, 0) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case112 : restrictPair (1, -1, 1, 0, 1, -1, 0, 1, -1, 1, -1, 0, 0) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case113 : restrictPair (1, 0, -1, 0, -1, 2, -4, 8, -1, 0, 2, -2, 0) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case114 : restrictPair (1, 1, -3, 0, -1, 2, -8, 15, -1, -1, 5, -4, 0) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case115 : restrictPair (1, 2, -5, 0, -1, 2, -12, 22, -1, -2, 8, -6, 0) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case116 : restrictPair (1, 3, -7, 0, -1, 2, -16, 29, -1, -3, 11, -8, 0) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case117 : restrictPair (1, 4, -9, 0, -1, 2, -20, 36, -1, -4, 14, -10, 0) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case118 : restrictPair (1, 5, -11, 0, -1, 2, -24, 43, -1, -5, 17, -12, 0) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case119 : restrictPair (1, 6, -13, 0, -1, 2, -28, 50, -1, -6, 20, -14, 0) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case120 : restrictPair (1, 7, -15, 0, -1, 2, -32, 57, -1, -7, 23, -16, 0) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case121 : restrictPair (1, 8, -17, -1, -9, 19, -351, 622, -10, -89, 260, -180, 0) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case122 : restrictPair (1, 8, -17, 0, -1, 2, -36, 64, -1, -8, 26, -18, 0) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case123 : restrictPair (2, -3, 1, -1, 2, 0, -1, 5, -5, 2, -2, -1, 0) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case124 : restrictPair (3, -5, 1, -1, 2, 0, -2, 9, -9, 3, -3, -2, 0) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case125 : restrictPair (4, -9, 4, -3, 7, -3, 15, 6, -56, 21, -36, 0, 0) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case126 : restrictPair (4, -7, 1, -1, 2, 0, -3, 13, -13, 4, -4, -3, 0) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case127 : restrictPair (5, -9, 1, -1, 2, 0, -4, 17, -17, 5, -5, -4, 0) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case128 : restrictPair (6, -11, 1, -7, 13, -1, -25, 116, -126, 31, -36, -30, 0) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case129 : restrictPair (6, -11, 1, -1, 2, 0, -5, 21, -21, 6, -6, -5, 0) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case130 : restrictPair (-3, 6, -1, 2, -4, 1, 1, -14, 22, -5, 8, 4, 0) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case131 : restrictPair (0, -5, 9, 0, 4, -7, 71, -122, -4, 21, -56, 36, 0) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case132 : restrictPair (0, -1, 2, 0, 1, -1, 3, -5, 0, 2, -3, 2, 0) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case133 : restrictPair (0, -1, 2, 0, 2, -3, 7, -12, 0, 3, -6, 4, 0) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case134 : restrictPair (0, -1, 2, 0, 3, -5, 11, -19, 0, 4, -9, 6, 0) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case135 : restrictPair (0, -1, 2, 0, 4, -7, 15, -26, 0, 5, -12, 8, 0) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case136 : restrictPair (0, 0, 1, 1, -2, 1, 1, -2, 1, 1, -1, 1, 0) := by
  unfold restrictPair
  dsimp only
  exact Or.inl rfl

private theorem case137 : restrictPair (0, 1, -1, 0, -1, 2, -3, 5, 1, 0, 2, -1, 0) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case138 : restrictPair (0, 2, -3, 0, -1, 2, -7, 12, 1, -1, 5, -3, 0) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case139 : restrictPair (0, 3, -5, 0, -1, 2, -11, 19, 1, -2, 8, -5, 0) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case140 : restrictPair (0, 4, -7, 0, -5, 9, -71, 122, 5, -19, 55, -35, 0) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case141 : restrictPair (0, 4, -7, 0, -1, 2, -15, 26, 1, -3, 11, -7, 0) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case142 : restrictPair (1, -2, 1, -1, 2, 0, 0, 2, -3, 2, -2, 0, 0) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case143 : restrictPair (2, -4, 1, -3, 6, -1, -1, 14, -21, 7, -9, -3, 0) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case144 : restrictPair (2, -4, 1, -1, 2, 0, -1, 6, -7, 3, -3, -1, 0) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case145 : restrictPair (-3, 6, -1, 2, -4, 1, 0, -7, 13, -3, 5, 2, 0) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case146 : restrictPair (-2, 3, 1, 1, -2, 1, -1, 1, 2, 0, 1, 0, 0) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case147 : restrictPair (-1, -1, 5, 1, 0, -3, 21, -41, 8, 4, -13, 12, 0) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case148 : restrictPair (-1, 1, 2, 1, -2, 1, -1, 1, 2, 0, 1, 0, 0) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case149 : restrictPair (0, -1, 2, 1, -1, -1, 3, -6, 2, 1, -2, 2, 0) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case150 : restrictPair (0, -1, 2, 1, 0, -3, 7, -13, 2, 2, -5, 4, 0) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case151 : restrictPair (1, -2, 1, -1, 3, -2, 0, 1, -1, 1, -1, 0, 0) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case152 : restrictPair (1, -2, 1, 0, 1, -1, 0, 1, -1, 1, -1, 0, 0) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case153 : restrictPair (1, -1, -1, 0, -1, 2, -4, 8, -1, 0, 2, -2, 0) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case154 : restrictPair (1, 0, -3, -1, -1, 5, -22, 43, -7, -3, 13, -12, 0) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case155 : restrictPair (1, 0, -3, 0, -1, 2, -8, 15, -1, -1, 5, -4, 0) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case156 : restrictPair (2, -4, 1, -3, 6, -1, -1, 9, -12, 4, -5, -2, 0) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

private theorem case157 : restrictPair (2, -4, 1, -1, 2, 0, -1, 5, -5, 2, -2, -1, 0) := by
  unfold restrictPair
  dsimp only
  right; right
  intros
  omega

def records : List Record := [
  (-1, 5, -5, 1, -4, 4, -20, 30, 10, -7, 18, -8, 1),
  (0, 1, -1, 1, -4, 4, -6, 10, 2, -1, 4, -2, 1),
  (0, 1, -1, 1, -3, 3, -4, 7, 1, 0, 2, -1, 1),
  (0, 1, -1, 1, -2, 2, -2, 4, 0, 1, 0, 0, 1),
  (1, -4, 4, -1, 5, -5, 19, -26, -12, 10, -21, 9, 1),
  (1, -4, 4, 0, 1, -1, 5, -6, -4, 4, -7, 3, 1),
  (1, -3, 3, 0, 1, -1, 3, -3, -3, 3, -5, 2, 1),
  (1, -2, 2, 0, 1, -1, 1, 0, -2, 2, -3, 1, 1),
  (1, -1, 1, 1, -2, 2, -2, 4, 0, 1, 0, 0, 1),
  (-1, -9, 19, 1, 8, -17, 37, -65, 1, 11, -29, 20, 1),
  (0, -1, 2, 1, 0, -1, 2, -3, 0, 2, -3, 2, 1),
  (0, -1, 2, 1, 1, -3, 2, -3, 0, 2, -3, 2, 1),
  (0, -1, 2, 1, 2, -5, 2, -3, 0, 2, -3, 2, 1),
  (0, -1, 2, 1, 3, -7, 2, -3, 0, 2, -3, 2, 1),
  (0, -1, 2, 1, 4, -9, 2, -3, 0, 2, -3, 2, 1),
  (0, -1, 2, 1, 5, -11, 2, -3, 0, 2, -3, 2, 1),
  (0, -1, 2, 1, 6, -13, 2, -3, 0, 2, -3, 2, 1),
  (0, -1, 2, 1, 7, -15, 2, -3, 0, 2, -3, 2, 1),
  (0, -1, 2, 1, 8, -17, 2, -3, 0, 2, -3, 2, 1),
  (1, -1, 1, 0, -1, 2, -2, 4, 0, 1, 0, 0, 1),
  (1, 0, -1, 0, -1, 2, -2, 4, 0, 1, 0, 0, 1),
  (1, 1, -3, 0, -1, 2, -2, 4, 0, 1, 0, 0, 1),
  (1, 2, -5, 0, -1, 2, -2, 4, 0, 1, 0, 0, 1),
  (1, 3, -7, 0, -1, 2, -2, 4, 0, 1, 0, 0, 1),
  (1, 4, -9, 0, -1, 2, -2, 4, 0, 1, 0, 0, 1),
  (1, 5, -11, 0, -1, 2, -2, 4, 0, 1, 0, 0, 1),
  (1, 6, -13, 0, -1, 2, -2, 4, 0, 1, 0, 0, 1),
  (1, 7, -15, 0, -1, 2, -2, 4, 0, 1, 0, 0, 1),
  (1, 8, -17, -1, -9, 19, -37, 66, -1, -8, 26, -18, 1),
  (1, 8, -17, 0, -1, 2, -2, 4, 0, 1, 0, 0, 1),
  (-3, 6, -1, 2, -4, 1, 1, -20, 33, -8, 12, 6, 1),
  (0, 0, 1, 1, -2, 1, 0, 0, 1, 1, -1, 1, 1),
  (0, 0, 1, 1, -2, 2, -2, 4, 0, 1, 0, 0, 1),
  (1, -2, 1, -1, 2, 0, 0, 4, -6, 3, -4, 0, 1),
  (1, -2, 1, 0, 0, 1, -1, 4, -3, 2, -2, 0, 1),
  (1, -2, 2, 0, 0, 1, 1, 0, -2, 2, -3, 1, 1),
  (2, -4, 1, -3, 6, -1, -2, 24, -35, 11, -15, -5, 1),
  (2, -4, 1, -1, 2, 0, -2, 12, -14, 5, -6, -2, 1),
  (0, -5, 9, 0, 4, -7, 16, -27, -1, 6, -14, 9, 1),
  (0, -1, 2, 0, 0, 1, 2, -3, 0, 2, -3, 2, 1),
  (0, -1, 2, 0, 1, -1, 2, -3, 0, 2, -3, 2, 1),
  (0, -1, 2, 0, 2, -3, 2, -3, 0, 2, -3, 2, 1),
  (0, -1, 2, 0, 3, -5, 2, -3, 0, 2, -3, 2, 1),
  (0, -1, 2, 0, 4, -7, 2, -3, 0, 2, -3, 2, 1),
  (0, 0, 1, 0, -1, 2, -2, 4, 0, 1, 0, 0, 1),
  (0, 1, -1, 0, -1, 2, -2, 4, 0, 1, 0, 0, 1),
  (0, 2, -3, 0, -1, 2, -2, 4, 0, 1, 0, 0, 1),
  (0, 3, -5, 0, -1, 2, -2, 4, 0, 1, 0, 0, 1),
  (0, 4, -7, 0, -5, 9, -16, 28, 1, -3, 11, -7, 1),
  (0, 4, -7, 0, -1, 2, -2, 4, 0, 1, 0, 0, 1),
  (-3, 6, -1, 2, -4, 1, 1, -20, 33, -8, 12, 6, 1),
  (0, 0, 1, 1, -2, 1, 0, 0, 1, 1, -1, 1, 1),
  (1, -2, 1, -1, 2, 0, 0, 4, -6, 3, -4, 0, 1),
  (1, -2, 1, 0, 0, 1, -1, 4, -3, 2, -2, 0, 1),
  (1, -2, 1, 1, -2, 2, -2, 4, 0, 1, 0, 0, 1),
  (1, -2, 2, 1, -2, 1, 1, 0, -2, 2, -3, 1, 1),
  (2, -4, 1, -3, 6, -1, -2, 24, -35, 11, -15, -5, 1),
  (2, -4, 1, -1, 2, 0, -2, 12, -14, 5, -6, -2, 1),
  (-1, -1, 5, 1, 0, -3, 9, -17, 3, 3, -7, 6, 1),
  (0, -1, 2, 1, -2, 1, 2, -3, 0, 2, -3, 2, 1),
  (0, -1, 2, 1, -1, -1, 2, -3, 0, 2, -3, 2, 1),
  (0, -1, 2, 1, 0, -3, 2, -3, 0, 2, -3, 2, 1),
  (1, -2, 1, 0, -1, 2, -2, 4, 0, 1, 0, 0, 1),
  (1, -1, -1, 0, -1, 2, -2, 4, 0, 1, 0, 0, 1),
  (1, 0, -3, -1, -1, 5, -9, 18, -3, 0, 4, -4, 1),
  (1, 0, -3, 0, -1, 2, -2, 4, 0, 1, 0, 0, 1),
  (-5, 10, -2, 4, -8, 2, 1, -32, 54, -14, 21, 9, 2),
  (-3, 6, -1, 2, -4, 1, 1, -20, 33, -8, 12, 6, 2),
  (1, -2, 1, -1, 2, 0, 0, 4, -6, 3, -4, 0, 2),
  (1, -2, 2, -1, 2, 0, 1, 0, -2, 2, -3, 1, 2),
  (2, -4, 1, -3, 6, -1, -2, 24, -35, 11, -15, -5, 2),
  (2, -4, 1, -1, 2, 0, -2, 12, -14, 5, -6, -2, 2),
  (2, -4, 2, -1, 2, 0, 0, 4, -6, 3, -4, 0, 2),
  (3, -6, 2, -1, 2, 0, -1, 8, -10, 4, -5, -1, 2),
  (4, -8, 2, -5, 10, -2, -2, 36, -56, 17, -24, -8, 2),
  (4, -8, 2, -1, 2, 0, -2, 12, -14, 5, -6, -2, 2),
  (-1, 3, -2, 0, -1, 2, -2, 4, 0, 1, 0, 0, 2),
  (-1, 3, -2, 1, -4, 4, -5, 7, 4, -1, 4, -1, 2),
  (0, -1, 2, -1, 2, 0, 2, -3, 0, 2, -3, 2, 2),
  (0, -1, 2, -1, 3, -2, 2, -3, 0, 2, -3, 2, 2),
  (1, -4, 4, -1, 3, -2, 5, -6, -4, 4, -7, 3, 2),
  (-7, 13, -1, 6, -11, 1, 24, -113, 125, -29, 35, 30, 0),
  (-3, 7, -3, 1, -2, 1, -4, 1, 11, -3, 7, 0, 0),
  (-3, 7, -3, 4, -9, 4, -16, -3, 55, -19, 35, 0, 0),
  (-2, 5, -2, 1, -2, 1, -3, 1, 8, -2, 5, 0, 0),
  (-1, -9, 19, 1, 8, -17, 350, -619, 9, 91, -261, 180, 0),
  (-1, 1, 2, 1, -1, -1, 9, -20, 8, 1, -4, 6, 0),
  (-1, 3, -1, 1, -2, 1, -2, 1, 5, -1, 3, 0, 0),
  (-1, 5, -5, 1, -4, 4, -28, 41, 15, -11, 27, -12, 0),
  (0, -1, 2, 1, 0, -1, 3, -5, 0, 2, -3, 2, 0),
  (0, -1, 2, 1, 1, -3, 7, -12, 0, 3, -6, 4, 0),
  (0, -1, 2, 1, 2, -5, 11, -19, 0, 4, -9, 6, 0),
  (0, -1, 2, 1, 3, -7, 15, -26, 0, 5, -12, 8, 0),
  (0, -1, 2, 1, 4, -9, 19, -33, 0, 6, -15, 10, 0),
  (0, -1, 2, 1, 5, -11, 23, -40, 0, 7, -18, 12, 0),
  (0, -1, 2, 1, 6, -13, 27, -47, 0, 8, -21, 14, 0),
  (0, -1, 2, 1, 7, -15, 31, -54, 0, 9, -24, 16, 0),
  (0, -1, 2, 1, 8, -17, 35, -61, 0, 10, -27, 18, 0),
  (0, 0, 1, 1, -1, -1, 3, -6, 2, 1, -2, 2, 0),
  (0, 1, -1, 1, -4, 4, -7, 11, 3, -2, 6, -3, 0),
  (0, 1, -1, 1, -3, 3, -5, 8, 2, -1, 4, -2, 0),
  (0, 1, -1, 1, -2, 2, -3, 5, 1, 0, 2, -1, 0),
  (1, -4, 4, -1, 5, -5, 27, -38, -16, 13, -28, 12, 0),
  (1, -4, 4, 0, 1, -1, 6, -8, -4, 4, -7, 3, 0),
  (1, -3, 3, 0, 1, -1, 4, -5, -3, 3, -5, 2, 0),
  (1, -2, 1, -3, 7, -3, 3, 2, -12, 5, -8, 0, 0),
  (1, -2, 1, -2, 5, -2, 2, 2, -9, 4, -6, 0, 0),
  (1, -2, 1, -1, 3, -1, 1, 2, -6, 3, -4, 0, 0),
  (1, -2, 1, 0, 1, 0, 0, 2, -3, 2, -2, 0, 0),
  (1, -2, 2, 0, 1, -1, 2, -2, -2, 2, -3, 1, 0),
  (1, -1, -1, -1, 1, 2, -10, 23, -9, 1, 3, -6, 0),
  (1, -1, -1, 0, 0, 1, -4, 9, -3, 1, 1, -2, 0),
  (1, -1, 1, 0, 1, -1, 0, 1, -1, 1, -1, 0, 0),
  (1, 0, -1, 0, -1, 2, -4, 8, -1, 0, 2, -2, 0),
  (1, 1, -3, 0, -1, 2, -8, 15, -1, -1, 5, -4, 0),
  (1, 2, -5, 0, -1, 2, -12, 22, -1, -2, 8, -6, 0),
  (1, 3, -7, 0, -1, 2, -16, 29, -1, -3, 11, -8, 0),
  (1, 4, -9, 0, -1, 2, -20, 36, -1, -4, 14, -10, 0),
  (1, 5, -11, 0, -1, 2, -24, 43, -1, -5, 17, -12, 0),
  (1, 6, -13, 0, -1, 2, -28, 50, -1, -6, 20, -14, 0),
  (1, 7, -15, 0, -1, 2, -32, 57, -1, -7, 23, -16, 0),
  (1, 8, -17, -1, -9, 19, -351, 622, -10, -89, 260, -180, 0),
  (1, 8, -17, 0, -1, 2, -36, 64, -1, -8, 26, -18, 0),
  (2, -3, 1, -1, 2, 0, -1, 5, -5, 2, -2, -1, 0),
  (3, -5, 1, -1, 2, 0, -2, 9, -9, 3, -3, -2, 0),
  (4, -9, 4, -3, 7, -3, 15, 6, -56, 21, -36, 0, 0),
  (4, -7, 1, -1, 2, 0, -3, 13, -13, 4, -4, -3, 0),
  (5, -9, 1, -1, 2, 0, -4, 17, -17, 5, -5, -4, 0),
  (6, -11, 1, -7, 13, -1, -25, 116, -126, 31, -36, -30, 0),
  (6, -11, 1, -1, 2, 0, -5, 21, -21, 6, -6, -5, 0),
  (-3, 6, -1, 2, -4, 1, 1, -14, 22, -5, 8, 4, 0),
  (0, -5, 9, 0, 4, -7, 71, -122, -4, 21, -56, 36, 0),
  (0, -1, 2, 0, 1, -1, 3, -5, 0, 2, -3, 2, 0),
  (0, -1, 2, 0, 2, -3, 7, -12, 0, 3, -6, 4, 0),
  (0, -1, 2, 0, 3, -5, 11, -19, 0, 4, -9, 6, 0),
  (0, -1, 2, 0, 4, -7, 15, -26, 0, 5, -12, 8, 0),
  (0, 0, 1, 1, -2, 1, 1, -2, 1, 1, -1, 1, 0),
  (0, 1, -1, 0, -1, 2, -3, 5, 1, 0, 2, -1, 0),
  (0, 2, -3, 0, -1, 2, -7, 12, 1, -1, 5, -3, 0),
  (0, 3, -5, 0, -1, 2, -11, 19, 1, -2, 8, -5, 0),
  (0, 4, -7, 0, -5, 9, -71, 122, 5, -19, 55, -35, 0),
  (0, 4, -7, 0, -1, 2, -15, 26, 1, -3, 11, -7, 0),
  (1, -2, 1, -1, 2, 0, 0, 2, -3, 2, -2, 0, 0),
  (2, -4, 1, -3, 6, -1, -1, 14, -21, 7, -9, -3, 0),
  (2, -4, 1, -1, 2, 0, -1, 6, -7, 3, -3, -1, 0),
  (-3, 6, -1, 2, -4, 1, 0, -7, 13, -3, 5, 2, 0),
  (-2, 3, 1, 1, -2, 1, -1, 1, 2, 0, 1, 0, 0),
  (-1, -1, 5, 1, 0, -3, 21, -41, 8, 4, -13, 12, 0),
  (-1, 1, 2, 1, -2, 1, -1, 1, 2, 0, 1, 0, 0),
  (0, -1, 2, 1, -1, -1, 3, -6, 2, 1, -2, 2, 0),
  (0, -1, 2, 1, 0, -3, 7, -13, 2, 2, -5, 4, 0),
  (1, -2, 1, -1, 3, -2, 0, 1, -1, 1, -1, 0, 0),
  (1, -2, 1, 0, 1, -1, 0, 1, -1, 1, -1, 0, 0),
  (1, -1, -1, 0, -1, 2, -4, 8, -1, 0, 2, -2, 0),
  (1, 0, -3, -1, -1, 5, -22, 43, -7, -3, 13, -12, 0),
  (1, 0, -3, 0, -1, 2, -8, 15, -1, -1, 5, -4, 0),
  (2, -4, 1, -3, 6, -1, -1, 9, -12, 4, -5, -2, 0),
  (2, -4, 1, -1, 2, 0, -1, 5, -5, 2, -2, -1, 0)]

set_option maxRecDepth 8192
set_option maxHeartbeats 16000000 in
theorem terminalPairs (d : Record) (h : d ∈ records) : restrictPair d := by
  simp only [records, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact case0
  · exact case1
  · exact case2
  · exact case3
  · exact case4
  · exact case5
  · exact case6
  · exact case7
  · exact case8
  · exact case9
  · exact case10
  · exact case11
  · exact case12
  · exact case13
  · exact case14
  · exact case15
  · exact case16
  · exact case17
  · exact case18
  · exact case19
  · exact case20
  · exact case21
  · exact case22
  · exact case23
  · exact case24
  · exact case25
  · exact case26
  · exact case27
  · exact case28
  · exact case29
  · exact case30
  · exact case31
  · exact case32
  · exact case33
  · exact case34
  · exact case35
  · exact case36
  · exact case37
  · exact case38
  · exact case39
  · exact case40
  · exact case41
  · exact case42
  · exact case43
  · exact case44
  · exact case45
  · exact case46
  · exact case47
  · exact case48
  · exact case49
  · exact case50
  · exact case51
  · exact case52
  · exact case53
  · exact case54
  · exact case55
  · exact case56
  · exact case57
  · exact case58
  · exact case59
  · exact case60
  · exact case61
  · exact case62
  · exact case63
  · exact case64
  · exact case65
  · exact case66
  · exact case67
  · exact case68
  · exact case69
  · exact case70
  · exact case71
  · exact case72
  · exact case73
  · exact case74
  · exact case75
  · exact case76
  · exact case77
  · exact case78
  · exact case79
  · exact case80
  · exact case81
  · exact case82
  · exact case83
  · exact case84
  · exact case85
  · exact case86
  · exact case87
  · exact case88
  · exact case89
  · exact case90
  · exact case91
  · exact case92
  · exact case93
  · exact case94
  · exact case95
  · exact case96
  · exact case97
  · exact case98
  · exact case99
  · exact case100
  · exact case101
  · exact case102
  · exact case103
  · exact case104
  · exact case105
  · exact case106
  · exact case107
  · exact case108
  · exact case109
  · exact case110
  · exact case111
  · exact case112
  · exact case113
  · exact case114
  · exact case115
  · exact case116
  · exact case117
  · exact case118
  · exact case119
  · exact case120
  · exact case121
  · exact case122
  · exact case123
  · exact case124
  · exact case125
  · exact case126
  · exact case127
  · exact case128
  · exact case129
  · exact case130
  · exact case131
  · exact case132
  · exact case133
  · exact case134
  · exact case135
  · exact case136
  · exact case137
  · exact case138
  · exact case139
  · exact case140
  · exact case141
  · exact case142
  · exact case143
  · exact case144
  · exact case145
  · exact case146
  · exact case147
  · exact case148
  · exact case149
  · exact case150
  · exact case151
  · exact case152
  · exact case153
  · exact case154
  · exact case155
  · exact case156
  · exact case157

end Letac.Third
#print axioms Letac.Third.terminalPairs

namespace Letac.Price
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
abbrev Row := ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ

def first : Row := (0,1,0,0,1,0,0,0,0,0,0,0)

def cost0 (row : Row) : ℤ :=
  let (a,b,c,d,e,f,g,h,i,j,m,n) := row
  a*(-2751+(2751)*a+(2684)*b+(576)*c+(1548)*d+(2684)*e+(3006)*f+(4586)*g+(7088)*h+(576)*i+(188)*j+(4658)*m+(4270)*n) +
    b*(-1503+(1503)*b+(504)*c+(3006)*d+(-2630)*e+(504)*f+(4198)*g+(5722)*h+(-2684)*i+(-3006)*j+(932)*m+(-120)*n) +
    c*(-3205+(3205)*c+(6022)*d+(-1360)*e+(-2818)*f+(1120)*g+(-2518)*h+(2242)*i+(-504)*j+(-6022)*m+(-7158)*n) +
    d*(-4419+(5555)*d+(-5180)*e+(-5192)*f+(-188)*g+(-5192)*h+(-600)*i+(-3826)*j+(-6842)*m+(-13066)*n) +
    e*(-3544+(3544)*e+(4586)*f+(-2818)*g+(-5192)*h+(4270)*i+(3882)*j+(-188)*n) +
    f*(-884+(3702)*f+(-1452)*g+(-188)*h+(-3006)*i+(-504)*j+(4254)*m+(5192)*n) +
    g*(123+(2695)*g+(5004)*h+(-4586)*i+(-7016)*j+(16)*m+(188)*n) +
    h*(2596+(5098)*h+(-7908)*i+(-7678)*j+(4286)*m+(5380)*n) +
    i*(-2329+(2329)*i+(-188)*j+(-4270)*m+(-4458)*n) +
    j*(60+(2946)*j+(-932)*m+(940)*n) +
    m*(1796+(4226)*m+(9114)*n) +
    n*(4261+(8805)*n)

def rows0 : List Row := [
  (0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 1, 0),
  (0, 0, 0, 0, 0, 0, 0, 2, 2, 1, 0, 0),
  (0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0),
  (0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0),
  (0, 0, 0, 0, 0, 0, 2, 0, 0, 1, 0, 0),
  (0, 0, 0, 0, 0, 1, 0, 1, 2, 0, 0, 0),
  (0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0),
  (0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0),
  (0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0),
  (0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 2, 0),
  (0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 1, 0),
  (0, 0, 0, 1, 0, 0, 0, 1, 2, 0, 0, 1),
  (0, 0, 0, 1, 0, 0, 0, 2, 1, 2, 0, 0),
  (0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 1, 0),
  (0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1),
  (0, 0, 0, 1, 0, 0, 1, 1, 0, 2, 0, 0),
  (0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0),
  (0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0),
  (0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0),
  (0, 0, 0, 1, 0, 2, 0, 0, 1, 0, 0, 0),
  (0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0),
  (0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0),
  (0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0),
  (0, 0, 0, 2, 0, 0, 0, 0, 0, 1, 2, 0),
  (0, 0, 0, 2, 0, 0, 0, 0, 1, 0, 1, 1),
  (0, 0, 0, 2, 0, 0, 0, 1, 0, 2, 1, 0),
  (0, 0, 0, 2, 0, 0, 0, 1, 1, 1, 0, 1),
  (0, 0, 0, 2, 0, 0, 0, 2, 0, 3, 0, 0),
  (0, 0, 0, 2, 0, 0, 1, 0, 0, 1, 0, 1),
  (0, 0, 0, 2, 0, 1, 0, 0, 0, 1, 1, 0),
  (0, 0, 0, 2, 0, 1, 0, 0, 1, 0, 0, 1),
  (0, 0, 0, 2, 0, 1, 0, 1, 0, 2, 0, 0),
  (0, 0, 0, 2, 0, 2, 0, 0, 0, 1, 0, 0),
  (0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 1),
  (0, 0, 0, 3, 0, 0, 0, 0, 0, 1, 1, 1),
  (0, 0, 0, 3, 0, 0, 0, 0, 1, 0, 0, 2),
  (0, 0, 0, 3, 0, 0, 0, 1, 0, 2, 0, 1),
  (0, 0, 0, 3, 0, 1, 0, 0, 0, 1, 0, 1),
  (0, 0, 0, 4, 0, 0, 0, 0, 0, 1, 0, 2),
  (0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0),
  (0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0),
  (0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0),
  (0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1),
  (0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0),
  (0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0),
  (0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0),
  (0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0),
  (0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0),
  (0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0),
  (0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1),
  (0, 1, 0, 1, 0, 0, 0, 1, 0, 2, 0, 0),
  (0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0),
  (0, 1, 0, 2, 0, 0, 0, 0, 0, 1, 0, 1),
  (0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0),
  (1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0)]

theorem negative0 : cost0 first < 0 := by decide

private theorem tested0 : rows0.all (fun r => decide (cost0 r ≤ 0)) = true := by decide

theorem allRows0 (r : Row) (hr : r ∈ rows0) : cost0 r ≤ 0 := by
  have t := List.all_eq_true.mp tested0 r hr
  exact of_decide_eq_true t

def cost1 (row : Row) : ℤ :=
  let (a,b,c,d,e,f,g,h,i,j,m,n) := row
  a*(-1898+(1898)*a+(2764)*b+(778)*c+(644)*d+(2298)*e+(2228)*f+(6)*g+(580)*h+(1584)*i+(1584)*j+(48)*m+(48)*n) +
    b*(-1382+(1382)*b+(536)*c+(644)*d+(-2212)*e+(-1180)*f+(-778)*g+(-644)*h+(294)*i+(536)*j+(294)*m) +
    c*(-381+(397)*c+(16)*d+(-2056)*e+(-2228)*f+(220)*g+(-596)*h+(-472)*i+(-644)*j+(172)*m+(-644)*n) +
    d*(-314+(330)*d+(-4644)*e+(-4644)*f+(-632)*g+(548)*h+(-4752)*i+(-4752)*j+(-128)*m+(-128)*n) +
    e*(-1181+(1277)*e+(-714)*f+(-2420)*g+(-3724)*h+(1392)*i+(-1440)*m+(-5040)*n) +
    f*(1106+(1106)*f+(472)*g+(-108)*h+(-70)*i+(-294)*j+(-172)*m+(-536)*n) +
    g*(1052+(1272)*g+(3820)*h+(-644)*i+(472)*j+(816)*m+(-644)*n) +
    h*(2274+(8006)*h+(-4240)*i+(4368)*m+(15024)*n) +
    i*(-768+(864)*i+(-5136)*n) +
    j*(-147+(389)*j+(-172)*m) +
    m*(236+(408)*m) +
    n*(2312+(7640)*n)

def rows1 : List Row := [
  (0, 0, 0, 0, 1, 0, 0, 0, 7, 0, 0, 2),
  (0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0),
  (0, 0, 0, 0, 1, 1, 0, 0, 3, 0, 0, 1),
  (0, 0, 0, 1, 0, 0, 0, 0, 15, 0, 0, 4),
  (0, 0, 0, 1, 0, 0, 1, 0, 8, 0, 0, 2),
  (0, 0, 0, 1, 0, 0, 2, 0, 1, 0, 0, 0),
  (0, 0, 0, 1, 0, 1, 0, 0, 11, 0, 0, 3),
  (0, 0, 0, 1, 0, 1, 1, 0, 4, 0, 0, 1),
  (0, 0, 0, 1, 0, 2, 0, 0, 7, 0, 0, 2),
  (0, 0, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0),
  (0, 0, 0, 1, 0, 3, 0, 0, 3, 0, 0, 1),
  (0, 0, 0, 1, 1, 0, 0, 0, 5, 0, 1, 1),
  (0, 0, 0, 1, 1, 0, 0, 1, 5, 0, 0, 1),
  (0, 0, 0, 1, 1, 1, 0, 0, 1, 0, 1, 0),
  (0, 0, 0, 1, 1, 1, 0, 1, 1, 0, 0, 0),
  (0, 0, 0, 2, 0, 0, 0, 0, 13, 0, 1, 3),
  (0, 0, 0, 2, 0, 0, 0, 1, 13, 0, 0, 3),
  (0, 0, 0, 2, 0, 0, 1, 0, 6, 0, 1, 1),
  (0, 0, 0, 2, 0, 0, 1, 1, 6, 0, 0, 1),
  (0, 0, 0, 2, 0, 1, 0, 0, 9, 0, 1, 2),
  (0, 0, 0, 2, 0, 1, 0, 1, 9, 0, 0, 2),
  (0, 0, 0, 2, 0, 1, 1, 0, 2, 0, 1, 0),
  (0, 0, 0, 2, 0, 1, 1, 1, 2, 0, 0, 0),
  (0, 0, 0, 2, 0, 2, 0, 0, 5, 0, 1, 1),
  (0, 0, 0, 2, 0, 2, 0, 1, 5, 0, 0, 1),
  (0, 0, 0, 2, 0, 3, 0, 0, 1, 0, 1, 0),
  (0, 0, 0, 2, 0, 3, 0, 1, 1, 0, 0, 0),
  (0, 0, 0, 2, 1, 0, 0, 0, 3, 0, 2, 0),
  (0, 0, 0, 2, 1, 0, 0, 0, 4, 1, 0, 1),
  (0, 0, 0, 2, 1, 0, 0, 1, 3, 0, 1, 0),
  (0, 0, 0, 2, 1, 0, 0, 2, 3, 0, 0, 0),
  (0, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 0),
  (0, 0, 0, 3, 0, 0, 0, 0, 11, 0, 2, 2),
  (0, 0, 0, 3, 0, 0, 0, 0, 12, 1, 0, 3),
  (0, 0, 0, 3, 0, 0, 0, 1, 11, 0, 1, 2),
  (0, 0, 0, 3, 0, 0, 0, 2, 11, 0, 0, 2),
  (0, 0, 0, 3, 0, 0, 1, 0, 4, 0, 2, 0),
  (0, 0, 0, 3, 0, 0, 1, 0, 5, 1, 0, 1),
  (0, 0, 0, 3, 0, 0, 1, 1, 4, 0, 1, 0),
  (0, 0, 0, 3, 0, 0, 1, 2, 4, 0, 0, 0),
  (0, 0, 0, 3, 0, 1, 0, 0, 7, 0, 2, 1),
  (0, 0, 0, 3, 0, 1, 0, 0, 8, 1, 0, 2),
  (0, 0, 0, 3, 0, 1, 0, 1, 7, 0, 1, 1),
  (0, 0, 0, 3, 0, 1, 0, 2, 7, 0, 0, 1),
  (0, 0, 0, 3, 0, 1, 1, 0, 1, 1, 0, 0),
  (0, 0, 0, 3, 0, 2, 0, 0, 3, 0, 2, 0),
  (0, 0, 0, 3, 0, 2, 0, 0, 4, 1, 0, 1),
  (0, 0, 0, 3, 0, 2, 0, 1, 3, 0, 1, 0),
  (0, 0, 0, 3, 0, 2, 0, 2, 3, 0, 0, 0),
  (0, 0, 0, 3, 0, 3, 0, 0, 0, 1, 0, 0),
  (0, 0, 0, 3, 1, 0, 0, 0, 2, 1, 1, 0),
  (0, 0, 0, 3, 1, 0, 0, 1, 2, 1, 0, 0),
  (0, 0, 0, 4, 0, 0, 0, 0, 9, 0, 3, 1),
  (0, 0, 0, 4, 0, 0, 0, 0, 10, 1, 1, 2),
  (0, 0, 0, 4, 0, 0, 0, 1, 9, 0, 2, 1),
  (0, 0, 0, 4, 0, 0, 0, 1, 10, 1, 0, 2),
  (0, 0, 0, 4, 0, 0, 0, 2, 9, 0, 1, 1),
  (0, 0, 0, 4, 0, 0, 0, 3, 9, 0, 0, 1),
  (0, 0, 0, 4, 0, 0, 1, 0, 3, 1, 1, 0),
  (0, 0, 0, 4, 0, 0, 1, 1, 3, 1, 0, 0),
  (0, 0, 0, 4, 0, 1, 0, 0, 5, 0, 3, 0),
  (0, 0, 0, 4, 0, 1, 0, 0, 6, 1, 1, 1),
  (0, 0, 0, 4, 0, 1, 0, 1, 5, 0, 2, 0),
  (0, 0, 0, 4, 0, 1, 0, 1, 6, 1, 0, 1),
  (0, 0, 0, 4, 0, 1, 0, 2, 5, 0, 1, 0),
  (0, 0, 0, 4, 0, 1, 0, 3, 5, 0, 0, 0),
  (0, 0, 0, 4, 0, 2, 0, 0, 2, 1, 1, 0),
  (0, 0, 0, 4, 0, 2, 0, 1, 2, 1, 0, 0),
  (0, 0, 0, 4, 1, 0, 0, 0, 1, 2, 0, 0),
  (0, 0, 0, 5, 0, 0, 0, 0, 7, 0, 4, 0),
  (0, 0, 0, 5, 0, 0, 0, 0, 8, 1, 2, 1),
  (0, 0, 0, 5, 0, 0, 0, 0, 9, 2, 0, 2),
  (0, 0, 0, 5, 0, 0, 0, 1, 7, 0, 3, 0),
  (0, 0, 0, 5, 0, 0, 0, 1, 8, 1, 1, 1),
  (0, 0, 0, 5, 0, 0, 0, 2, 7, 0, 2, 0),
  (0, 0, 0, 5, 0, 0, 0, 2, 8, 1, 0, 1),
  (0, 0, 0, 5, 0, 0, 0, 3, 7, 0, 1, 0),
  (0, 0, 0, 5, 0, 0, 0, 4, 7, 0, 0, 0),
  (0, 0, 0, 5, 0, 0, 1, 0, 2, 2, 0, 0),
  (0, 0, 0, 5, 0, 1, 0, 0, 4, 1, 2, 0),
  (0, 0, 0, 5, 0, 1, 0, 0, 5, 2, 0, 1),
  (0, 0, 0, 5, 0, 1, 0, 1, 4, 1, 1, 0),
  (0, 0, 0, 5, 0, 1, 0, 2, 4, 1, 0, 0),
  (0, 0, 0, 5, 0, 2, 0, 0, 1, 2, 0, 0),
  (0, 0, 0, 6, 0, 0, 0, 0, 6, 1, 3, 0),
  (0, 0, 0, 6, 0, 0, 0, 0, 7, 2, 1, 1),
  (0, 0, 0, 6, 0, 0, 0, 1, 6, 1, 2, 0),
  (0, 0, 0, 6, 0, 0, 0, 1, 7, 2, 0, 1),
  (0, 0, 0, 6, 0, 0, 0, 2, 6, 1, 1, 0),
  (0, 0, 0, 6, 0, 0, 0, 3, 6, 1, 0, 0),
  (0, 0, 0, 6, 0, 1, 0, 0, 3, 2, 1, 0),
  (0, 0, 0, 6, 0, 1, 0, 1, 3, 2, 0, 0),
  (0, 0, 0, 7, 0, 0, 0, 0, 5, 2, 2, 0),
  (0, 0, 0, 7, 0, 0, 0, 0, 6, 3, 0, 1),
  (0, 0, 0, 7, 0, 0, 0, 1, 5, 2, 1, 0),
  (0, 0, 0, 7, 0, 0, 0, 2, 5, 2, 0, 0),
  (0, 0, 0, 7, 0, 1, 0, 0, 2, 3, 0, 0),
  (0, 0, 0, 8, 0, 0, 0, 0, 4, 3, 1, 0),
  (0, 0, 0, 8, 0, 0, 0, 1, 4, 3, 0, 0),
  (0, 0, 0, 9, 0, 0, 0, 0, 3, 4, 0, 0),
  (0, 0, 1, 0, 0, 0, 0, 0, 4, 0, 0, 1),
  (0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0),
  (0, 0, 1, 1, 0, 0, 0, 0, 2, 0, 1, 0),
  (0, 0, 1, 1, 0, 0, 0, 1, 2, 0, 0, 0),
  (0, 0, 1, 2, 0, 0, 0, 0, 1, 1, 0, 0),
  (0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0),
  (0, 1, 0, 1, 0, 0, 0, 0, 8, 0, 0, 2),
  (0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0),
  (0, 1, 0, 1, 0, 1, 0, 0, 4, 0, 0, 1),
  (0, 1, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0),
  (0, 1, 0, 2, 0, 0, 0, 0, 6, 0, 1, 1),
  (0, 1, 0, 2, 0, 0, 0, 1, 6, 0, 0, 1),
  (0, 1, 0, 2, 0, 1, 0, 0, 2, 0, 1, 0),
  (0, 1, 0, 2, 0, 1, 0, 1, 2, 0, 0, 0),
  (0, 1, 0, 3, 0, 0, 0, 0, 4, 0, 2, 0),
  (0, 1, 0, 3, 0, 0, 0, 0, 5, 1, 0, 1),
  (0, 1, 0, 3, 0, 0, 0, 1, 4, 0, 1, 0),
  (0, 1, 0, 3, 0, 0, 0, 2, 4, 0, 0, 0),
  (0, 1, 0, 3, 0, 1, 0, 0, 1, 1, 0, 0),
  (0, 1, 0, 4, 0, 0, 0, 0, 3, 1, 1, 0),
  (0, 1, 0, 4, 0, 0, 0, 1, 3, 1, 0, 0),
  (0, 1, 0, 5, 0, 0, 0, 0, 2, 2, 0, 0),
  (0, 2, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0),
  (1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0)]

theorem negative1 : cost1 first < 0 := by decide

private theorem tested1 : rows1.all (fun r => decide (cost1 r ≤ 0)) = true := by decide

theorem allRows1 (r : Row) (hr : r ∈ rows1) : cost1 r ≤ 0 := by
  have t := List.all_eq_true.mp tested1 r hr
  exact of_decide_eq_true t

end Letac.Price
#print axioms Letac.Price.negative0
#print axioms Letac.Price.allRows0
#print axioms Letac.Price.negative1
#print axioms Letac.Price.allRows1

namespace Letac.Position

theorem thirdBit (T t s : ℤ)
    (hT : 0 ≤ T ∧ T ≤ 2)
    (hs : 0 ≤ s ∧ s ≤ 1) (he : s=1-T+2*t)
    (trace : T=2 → t=0) (overfill : T=0 → t≠0) :
    T=1 ∧ t=0 ∧ s=0 := by omega

theorem forceNegative (z r s : ℤ) (hs : 0 ≤ s) (hr : 0 ≤ r)
    (eq : s+r*z+2=0) : z < 0 := by
  by_contra hn
  have hj : 0 ≤ z := by omega
  have hp := Int.mul_nonneg hr hj
  omega

theorem exceptionalDigit (z p q : ℤ) (hz : z < 0)
    (hp : 0 ≤ p) (hq : q ≤ 1) (eq : z+q=p) :
    z= -1 ∧ q=1 ∧ p=0 := by omega

theorem noNegative (z r s : ℤ) (hz : z < 0) (hr : 0 ≤ r)
    (hs : s=0) (eq : r*z+s=2) : False := by
  have e := Int.mul_nonneg hr (show 0 ≤ -z by omega)
  rw [Int.mul_neg] at e
  omega

end Letac.Position
#print axioms Letac.Position.thirdBit
#print axioms Letac.Position.forceNegative
#print axioms Letac.Position.exceptionalDigit
#print axioms Letac.Position.noNegative
