import CubeSpectrum.Certificates

namespace CubeSpectrum
noncomputable section

def coordinate (r : ℝ) (b : Bool) := if b then r else -r

/-- Sum of coordinates and sum of products over unordered coordinate pairs. -/
def moments : List ℝ → ℝ × ℝ
  | [] => (0,0)
  | t :: ts =>
    let m := moments ts
    (t + m.1, t * m.1 + m.2)

def coordinates : (n : ℕ) → ℝ → Cube n → Cube n → List ℝ
  | 0, _, _, _ => []
  | n+1, r, (b,x), (c,y) =>
      (1-coordinate r b * coordinate r c) :: coordinates n r x y

def pairCount (a b p q : ℝ) :=
  p*(p-1)*a^2 + 2*p*q*a*b + q*(q-1)*b^2

lemma moments_formula (n) (r : ℝ) (x y : Cube n) :
    let j : ℝ := dist n x y
    let a := 1-r^2
    let b := 1+r^2
    let m := moments (coordinates n r x y)
    m.1 = (n-j)*a + j*b ∧ 2*m.2 = pairCount a b (n-j) j := by
  induction n with
  | zero => simp [coordinates, moments, dist, pairCount]
  | succ n ih =>
    obtain ⟨i,x⟩ := x
    obtain ⟨k,y⟩ := y
    obtain ⟨h1,h2⟩ := ih x y
    cases i <;> cases k <;> simp [coordinates, coordinate, moments, dist, pairCount] at * <;>
      constructor <;> rw [h1] <;> nlinarith only [h2]

lemma dist_le (n) (x y : Cube n) : dist n x y ≤ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨b,x⟩ := x
    obtain ⟨c,y⟩ := y
    have := ih x y
    cases b <;> cases c <;> simp [dist] <;> omega

lemma lookup (u : ℝ) (j : ℕ) (hj : j ≤ 8) :
    pairCount (1-u) (1+u) (8-j) j = 2*denom u j := by
  have : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 := by omega
  rcases this with h|h|h|h|h|h|h|h|h <;> subst j <;> norm_num [denom,pairCount] <;> ring

theorem coordinate_entry (r : ℝ) (x y : Cube 8) :
    1 / (moments (coordinates 8 r x y)).2 = kernel (r^2) (dist 8 x y) := by
  have h := (moments_formula 8 r x y).2
  norm_num only [Nat.cast_ofNat] at h
  rw [lookup _ _ (dist_le ..)] at h
  unfold kernel
  congr 1
  linarith

end
end CubeSpectrum
