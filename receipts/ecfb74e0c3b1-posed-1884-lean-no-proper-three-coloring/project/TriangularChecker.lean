import Mathlib.Tactic

/-! A reflected checker for three-color certificates in a finite triangular lattice.
    Coordinates use a unit basis at angle π/3. The positive quadratic form below
    is exactly the squared Euclidean length in that basis. -/
namespace TriangularRamsey

abbrev Point := ℕ × ℕ

def grid (n : ℕ) (p : Point) : Prop := p.1+p.2 < n

def squaredDistance (p q : Point) : ℤ :=
  let x : ℤ := (p.1 : ℤ) - q.1
  let y : ℤ := (p.2 : ℤ) - q.2
  x*x+x*y+y*y

def equilateral (p q r : Point) : Prop :=
  0 < squaredDistance p q ∧ squaredDistance p q = squaredDistance p r ∧
    squaredDistance p q = squaredDistance q r

/-- Three vertices in the patch and the equations for a genuine equilateral triangle. -/
def target (p q r : Point) : Prop :=
  grid 9 p ∧ grid 9 q ∧ grid 9 r ∧ equilateral p q r

instance (p q r : Point) : Decidable (target p q r) := by
  unfold target grid equilateral; infer_instance

def decode (i : ℕ) : Point := (i / 9, i % 9)

/-- Leaves record the color and three positions. A branch tests a point's color. -/
inductive Certificate where
  | leaf (c i j k : ℕ)
  | branch (i : ℕ) (red green blue : Certificate)

/-- Three bitmasks represent positions already assigned to each color. -/
def Certificate.check : Certificate → ℕ → ℕ → ℕ → Bool
  | .leaf c i j k, red, green, blue =>
    let mask := if c = 0 then red else if c = 1 then green else blue
    mask.testBit i && mask.testBit j && mask.testBit k &&
      decide (target (decode i) (decode j) (decode k))
  | .branch i t₀ t₁ t₂, red, green, blue =>
    t₀.check (red ||| 2^i) green blue && t₁.check red (green ||| 2^i) blue &&
      t₂.check red green (blue ||| 2^i)

def extendsColor (f : Point → Fin 3) (mask : ℕ) (c : Fin 3) : Prop :=
  ∀ i, mask.testBit i = true → f (decode i) = c

private theorem extend {f : Point → Fin 3} {m i : ℕ} {c : Fin 3}
    (h : extendsColor f m c) (hi : f (decode i) = c) : extendsColor f (m ||| 2^i) c := by
  intro j hj
  simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at hj
  rcases hj with h'|rfl
  · exact h j h'
  · exact hi

def monochrome (f : Point → Fin 3) : Prop :=
  ∃ p q r, target p q r ∧ f p = f q ∧ f p = f r

theorem Certificate.sound (t : Certificate) {r g b : ℕ} (f : Point → Fin 3)
    (hr : extendsColor f r 0) (hg : extendsColor f g 1) (hb : extendsColor f b 2)
    (ok : t.check r g b = true) : monochrome f := by
  induction t generalizing r g b with
  | leaf c i j k =>
    simp only [Certificate.check, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨hi,hj⟩,hk⟩,ht⟩ := ok
    refine ⟨decode i,decode j,decode k,ht,?_⟩
    by_cases h₀ : c=0
    · simp only [h₀,if_true] at hi hj hk
      exact ⟨(hr i hi).trans (hr j hj).symm,(hr i hi).trans (hr k hk).symm⟩
    by_cases h₁ : c=1
    · simp only [if_neg h₀,if_pos h₁] at hi hj hk
      exact ⟨(hg i hi).trans (hg j hj).symm,(hg i hi).trans (hg k hk).symm⟩
    · simp only [if_neg h₀,if_neg h₁] at hi hj hk
      exact ⟨(hb i hi).trans (hb j hj).symm,(hb i hi).trans (hb k hk).symm⟩
  | branch i t₀ t₁ t₂ ih₀ ih₁ ih₂ =>
    simp only [Certificate.check,Bool.and_eq_true] at ok
    have hc : f (decode i) = 0 ∨ f (decode i) = 1 ∨ f (decode i) = 2 := by
      generalize f (decode i) = v; fin_cases v <;> decide
    rcases hc with h|h|h
    · exact ih₀ (extend hr h) hg hb ok.1.1
    · exact ih₁ hr (extend hg h) hb ok.1.2
    · exact ih₂ hr hg (extend hb h) ok.2

end TriangularRamsey
