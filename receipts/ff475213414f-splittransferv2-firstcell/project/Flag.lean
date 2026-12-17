import Std
set_option autoImplicit false
namespace RepeatedFlag
universe u v w

/-- D and E are the errors for the repeated and simple characters.
The plane is the generalized eigenspace at one separating Frobenius.
The hypotheses on span and on E at F are ordinary linear algebra inputs. -/
theorem flag {X : Type u} {I : Type v} {K : Type w} [Zero X] [Zero K] [Add X]
    (mul : K → X → X) (D E : I → X → X) (F : I)
    (dz : ∀ i, D i 0 = 0)
    (mz : ∀ x, mul 0 x = 0)
    (lin : ∀ i a b x y, D i (mul a x + mul b y) = mul a (D i x) + mul b (D i y))
    (lzero : ∀ a b, mul a 0 + mul b 0 = 0)
    (P : X → Prop)
    (plane : ∀ x, P x ↔ D F (D F x) = 0)
    (inh : ∃ x, P x ∧ x ≠ 0)
    (span : ∀ x y, P x → P y → x ≠ 0 → (¬ ∃ a, y = mul a x) →
      ∀ z, P z → ∃ a b, z = mul a x + mul b y)
    (onto : ∀ x, P x → ∃ y, E F y = x)
    (prod : ∀ i j k x, D i (D j (E k x)) = 0) :
    (∀ i x, P (E i x)) ∧ ∃ x, P x ∧ x ≠ 0 ∧ (∀ i, D i x = 0) ∧
      (∀ j y, P y → ∃ a, D j y = mul a x) := by
  refine ⟨fun i x => (plane _).mpr (prod F F i x), ?_⟩
  have two (i j : I) (x : X) (hx : P x) : D i (D j x) = 0 := by
    obtain ⟨y, rfl⟩ := onto x hx
    exact prod i j F y
  have inside (j : I) (x : X) (hx : P x) : P (D j x) := by
    apply (plane _).mpr
    rw [two F j x hx, dz]
  by_cases h : ∃ i z, P z ∧ D i z ≠ 0
  · obtain ⟨i,z,hz,nz⟩ := h
    refine ⟨D i z,inside i z hz,nz,fun k => two k i z hz,?_⟩
    intro j y hy
    apply Classical.byContradiction
    intro hn
    obtain ⟨a,b,eq⟩ := span _ _ (inside i z hz) (inside j y hy) nz hn z hz
    apply nz
    calc
      D i z = D i (mul a (D i z) + mul b (D j y)) := congrArg (D i) eq
      _ = 0 := by rw [lin, two i i z hz, two i j y hy, lzero]
  · have all (i : I) (y : X) (hy : P y) : D i y = 0 := by
      apply Classical.byContradiction
      intro hn
      exact h ⟨i,y,hy,hn⟩
    obtain ⟨z,hz,nz⟩ := inh
    exact ⟨z,hz,nz,fun i => all i z hz,fun j y hy => ⟨0,(all j y hy).trans (mz z).symm⟩⟩
#print axioms flag
end RepeatedFlag
