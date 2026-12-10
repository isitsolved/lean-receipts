import HeZhangSphere.Branch411NineStartRim

namespace HeZhang.FacialMap.Sphere.Branch411
open Branch600

/-- A cyclically colored permutation of order nine has at most three
vertices of each color. The successor preserves incidence and advances
by one fixed nonzero color step. -/
theorem nine_color_fiber {V : Type} [Fintype V] (nine : Fintype.card V = 9)
    (next : V ≃ V) (c : V → ZMod 3) {d : ZMod 3} (nz : d ≠ 0)
    (step : ∀ v, c (next v) = c v + d) (i : ZMod 3) :
    Fintype.card {v : V // c v = i} ≤ 3 := by
  classical
  let W := {v : V // c v = i}
  let f (p : W × Fin 3) : V :=
    if p.2 = 0 then p.1.val else if p.2 = 1 then next p.1.val else next (next p.1.val)
  have colored : ∀ d i : ZMod 3, d ≠ 0 → i ≠ i+d ∧ i ≠ i+d+d ∧ i+d ≠ i+d+d := by decide
  obtain ⟨n01,n02,n12⟩ := colored d i nz
  have injective : Function.Injective f := by
    rintro ⟨x,a⟩ ⟨y,b⟩ eq
    have xc : c x.val = i := x.property
    have yc : c y.val = i := y.property
    have color := congrArg c eq
    have index : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
    have n10 : (1 : Fin 3) ≠ 0 := by decide
    have n20 : (2 : Fin 3) ≠ 0 := by decide
    have n21 : (2 : Fin 3) ≠ 1 := by decide
    rcases index a with rfl|rfl|rfl <;> rcases index b with rfl|rfl|rfl
    all_goals simp only [f, Prod.fst, Prod.snd, n10, n20, n21, if_true, if_false, step, xc, yc] at eq color
    all_goals first
      | exact Prod.ext (Subtype.ext eq) rfl
      | exact Prod.ext (Subtype.ext (next.injective eq)) rfl
      | exact Prod.ext (Subtype.ext (next.injective (next.injective eq))) rfl
      | exact False.elim (n01 color)
      | exact False.elim (n01 color.symm)
      | exact False.elim (n02 color)
      | exact False.elim (n02 color.symm)
      | exact False.elim (n12 color)
      | exact False.elim (n12 color.symm)
  have cap := Fintype.card_le_of_injective f injective
  rw [Fintype.card_prod,Fintype.card_fin,nine] at cap
  change Fintype.card W ≤ 3
  omega

/-- Two non-triangular sections with the same color on a nine-edge
directed rim must be joined by a three-edge arc in one direction. -/
theorem nine_three_edge_arc {V : Type} [Fintype V] (nine : Fintype.card V = 9)
    (next : V ≃ V) (c : V → ZMod 3) {d : ZMod 3} (nz : d ≠ 0)
    (step : ∀ v, c (next v) = c v + d) {a b : V} (ab : a ≠ b) (same : c a = c b)
    (longA : next (next (next a)) ≠ a) (longB : next (next (next b)) ≠ b) :
    next (next (next a)) = b ∨ next (next (next b)) = a := by
  classical
  let Q (v : V) := next (next (next v))
  have cm (v : V) : c (Q v) = c v := by
    have fold : ∀ x d : ZMod 3, x+d+d+d = x := by decide
    simp only [Q,step,fold]
  have cap := nine_color_fiber nine next c nz step (c a)
  apply Classical.byContradiction
  intro miss
  let W := {v : V // c v = c a}
  let a' : W := ⟨a,rfl⟩
  let b' : W := ⟨b,same.symm⟩
  let u : W := ⟨Q a,cm a⟩
  let v : W := ⟨Q b,(cm b).trans same.symm⟩
  have au : a' ≠ u := fun h => longA (congrArg Subtype.val h).symm
  have av : a' ≠ v := fun h => miss (Or.inr (congrArg Subtype.val h).symm)
  have bu : b' ≠ u := fun h => miss (Or.inl (congrArg Subtype.val h).symm)
  have bv : b' ≠ v := fun h => longB (congrArg Subtype.val h).symm
  have ab' : a' ≠ b' := fun h => ab (congrArg Subtype.val h)
  have uv : u ≠ v := fun h => ab (next.injective (next.injective (next.injective (congrArg Subtype.val h))))
  have all : ({a',b',u,v} : Finset W).card = 4 := by simp [ab',au,av,bu,bv,uv]
  have le := Finset.card_le_univ ({a',b',u,v} : Finset W)
  rw [all] at le
  change Fintype.card W ≤ 3 at cap
  omega

end HeZhang.FacialMap.Sphere.Branch411
#print axioms HeZhang.FacialMap.Sphere.Branch411.nine_three_edge_arc
