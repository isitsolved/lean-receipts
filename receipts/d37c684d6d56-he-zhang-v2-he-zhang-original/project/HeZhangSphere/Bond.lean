import HeZhangSphere.Exact

namespace HeZhang.FacialMap.Sphere
variable {n : Nat} {G : Map n}

def Adjacent (f g : Face G) : Prop :=
  ∃ d : Dart G, faceOf G d = f ∧ faceOf G (reverseDart G d) = g

theorem adjacent_symm {f g : Face G} (h : Adjacent f g) : Adjacent g f := by
  obtain ⟨d,rfl,rfl⟩ := h
  exact ⟨reverseDart G d,rfl,rfl⟩

/-- A walk entirely in a specified dual vertex set. -/
inductive Inside (U : Face G → Prop) (start : Face G) : Face G → Prop
| nil : U start → Inside U start start
| snoc : Inside U start f → Adjacent f g → U g → Inside U start g

namespace Inside
theorem last {U : Face G → Prop} {x y} (p : Inside U x y) : U y := by cases p <;> assumption

theorem first {U : Face G → Prop} {x y} (p : Inside U x y) : U x := by
  induction p <;> assumption

theorem trans {U : Face G → Prop} {x y z} (p : Inside U x y) (q : Inside U y z) :
    Inside U x z := by
  induction q with
  | nil => exact p
  | snoc _ adj mem ih => exact ih.snoc adj mem

theorem reverse {U : Face G → Prop} {x y} (p : Inside U x y) : Inside U y x := by
  induction p with
  | nil mem => exact .nil mem
  | snoc prev adj mem ih => exact ((Inside.nil mem).snoc (adjacent_symm adj) prev.last).trans ih

theorem mono {U W : Face G → Prop} {x y} (p : Inside U x y) (h : ∀ z, U z → W z) :
    Inside W x y := by
  induction p with
  | nil mem => exact .nil (h _ mem)
  | snoc _ adj mem ih => exact ih.snoc adj (h _ mem)
end Inside

def ConnectedSide (U : Face G → Prop) := ∀ x, U x → ∀ y, U y → Inside U x y

theorem all_reachable (x y : Face G) : Inside (fun _ => True) x y := by
  let p (f : Face G) := Inside (fun _ => True) x f
  have opposite (f g : Face G) (h : Adjacent f g) : p f = p g :=
    propext ⟨fun a => a.snoc h trivial, fun b => b.snoc (adjacent_symm h) trivial⟩
  have eq := dual_connected G p (fun e => opposite _ _ ⟨e.val,rfl,rfl⟩) x y
  exact Eq.mp eq (Inside.nil trivial : p x)

private theorem component_connected {U : Face G → Prop} (x : Face G) :
    ConnectedSide (Inside U x) := by
  have lift {y} (p : Inside U x y) : Inside (Inside U x) x y := by
    induction p with
    | nil mem => exact .nil (.nil mem)
    | snoc prev adj mem ih => exact ih.snoc adj (prev.snoc adj mem)
  exact fun _ px _ py => (lift px).reverse.trans (lift py)

/-- A nontrivial cut contains a bond with the same direction on all its
remaining crossing edges. First take one component of the true side, then
one component of its complement. -/
theorem bond_inside (s : Face G → Bool) (yes : ∃ f, s f = true) (no : ∃ f, s f = false) :
    ∃ t : Face G → Bool, (∃ f, t f = true) ∧ (∃ f, t f = false) ∧
    ConnectedSide (fun f => t f = true) ∧ ConnectedSide (fun f => t f = false) ∧
    ∀ f g, Adjacent f g → t f = true → t g = false → s f = true ∧ s g = false := by
  classical
  obtain ⟨x,hx⟩ := yes
  obtain ⟨y,hy⟩ := no
  let A := Inside (fun f => s f = true) x
  let B := Inside (fun f => ¬ A f) y
  have ax : A x := .nil hx
  have ny : ¬ A y := fun p => (Bool.noConfusion (p.last.symm.trans hy))
  have by' : B y := .nil ny
  have sep {f} (a : A f) : ¬ B f := fun p => p.last a
  let t (f : Face G) := decide (¬B f)
  have cover (f : Face G) (p : ¬ B f) : Inside (fun z => ¬B z) x f := by
    have lift {a} (ha : A a) := ((component_connected x) x ax a ha).mono (fun _ h => sep h)
    have walk := all_reachable x f
    induction walk with
    | nil => exact .nil (sep ax)
    | @snoc a b prev adj _ ih =>
      by_cases ab : A b
      · exact lift ab
      · have nb : ¬ B a := fun ba => p (ba.snoc adj ab)
        exact (ih nb).snoc adj p
  refine ⟨t,⟨x,by simp [t,sep ax]⟩,⟨y,by simp [t,by']⟩,?_,?_,?_⟩
  · intro a ha b hb
    have p := (cover a (of_decide_eq_true ha)).reverse.trans (cover b (of_decide_eq_true hb))
    exact p.mono (fun _ h => by simp [t,h])
  · intro a ha b hb
    have ba : B a := by simpa [t] using ha
    have bb : B b := by simpa [t] using hb
    exact ((component_connected y) _ ba _ bb).mono (fun z h => by simp only [t,decide_eq_false_iff_not,not_not]; exact h)
  · intro a b adj ha hb
    have nb := of_decide_eq_true ha
    have bb : B b := by simpa [t] using hb
    have aa : A a := Classical.byContradiction (fun na => nb (bb.snoc (adjacent_symm adj) na))
    refine ⟨aa.last,?_⟩
    cases e : s b with
    | false => rfl
    | true => exact False.elim (bb.last (aa.snoc adj e))

end HeZhang.FacialMap.Sphere
#print axioms HeZhang.FacialMap.Sphere.bond_inside
