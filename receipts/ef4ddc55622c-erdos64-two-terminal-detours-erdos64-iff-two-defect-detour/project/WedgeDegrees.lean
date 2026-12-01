import OneSum
import Mathlib.Logic.Equiv.Option

open SimpleGraph SimpleGraph.Walk

namespace TerminalCycles

universe u
variable {V W Z : Type u}

/-- The order drops by one when the roots are identified. -/
theorem wedge_order [Finite V] [Finite W] (b : W) :
    Nat.card (WedgeVertex V b) + 1 = Nat.card V + Nat.card W := by
  classical
  have h := Nat.card_congr (Equiv.optionSubtypeNe b)
  rw [Finite.card_option] at h
  change Nat.card (ExceptRoot b) + 1 = Nat.card W at h
  simp only [WedgeVertex,Nat.card_sum]
  omega

private noncomputable def insR (a : V) (b y : W) : WedgeVertex V b := by
  classical
  exact if h : y=b then .inl a else .inr ⟨y,h⟩

variable (A : SimpleGraph V) (B : SimpleGraph W) (a : V) (b : W)

private def leftInto : A ↪g wedge A B a b where
  toFun := Sum.inl
  inj' := Sum.inl_injective
  map_rel_iff' := Iff.rfl

private noncomputable def rightInto : B ↪g wedge A B a b where
  toFun := insR a b
  inj' := by
    classical
    intro x y he
    by_cases hx : x=b <;> by_cases hy : y=b
    · exact hx.trans hy.symm
    · simp [insR,hx,hy] at he
    · simp [insR,hx,hy] at he
    · simpa [insR,hx,hy] using he
  map_rel_iff' := by
    classical
    intro x y
    by_cases hx : x=b <;> by_cases hy : y=b <;>
      simp [insR,hx,hy,wedge,wedgeAdj]

theorem valence_embedding [Finite Z] {K : SimpleGraph V} {J : SimpleGraph Z} (f : K ↪g J) (v : V) :
    valence K v ≤ valence J (f v) := by
  let hit (x : K.neighborSet v) : J.neighborSet (f v) := ⟨f x.val,f.toHom.map_adj x.property⟩
  apply Nat.card_le_card_of_injective hit
  intro x y he
  exact Subtype.ext (f.injective (congrArg Subtype.val he))

theorem wedge_left_degree [Finite V] [Finite W] (x : V) :
    valence A x ≤ valence (wedge A B a b) (.inl x) := valence_embedding (leftInto A B a b) x

theorem wedge_left_exact [Finite V] [Finite W] (x : V) (ne : x ≠ a) :
    valence (wedge A B a b) (.inl x) = valence A x := by
  apply le_antisymm _ (wedge_left_degree A B a b x)
  let f (z : (wedge A B a b).neighborSet (.inl x)) : A.neighborSet x :=
    match z with
    | ⟨.inl v,h⟩ => ⟨v,h⟩
    | ⟨.inr _,h⟩ => (ne h.1).elim
  apply Nat.card_le_card_of_injective f
  rintro ⟨v|v,hv⟩ ⟨w|w,hw⟩ e
  · exact Subtype.ext (congrArg Sum.inl (congrArg Subtype.val e))
  · exact (ne hw.1).elim
  · exact (ne hv.1).elim
  · exact (ne hv.1).elim

theorem wedge_right_degree [Finite V] [Finite W] (y : ExceptRoot b) :
    valence B y.val ≤ valence (wedge A B a b) (.inr y) := by
  classical
  have h := valence_embedding (rightInto A B a b) y.val
  simpa [rightInto,insR,y.property] using h

theorem wedge_root_degree [Finite V] [Finite W] :
    valence A a + valence B b ≤ valence (wedge A B a b) (.inl a) := by
  let L (v : A.neighborSet a) : (wedge A B a b).neighborSet (.inl a) := ⟨.inl v.val,v.property⟩
  let R (v : B.neighborSet b) : (wedge A B a b).neighborSet (.inl a) :=
    ⟨.inr ⟨v.val,(show B.Adj b v.val from v.property).ne.symm⟩,rfl,v.property⟩
  have il : Function.Injective L := fun x y h => Subtype.ext (Sum.inl.inj (congrArg Subtype.val h))
  have ir : Function.Injective R := by
    intro x y h
    have e : (R x).val = (R y).val := congrArg Subtype.val h
    exact Subtype.ext (congrArg (fun z : ExceptRoot b => z.val) (Sum.inr.inj e))
  have sep : ∀ x y, L x ≠ R y := by
    intro x y h
    have he : (L x).val = (R y).val := congrArg Subtype.val h
    exact Sum.inl_ne_inr he
  have h := Nat.card_le_card_of_injective (Sum.elim L R) (il.sumElim ir sep)
  simpa only [valence,Nat.card_sum] using h

/-- The two remaining designated endpoints have degree at least two; all
other vertices have degree at least three. -/
theorem wedge_terminal_degrees [Finite V] [Finite W] (x : V) (y : ExceptRoot b)
    (hub : 3 ≤ valence A a + valence B b) (dx : 2 ≤ valence A x) (dy : 2 ≤ valence B y.val)
    (restA : ∀ v, v ≠ a → v ≠ x → 3 ≤ valence A v) (restB : ∀ v, v ≠ b → v ≠ y.val → 3 ≤ valence B v) :
    let K := wedge A B a b
    2 ≤ valence K (.inl x) ∧ 2 ≤ valence K (.inr y) ∧
      ∀ v, v ≠ .inl x → v ≠ .inr y → 3 ≤ valence K v := by
  refine ⟨dx.trans (wedge_left_degree A B a b x),dy.trans (wedge_right_degree A B a b y),?_⟩
  rintro (v|v) vx vy
  · by_cases same : v=a
    · subst v; exact hub.trans (wedge_root_degree A B a b)
    · exact (restA v same (fun eq => vx (congrArg Sum.inl eq))).trans (wedge_left_degree A B a b v)
  · exact (restB v.val v.property (fun e => vy (congrArg Sum.inr (Subtype.ext e)))).trans (wedge_right_degree A B a b v)

/-- Only the root can be adjacent to both remaining endpoints. -/
theorem wedge_common_root (x : V) (y : ExceptRoot b) (ne : x ≠ a) (v : WedgeVertex V b)
    (vx : (wedge A B a b).Adj v (.inl x)) (vy : (wedge A B a b).Adj v (.inr y)) : v=.inl a := by
  cases v with
  | inl z => exact congrArg Sum.inl vy.1
  | inr z => exact (ne vx.1).elim

theorem wedge_root_four [Finite V] [Finite W] (four : 4 ≤ valence A a + valence B b) :
    4 ≤ valence (wedge A B a b) (.inl a) := four.trans (wedge_root_degree A B a b)

theorem wedge_terminals_nonadj (x : V) (y : ExceptRoot b) (ne : x ≠ a) :
    ¬ (wedge A B a b).Adj (.inl x) (.inr y) := fun h => ne h.1

end TerminalCycles
