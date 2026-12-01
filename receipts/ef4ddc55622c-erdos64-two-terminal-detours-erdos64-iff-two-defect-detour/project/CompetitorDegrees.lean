import Identification
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Set.Card
import Mathlib.Data.Finite.Card

open SimpleGraph
open scoped Sym2

namespace TerminalCycles

universe u
variable {V : Type u} {G : SimpleGraph V} {s t : V}

noncomputable def valence (G : SimpleGraph V) (x : V) : ℕ := Nat.card (G.neighborSet x)

theorem valence_eq_degree [Fintype V] [DecidableRel G.Adj] (x : V) :
    valence G x = G.degree x := by
  rw [valence, Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree]

private noncomputable def project (s t v : V) : Option (Interior s t) := by
  classical
  exact if h : v ≠ s ∧ v ≠ t then some ⟨v,h⟩ else none

private theorem project_adj (x : Interior s t) {v : V} (a : G.Adj x.val v) :
    (identify G s t).Adj (some x) (project s t v) := by
  classical
  by_cases h : v ≠ s ∧ v ≠ t
  · rw [project, dif_pos h]
    exact a
  · rw [project, dif_neg h]
    by_cases vs : v = s
    · exact Or.inl (vs ▸ a)
    · have vt : v=t := not_ne_iff.mp (fun nt => h ⟨vs,nt⟩)
      exact Or.inr (vt ▸ a)

private theorem ordinary_degree [Finite V] (x : Interior s t)
    (disj : G.Adj x.val s → G.Adj x.val t → False) :
    valence G x.val ≤ valence (identify G s t) (some x) := by
  classical
  let f : G.neighborSet x.val → (identify G s t).neighborSet (some x) :=
    fun v => ⟨project s t v.val,project_adj x v.property⟩
  apply Nat.card_le_card_of_injective f
  rintro ⟨a,ha⟩ ⟨b,hb⟩ eq
  have he : project s t a = project s t b := congrArg Subtype.val eq
  apply Subtype.ext
  by_cases aa : a ≠ s ∧ a ≠ t <;> by_cases bb : b ≠ s ∧ b ≠ t
  · simpa only [project,dif_pos aa,dif_pos bb,Option.some.injEq,Subtype.mk.injEq] using he
  · simp [project,aa,bb] at he
  · simp [project,aa,bb] at he
  · have ea : a=s ∨ a=t := by tauto
    have eb : b=s ∨ b=t := by tauto
    rcases ea with rfl|rfl <;> rcases eb with rfl|rfl
    · rfl
    · exact (disj ha hb).elim
    · exact (disj hb ha).elim
    · rfl

private theorem hub_degree [Finite V] (G : SimpleGraph V) (s t : V)
    (missing : ¬ G.Adj s t) (disj : ∀ v, G.Adj v s → G.Adj v t → False) :
    valence G s + valence G t ≤ valence (identify G s t) none := by
  classical
  let a (v : G.neighborSet s) : Interior s t :=
    ⟨v.val, fun e => (show G.Adj s v.val from v.property).ne e.symm, fun e => missing (e ▸ v.property)⟩
  let b (v : G.neighborSet t) : Interior s t :=
    ⟨v.val, fun e => missing ((e ▸ v.property : G.Adj t s).symm),
      fun e => (show G.Adj t v.val from v.property).ne e.symm⟩
  let left (v : G.neighborSet s) : (identify G s t).neighborSet none :=
    ⟨some (a v), Or.inl v.property⟩
  let right (v : G.neighborSet t) : (identify G s t).neighborSet none :=
    ⟨some (b v), Or.inr v.property⟩
  have il : Function.Injective left := by
    intro x y he
    have eq : a x = a y := Option.some.inj (congrArg Subtype.val he)
    exact Subtype.ext (congrArg (fun w : Interior s t => w.val) eq)
  have ir : Function.Injective right := by
    intro x y he
    have eq : b x = b y := Option.some.inj (congrArg Subtype.val he)
    exact Subtype.ext (congrArg (fun w : Interior s t => w.val) eq)
  have separate : ∀ x y, left x ≠ right y := by
    intro x y he
    have eq : x.val=y.val := congrArg Subtype.val (Option.some.inj (congrArg Subtype.val he))
    exact disj y.val (eq ▸ x.property.symm) y.property.symm
  have bound := Nat.card_le_card_of_injective (Sum.elim left right) (il.sumElim ir separate)
  simpa only [valence,Nat.card_sum] using bound

theorem identified_size [Finite V] (s t : V) : Nat.card (Option (Interior s t)) ≤ Nat.card V := by
  let f : Option (Interior s t) → V := fun x => x.elim s Subtype.val
  apply Nat.card_le_card_of_injective f
  rintro (_|a) (_|b) e
  · rfl
  · exact (b.property.1 e.symm).elim
  · exact (a.property.1 e).elim
  · exact congrArg some (Subtype.ext e)

theorem identified_minimum [Finite V] (G : SimpleGraph V) (s t : V)
    (missing : ¬ G.Adj s t) (disj : ∀ v, G.Adj v s → G.Adj v t → False)
    (ds : 2 ≤ valence G s) (dt : 2 ≤ valence G t)
    (rest : ∀ v, v ≠ s → v ≠ t → 3 ≤ valence G v) :
    ∀ x, 3 ≤ valence (identify G s t) x := by
  rintro (_ | x)
  · have cap := hub_degree G s t missing disj
    omega
  · exact (rest x.val x.property.1 x.property.2).trans (ordinary_degree x (disj x.val))


/-- Merging two vertices can cost an ordinary vertex at most one neighbor. -/
private theorem ordinary_loss [Finite V] (x : Interior s t) :
    valence G x.val ≤ valence (identify G s t) (some x) + 1 := by
  classical
  let f (v : G.neighborSet x.val) : Option ((identify G s t).neighborSet (some x)) :=
    if v.val = t then none else some ⟨project s t v.val,project_adj x v.property⟩
  have inj : Function.Injective f := by
    rintro ⟨a,ha⟩ ⟨b,hb⟩ eq
    apply Subtype.ext
    by_cases at' : a=t <;> by_cases bt : b=t
    · exact at'.trans bt.symm
    · simp [f,at',bt] at eq
    · simp [f,at',bt] at eq
    · have he : project s t a = project s t b := by simpa [f,at',bt] using eq
      by_cases as' : a=s <;> by_cases bs : b=s
      · exact as'.trans bs.symm
      · simp [project,as',bs,bt] at he
      · simp [project,as',bs,at'] at he
      · simpa [project,as',bs,at',bt] using he
  simpa only [valence,Finite.card_option] using Nat.card_le_card_of_injective f inj

/-- The two original neighbor sets embed in the merged neighbor set;
only their intersection can be counted twice. -/
abbrev outerNeighbors (G : SimpleGraph V) (s t : V) : Set V :=
  (G.neighborSet s \ {t}) ∪ (G.neighborSet t \ {s})

private theorem hub_union [Finite V] (G : SimpleGraph V) (s t : V) :
    (outerNeighbors G s t).ncard ≤ valence (identify G s t) none := by
  let f (v : outerNeighbors G s t) : (identify G s t).neighborSet none := by
    have h : (G.Adj s v.val ∧ v.val ≠ t) ∨ (G.Adj t v.val ∧ v.val ≠ s) := v.property
    have ns : v.val ≠ s := h.elim (fun a => a.1.ne.symm) (fun a => a.2)
    have nt : v.val ≠ t := h.elim (fun a => a.2) (fun a => a.1.ne.symm)
    exact ⟨some ⟨v.val,ns,nt⟩,h.elim (fun a => Or.inl a.1) (fun a => Or.inr a.1)⟩
  apply Nat.card_le_card_of_injective f
  intro x y he
  have eq : (f x).val = (f y).val := congrArg Subtype.val he
  exact Subtype.ext (congrArg (fun z : Interior s t => z.val) (Option.some.inj eq))

/-- Minimum degree survives the merger when common neighbors have degree
at least four and the merged vertex has at least three distinct neighbors. -/
theorem identified_minimum_shared [Finite V] (G : SimpleGraph V) (s t : V)
    (hub : 3 ≤ (outerNeighbors G s t).ncard)
    (rest : ∀ v, v ≠ s → v ≠ t → 3 ≤ valence G v)
    (shared : ∀ v, G.Adj v s → G.Adj v t → 4 ≤ valence G v) :
    ∀ x, 3 ≤ valence (identify G s t) x := by
  rintro (_|x)
  · exact hub.trans (hub_union G s t)
  · by_cases both : G.Adj x.val s ∧ G.Adj x.val t
    · have := ordinary_loss (G:=G) x
      have := shared x.val both.1 both.2
      omega
    · exact (rest x.val x.property.1 x.property.2).trans (ordinary_degree x (fun a b => both ⟨a,b⟩))

def completeEdge (G : SimpleGraph V) (s t : V) : SimpleGraph V :=
  G ⊔ fromEdgeSet {s(s,t)}

theorem delete_completed (G : SimpleGraph V) (s t : V) (missing : ¬ G.Adj s t) :
    (completeEdge G s t).deleteEdges {s(s,t)} = G := by
  ext a b
  simp only [deleteEdges_adj,completeEdge,sup_adj,fromEdgeSet_adj,Set.mem_singleton_iff]
  constructor
  · rintro ⟨old | ⟨eq,_⟩,hne⟩
    · exact old
    · exact (hne eq).elim
  · intro old
    refine ⟨Or.inl old,?_⟩
    intro same
    rcases Sym2.eq_iff.mp same with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact missing old
    · exact missing old.symm

private theorem valence_mono [Finite V] {H : SimpleGraph V} (le : G ≤ H) (v : V) :
    valence G v ≤ valence H v :=
  Nat.card_le_card_of_injective (fun z : G.neighborSet v => (⟨z.val,le z.property⟩ : H.neighborSet v))
    (fun _ _ he => Subtype.ext (congrArg (fun w : H.neighborSet v => w.val) he))

private theorem gain [Finite V] {H : SimpleGraph V} (le : G ≤ H) (s t : V)
    (missing : ¬ G.Adj s t) (added : H.Adj s t) : valence G s + 1 ≤ valence H s := by
  classical
  let f : Option (G.neighborSet s) → H.neighborSet s
    | none => ⟨t, added⟩
    | some a => ⟨a.val,le a.property⟩
  have inj : Function.Injective f := by
    rintro (_|a) (_|b) he
    · rfl
    · have eq : t = b.val := congrArg Subtype.val he
      exact (missing (eq.symm ▸ (show G.Adj s b.val from b.property))).elim
    · have eq : a.val = t := congrArg Subtype.val he
      exact (missing (eq ▸ (show G.Adj s a.val from a.property))).elim
    · exact congrArg some (Subtype.ext (congrArg (fun w : H.neighborSet s => w.val) he))
  letI := Fintype.ofFinite (G.neighborSet s)
  have size : Nat.card (Option (G.neighborSet s)) = valence G s + 1 := by
    simp [valence,Nat.card_eq_fintype_card]
  exact size ▸ Nat.card_le_card_of_injective f inj

theorem completed_minimum [Finite V] (G : SimpleGraph V) (s t : V)
    (distinct : s ≠ t) (missing : ¬ G.Adj s t)
    (ds : 2 ≤ valence G s) (dt : 2 ≤ valence G t)
    (rest : ∀ v, v ≠ s → v ≠ t → 3 ≤ valence G v) :
    ∀ x, 3 ≤ valence (completeEdge G s t) x := by
  have sub : G ≤ completeEdge G s t := le_sup_left
  have e : (completeEdge G s t).Adj s t := Or.inr ⟨rfl,distinct⟩
  intro x
  by_cases xs : x=s
  · subst x
    have := gain sub s t missing e
    omega
  by_cases xt : x=t
  · subst x
    have := gain sub t s (fun h => missing h.symm) e.symm
    omega
  exact (rest x xs xt).trans (valence_mono sub x)

end TerminalCycles
