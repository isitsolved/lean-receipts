import RootedBlock
namespace TerminalCycles.RootedBlock
open SimpleGraph SimpleGraph.Walk
open scoped Sym2
universe u
variable {V W : Type u}

/-- The two copies before their exceptional vertices are joined. -/
def twins (B : SimpleGraph V) : SimpleGraph (Bool × V) where
  Adj a b := a.1 = b.1 ∧ B.Adj a.2 b.2
  symm _ _ h := ⟨h.1.symm,h.2.symm⟩
  loopless _ h := h.2.ne rfl

private theorem twins_valence [Finite V] (B : SimpleGraph V) (x : Bool × V) :
    valence B x.2 ≤ valence (twins B) x := by
  let f (z : B.neighborSet x.2) : (twins B).neighborSet x := ⟨(x.1,z.val),rfl,z.property⟩
  exact Nat.card_le_card_of_injective f (fun _ _ h =>
    Subtype.ext (congrArg (fun v : (twins B).neighborSet x => v.val.2) h))

private theorem side_constant {B : SimpleGraph V} {a b : Bool × V} (p : (twins B).Walk a b) :
    a.1 = b.1 := by
  induction p with
  | nil => rfl
  | cons h _ ih => exact h.1.trans ih

private def copyFold (B : SimpleGraph V) (i : Bool) :
    ((twins B).induce {x | x.1 = i}) ↪g B where
  toFun x := x.val.2
  inj' := by
    rintro ⟨⟨a,x⟩,ha⟩ ⟨⟨b,y⟩,hb⟩ h
    exact Subtype.ext (Prod.ext (ha.trans hb.symm) h)
  map_rel_iff' := by
    intro x y
    change B.Adj x.val.2 y.val.2 ↔ x.val.1 = y.val.1 ∧ B.Adj x.val.2 y.val.2
    exact ⟨fun h => ⟨x.property.trans y.property.symm,h⟩,And.right⟩

private theorem fold_cycles (B : SimpleGraph V) (h : hasPowerCycle (twins B)) : hasPowerCycle B := by
  classical
  obtain ⟨k,a,p,hk,hp,len⟩ := h
  let S : Set (Bool × V) := {x | x.1 = a.1}
  have inside : ∀ x ∈ p.support, x ∈ S := fun x hx => (side_constant (p.takeUntil x hx)).symm
  let q := p.induce S inside
  let inc := (Embedding.induce (G:=twins B) S)
  have he : q.map inc.toHom = p := map_induce p inside
  have good : q.IsCycle := (map_isCycle_iff_of_injective (f:=inc.toHom) inc.injective).mp (he.symm ▸ hp)
  let f := copyFold B a.1
  refine ⟨k,_,q.map f.toHom,hk,good.map (f:=f.toHom) f.injective,?_⟩
  have same := congrArg SimpleGraph.Walk.length he
  rw [length_map]
  simpa only [length_map] using same.trans len

/-- A single degree-two exception can be repaired by a bridge between two copies.
Any new dyadic cycle would have to remain within one of the original copies. -/
theorem one_defect [Finite V] [Finite W] (B : SimpleGraph V) (G : SimpleGraph W) (z : V)
    (root : 2 ≤ valence B z) (ordinary : ∀ v, v ≠ z → 3 ≤ valence B v)
    (small : 2 * Nat.card V < Nat.card W) (minimal : smaller_graphs_have_cycle G) :
    hasPowerCycle B := by
  classical
  letI : Nonempty V := ⟨z⟩
  let a : Bool × V := (false,z)
  let b : Bool × V := (true,z)
  have distinct : a ≠ b := fun h => Bool.false_ne_true (congrArg Prod.fst h)
  have missing : ¬ (twins B).Adj a b := fun h => Bool.false_ne_true h.1
  have rest : ∀ x, x ≠ a → x ≠ b → 3 ≤ valence (twins B) x := by
    rintro ⟨i,x⟩ ha hb
    apply LE.le.trans _ (twins_valence B (i,x))
    apply ordinary
    rintro rfl
    cases i
    · exact ha rfl
    · exact hb rfl
  have d := completed_minimum (twins B) a b distinct missing
    (root.trans (twins_valence B a)) (root.trans (twins_valence B b)) rest
  have n : Nat.card (Bool × V) < Nat.card W := by simpa [Nat.card_prod] using small
  have yes := minimal _ (completeEdge (twins B) a b) n d
  apply fold_cycles B
  by_contra absent
  have no : ¬ hasPowerCycle ((completeEdge (twins B) a b).deleteEdges {s(a,b)}) := by
    rwa [delete_completed (twins B) a b missing]
  obtain ⟨_,_,p,_,_⟩ := critical_edge_forces_path _ a b yes no
  rw [delete_completed (twins B) a b missing] at p
  exact Bool.false_ne_true (side_constant p)

#print axioms one_defect
end TerminalCycles.RootedBlock
