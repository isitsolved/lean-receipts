import CutVertex

open SimpleGraph SimpleGraph.Walk
open scoped Sym2
namespace TerminalCycles
namespace RootedBlock
universe u
variable {V W : Type u}

private noncomputable def imageVertex (s t v : V) : Option (Interior s t) := by
  classical
  exact if h : v ≠ s ∧ v ≠ t then some ⟨v,h⟩ else none

private theorem equal_images {s t a b : V} (he : imageVertex s t a = imageVertex s t b) :
    a=b ∨ (a=s ∧ b=t) ∨ (a=t ∧ b=s) := by
  classical
  by_cases ha : a ≠ s ∧ a ≠ t <;> by_cases hb : b ≠ s ∧ b ≠ t
  · left; simpa [imageVertex,ha,hb] using he
  · simp [imageVertex,ha,hb] at he
  · simp [imageVertex,ha,hb] at he
  · have ea : a=s ∨ a=t := by tauto
    have eb : b=s ∨ b=t := by tauto
    rcases ea with rfl|rfl <;> rcases eb with rfl|rfl <;> tauto

private theorem image_adj (B : SimpleGraph V) {s t v : V} (x : Interior s t) (h : B.Adj x.val v) :
    (identify B s t).Adj (some x) (imageVertex s t v) := by
  classical
  by_cases hv : v ≠ s ∧ v ≠ t
  · rw [imageVertex,dif_pos hv]; exact h
  · rw [imageVertex,dif_neg hv]
    rcases (show v=s ∨ v=t by tauto) with e|e
    · exact Or.inl (e ▸ h)
    · exact Or.inr (e ▸ h)

private noncomputable def imageNeighbor (B : SimpleGraph V) {s t : V} (x : Interior s t)
    (v : B.neighborSet x.val) : (identify B s t).neighborSet (some x) :=
  ⟨imageVertex s t v.val,image_adj B x v.property⟩

theorem same_degree_lower [Finite V] (B : SimpleGraph V) {s t : V} (x : Interior s t)
    (separate : ¬ (B.Adj x.val s ∧ B.Adj x.val t)) :
    valence B x.val ≤ valence (identify B s t) (some x) := by
  apply Nat.card_le_card_of_injective (imageNeighbor B x)
  rintro ⟨a,ha⟩ ⟨b,hb⟩ e
  have images := congrArg Subtype.val e
  rcases equal_images (show imageVertex s t a = imageVertex s t b from images) with eq|⟨as',bt⟩|⟨at',bs⟩
  · exact Subtype.ext eq
  · exact (separate ⟨as' ▸ ha,bt ▸ hb⟩).elim
  · exact (separate ⟨bs ▸ hb,at' ▸ ha⟩).elim

theorem lose_at_most_one [Finite V] (B : SimpleGraph V) {s t : V} (x : Interior s t) :
    valence B x.val ≤ valence (identify B s t) (some x)+1 := by
  classical
  let f (z : B.neighborSet x.val) : Option ((identify B s t).neighborSet (some x)) :=
    if z.val=t then none else some (imageNeighbor B x z)
  have inj : Function.Injective f := by
    rintro ⟨a,ha⟩ ⟨b,hb⟩ e
    by_cases at' : a=t <;> by_cases bt : b=t
    · exact Subtype.ext (at'.trans bt.symm)
    · simp [f,at',bt] at e
    · simp [f,at',bt] at e
    · have equiv : imageNeighbor B x ⟨a,ha⟩ = imageNeighbor B x ⟨b,hb⟩ := by simpa [f,at',bt] using e
      have img := congrArg Subtype.val equiv
      rcases equal_images (show imageVertex s t a = imageVertex s t b from img) with eq|h|h
      · exact Subtype.ext eq
      · exact (bt h.2).elim
      · exact (at' h.1).elim
  letI := Fintype.ofFinite ((identify B s t).neighborSet (some x))
  have sz : Nat.card (Option ((identify B s t).neighborSet (some x))) = valence (identify B s t) (some x)+1 := by
    simp [valence,Nat.card_eq_fintype_card]
  exact sz ▸ Nat.card_le_card_of_injective f inj

private theorem hub_at_least_right [Finite V] (B : SimpleGraph V) (s t : V) (missing : ¬ B.Adj s t) :
    valence B t ≤ valence (identify B s t) none := by
  let lift (a : B.neighborSet t) : Interior s t := ⟨a.val,fun eq => missing (eq ▸ (show B.Adj t a.val from a.property)).symm,
    fun eq => (show B.Adj t a.val from a.property).ne eq.symm⟩
  let f (a : B.neighborSet t) : (identify B s t).neighborSet none := ⟨some (lift a),Or.inr a.property⟩
  apply Nat.card_le_card_of_injective f
  intro a b h
  have eq : some (lift a) = some (lift b) := congrArg Subtype.val h
  exact Subtype.ext (congrArg (fun z : Interior s t => z.val) (Option.some.inj eq))

/-- The only ordinary vertices that lose a neighbor are the common neighbors. -/
theorem merge_minimum [Finite V] (B : SimpleGraph V) {s t : V} (missing : ¬ B.Adj s t)
    (dt : 3 ≤ valence B t) (ordinary : ∀ v, v ≠ s → v ≠ t → 3 ≤ valence B v)
    (common : ∀ v, B.Adj v s → B.Adj v t → 4 ≤ valence B v) :
    ∀ z, 3 ≤ valence (identify B s t) z := by
  rintro (_|x)
  · exact dt.trans (hub_at_least_right B s t missing)
  · by_cases h : B.Adj x.val s ∧ B.Adj x.val t
    · have lo := common _ h.1 h.2; have hi := lose_at_most_one B x; omega
    · exact (ordinary _ x.property.1 x.property.2).trans (same_degree_lower B x h)

theorem identified_strictly_smaller [Finite V] {s t : V} (ne : s ≠ t) :
    Nat.card (Option (Interior s t)) < Nat.card V := by
  classical
  letI := Fintype.ofFinite V
  letI := Fintype.ofFinite (Option (Interior s t))
  let f : Option (Interior s t) → V | none => s | some v => v.val
  have inj : Function.Injective f := by
    rintro (_|a) (_|b) h
    · rfl
    · exact (b.property.1 h.symm).elim
    · exact (a.property.1 h).elim
    · exact congrArg some (Subtype.ext h)
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  apply Fintype.card_lt_of_injective_of_notMem f inj (b:=t)
  rintro ⟨(_|a),h⟩
  · exact ne h
  · exact a.property.2 h

/-- A distance-two pair is covered as well when every common neighbor has degree at least four. -/
theorem global_dyadic [Finite V] (G : SimpleGraph V) {s t : V} (ne : s ≠ t)
    (missing : ¬ G.Adj s t) (deg : ∀ v, 3 ≤ valence G v)
    (common : ∀ v, G.Adj v s → G.Adj v t → 4 ≤ valence G v)
    (absent : ¬ hasPowerCycle G) (minimal : smaller_graphs_have_cycle G) :
    ∃ k ≥ 2, ∃ p : G.Walk s t, p.IsPath ∧ p.length = 2^k := by
  have created := minimal _ (identify G s t) (identified_strictly_smaller ne)
    (merge_minimum G missing (deg t) (fun v _ _ => deg v) common)
  exact identification_forces_dyadic_path G s t ne absent created

/-- The two path lengths from a degree-two root in one block of a smallest counterexample. -/
theorem from_defect [Finite V] [Finite W] (B : SimpleGraph V) (G : SimpleGraph W) {c v : V}
    (ne : c ≠ v) (missing : ¬ B.Adj c v) (root : 2 ≤ valence B c)
    (ordinary : ∀ x, x ≠ c → 3 ≤ valence B x) (smaller : Nat.card V < Nat.card W)
    (absent : ¬ hasPowerCycle B) (minimal : smaller_graphs_have_cycle G) :
    (∃ j ≥ 2, ∃ p : B.Walk c v, p.IsPath ∧ p.length+1 = 2^j) ∧
    ((∀ x, B.Adj x c → B.Adj x v → 4 ≤ valence B x) →
       ∃ k ≥ 2, ∃ p : B.Walk c v, p.IsPath ∧ p.length = 2^k) := by
  classical
  letI : Nonempty V := ⟨c⟩
  have dv := ordinary v ne.symm
  constructor
  · have yes := minimal _ (completeEdge B c v) smaller
      (completed_minimum B c v ne missing root (by omega) (fun x hx _ => ordinary x hx))
    have no : ¬ hasPowerCycle ((completeEdge B c v).deleteEdges {s(c,v)}) := by rwa [delete_completed B c v missing]
    obtain ⟨j,hj,hp⟩ := critical_edge_forces_path (completeEdge B c v) c v yes no
    rw [delete_completed B c v missing] at hp
    exact ⟨j,hj,hp⟩
  · intro h
    have yes := minimal _ (identify B c v) ((identified_strictly_smaller ne).trans smaller)
      (merge_minimum B missing dv (fun x hx _ => ordinary x hx) h)
    exact identification_forces_dyadic_path B c v ne absent yes

#print axioms merge_minimum
#print axioms global_dyadic
#print axioms from_defect
end RootedBlock
end TerminalCycles
