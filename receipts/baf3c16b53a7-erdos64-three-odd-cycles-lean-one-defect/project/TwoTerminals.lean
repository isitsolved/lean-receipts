import DoubleBridge

namespace TerminalCycles.RootedBlock
open SimpleGraph SimpleGraph.Walk
open scoped Sym2
universe u
variable {V W : Type u}

/-- Two distinct vertices of a graph without a four-cycle have at most one common neighbor. -/
theorem common_unique (B : SimpleGraph V) {s t : V} (ne : s ≠ t) (no : ¬ hasPowerCycle B)
    {x y : V} (xs : B.Adj x s) (xt : B.Adj x t) (ys : B.Adj y s) (yt : B.Adj y t) : x=y := by
  by_contra xy
  let p : B.Walk s t := cons xs.symm (cons xt nil)
  have simple : p.IsPath := by simp [p,cons_isPath_iff,xs.ne.symm,ne,xt.ne]
  have fresh : y ∉ p.support := by simp [p,ys.ne,yt.ne,Ne.symm xy]
  exact no ⟨2,y,_,by decide,close_internal p simple ne fresh ys yt.symm,rfl⟩

private theorem hub_with_common [Finite V] (B : SimpleGraph V) {s t z : V}
    (missing : ¬ B.Adj s t) (zs : B.Adj z s)
    (unique : ∀ v, B.Adj v s → B.Adj v t → v = z)
    (ds : 2 ≤ valence B s) (dt : 2 ≤ valence B t) : 3 ≤ valence (identify B s t) none := by
  classical
  letI := Fintype.ofFinite (B.neighborSet s)
  letI := Fintype.ofFinite (B.neighborSet t)
  have card : 1 < Fintype.card (B.neighborSet s) := by simpa [valence,Nat.card_eq_fintype_card] using ds
  obtain ⟨w,other⟩ := Fintype.exists_ne_of_one_lt_card card (⟨z,zs.symm⟩ : B.neighborSet s)
  have outside : ¬ B.Adj t w.val := fun h => other (Subtype.ext (unique w.val w.property.symm h.symm))
  let wl : Interior s t := ⟨w.val,(show B.Adj s w.val from w.property).ne.symm,
    fun h => missing (h ▸ w.property)⟩
  let rt (a : B.neighborSet t) : Interior s t := ⟨a.val,fun h => missing (h ▸ (show B.Adj t a.val from a.property)).symm,
    (show B.Adj t a.val from a.property).ne.symm⟩
  let f : Option (B.neighborSet t) → (identify B s t).neighborSet none
    | none => ⟨some wl,Or.inl w.property⟩
    | some a => ⟨some (rt a),Or.inr a.property⟩
  have inj : Function.Injective f := by
    rintro (_|a) (_|b) he
    · rfl
    · have h : wl = rt b := Option.some.inj (congrArg Subtype.val he)
      have e : w.val=b.val := congrArg Subtype.val h
      exact (outside (e.symm ▸ (show B.Adj t b.val from b.property))).elim
    · have h : rt a = wl := Option.some.inj (congrArg Subtype.val he)
      have e : a.val=w.val := congrArg Subtype.val h
      exact (outside (e ▸ (show B.Adj t a.val from a.property))).elim
    · have h : rt a = rt b := Option.some.inj (congrArg Subtype.val he)
      exact congrArg some (Subtype.ext (congrArg (fun x : Interior s t => x.val) h))
  have hi := Nat.card_le_card_of_injective f inj
  have size : Nat.card (Option (B.neighborSet t)) = valence B t + 1 := by simp [valence,Nat.card_eq_fintype_card]
  change Nat.card (Option (B.neighborSet t)) ≤ valence (identify B s t) none at hi
  omega

/-- Two possibly deficient terminals, including the case of a cubic common neighbor. -/
theorem two_terminal_lengths [Finite V] [Finite W] (B : SimpleGraph V) (G : SimpleGraph W)
    {s t : V} (ne : s ≠ t) (missing : ¬ B.Adj s t)
    (ds : 2 ≤ valence B s) (dt : 2 ≤ valence B t)
    (ordinary : ∀ v, v ≠ s → v ≠ t → 3 ≤ valence B v)
    (small : Nat.card V < Nat.card W) (half : 2 * Nat.card V ≤ Nat.card W+1)
    (absent : ¬ hasPowerCycle B) (minimal : smaller_graphs_have_cycle G) :
    (∃ i ≥ 2, ∃ p : B.Walk s t, p.IsPath ∧ p.length = 2^i) ∧
    (∃ j ≥ 2, ∃ p : B.Walk s t, p.IsPath ∧ p.length+1 = 2^j) := by
  classical
  letI : Nonempty V := ⟨s⟩
  have smaller := identified_strictly_smaller ne
  constructor
  · apply identification_forces_dyadic_path B s t ne absent
    by_cases h : ∃ z, B.Adj z s ∧ B.Adj z t
    · obtain ⟨z,zs,zt⟩ := h
      have unique := fun v vs vt => common_unique B ne absent (x:=v) vs vt zs zt
      let q : Interior s t := ⟨z,zs.ne,zt.ne⟩
      have base := ordinary z zs.ne zt.ne
      have loss := lose_at_most_one B q
      have root : 2 ≤ valence (identify B s t) (some q) := by change 3 ≤ valence B q.val at base; omega
      apply one_defect (identify B s t) G (some q) root _ (by omega) minimal
      rintro (_|v) hv
      · exact hub_with_common B missing zs unique ds dt
      · apply (ordinary v.val v.property.1 v.property.2).trans (same_degree_lower B v _)
        rintro ⟨hs,ht⟩
        exact hv (congrArg some (Subtype.ext (unique v.val hs ht)))
    · exact minimal _ _ (smaller.trans small) (identified_minimum B s t missing
        (fun v hs ht => h ⟨v,hs,ht⟩) ds dt ordinary)
  · have created := minimal _ (completeEdge B s t) small (completed_minimum B s t ne missing ds dt ordinary)
    have no : ¬ hasPowerCycle ((completeEdge B s t).deleteEdges {s(s,t)}) := by rwa [delete_completed B s t missing]
    obtain ⟨k,hk,p⟩ := critical_edge_forces_path _ s t created no
    rw [delete_completed B s t missing] at p
    exact ⟨k,hk,p⟩

#print axioms common_unique
#print axioms two_terminal_lengths
end TerminalCycles.RootedBlock
