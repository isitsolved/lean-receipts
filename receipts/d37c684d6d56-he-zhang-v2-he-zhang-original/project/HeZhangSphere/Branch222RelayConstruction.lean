import HeZhangSphere.Branch222Toggle

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600 Branch330
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)
variable {A B C : List (List (Fin n))}
variable (part : (A ++ B ++ C).Perm G.faces)
variable (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
variable (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
include part ac bc cc qa qb qc

/-- For the shared-peak configuration, the actual three relays give a
unit potential. The effect on every edge is recorded by three simple
walks of the original level selection. -/
theorem mixed_relay_construction (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w) :
    let c := classColor (G := G) A B
    ∃ (f : Fin n → ℚ) (ab bc ca : List (Edge G)), Binary P f ∧
      (support P f).card = 2*A.length+B.length ∧ (∀ g, occupancyQ P f g = 1) ∧
      (∀ e, load P f e = load P (initial P r) e + toggle P r ab e + toggle P r bc e + toggle P r ca e) ∧
      (∃ vs, RelayWalk P r c 0 1 r p vs ab ∧ vs.Nodup) ∧
      (∃ vs, RelayWalk P r c 1 2 p t vs bc ∧ vs.Nodup) ∧
      (∃ vs, RelayWalk P r c 2 0 t r vs ca ∧ vs.Nodup) := by
  classical
  dsimp only
  let c := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  obtain ⟨abnd,_,sep⟩ := List.pairwise_append.mp (part.nodup_iff.mpr (faces_nodup G))
  have pA : p.val ∉ A := fun ha => (List.pairwise_append.mp abnd).2.2 _ ha _ pb rfl
  have tA : t.val ∉ A := fun ha => sep _ (List.mem_append_left _ ha) _ tc rfl
  have tB : t.val ∉ B := fun hb => sep _ (List.mem_append_right _ hb) _ tc rfl
  have r0 : c r = 0 := by simp [c,classColor,ra]
  have p1 : c p = 1 := by simp [c,classColor,pA,pb]
  have t2 : c t = 2 := by simp [c,classColor,tA,tB]
  have br : (1 : ZMod 3) ≠ c r := by rw [r0]; decide
  have cr : (2 : ZMod 3) ≠ c r := by rw [r0]; decide
  obtain ⟨ab,bc',ca⟩ := three_relay_paths P r proper (by decide : (1 : ZMod 3) ≠ 2) br cr p1 t2 first second
  change RelayPath P r c (c r) 1 r p at ab
  change RelayPath P r c 2 (c r) t r at ca
  rw [r0] at ab ca
  obtain ⟨f,es,ds,ls,bin,card,occ,toggle',wa,wb,wc⟩ := cycle_toggle P r c proper r0 p1 t2 ab bc' ca
  have old := (no_integer_saddle_profile P r part ac bc cc qa qb qc ra sq none).2.2.2.2
  rw [initial_support] at card
  have exactBudget := old.trans (balanced_sizes part ac bc cc qa qb qc).2.2.symm
  have rp : r ≠ p := fun e => pA (e ▸ ra)
  have rt : r ≠ t := fun e => tA (e ▸ ra)
  have pt : p ≠ t := fun e => tB (e ▸ pb)
  refine ⟨f,es,ds,ls,bin,by omega,?_,toggle',wa,wb,wc⟩
  intro g
  rw [occ,initial_occ]
  exact three_holes P r rp rt pt first.integer second.integer none exactBudget g

#print axioms mixed_relay_construction
end HeZhang.FacialMap.Sphere.Branch222
