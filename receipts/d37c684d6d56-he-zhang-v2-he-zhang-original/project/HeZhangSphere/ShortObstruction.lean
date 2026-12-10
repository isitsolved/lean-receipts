import HeZhangSphere.ShortBoundary

namespace HeZhang.FacialMap.Sphere
variable {n : Nat} {G : Map n}

private theorem crossing_exists (s : Face G → Bool) (hi : ∃ f, s f = true) (lo : ∃ f, s f = false) :
    ∃ e : Edge G, s (left G e) ≠ s (right G e) := by
  by_contra! same
  obtain ⟨f,hf⟩ := hi
  obtain ⟨g,hg⟩ := lo
  have h := dual_connected G s same f g
  simp [hf,hg] at h

/-- This applies directly to the original definition of complete forcing,
including any enlargement of the level set, with its additional no-exit
conditions preserved. A strictly balanced obstruction must be narrow. -/
theorem short_obstruction_of_failure (P : Bipartition G) (r : Face G) (sq : r.val.length = 4)
    (U : Finset (Edge G)) (includes : ∀ e, selected P r e → e ∈ U)
    (failure : ¬forcing G (primalEdges G U)) :
    ∃ (s : Face G → Bool) (k : Nat), (∃ f, s f = true) ∧ (∃ f, s f = false) ∧
      ConnectedSide (fun f => s f = true) ∧ ConnectedSide (fun f => s f = false) ∧
      (∀ e ∈ U, s (tail P e) = true → s (head P e) = true) ∧
      BoundaryAt s (level P r) k ∧ boundaryLength (G := G) (highShore P r s k) ≤ 6 ∧
      ∀ b, charge P s b = 0 := by
  classical
  obtain ⟨s,hi,lo,ct,cf,noExit,zero⟩ := balanced_cut_of_not_forcing P _ failure
  have closed : ∀ e ∈ U, s (tail P e) = true → s (head P e) = true :=
    fun e he => noExit e ((primalEdges_mem G).mpr he)
  let q (v : Fin n) : ℚ := level P r v
  have weight (e : Edge G) : load P q e = if selected P r e then 1 else 0 := height_load P r e
  have constant := constant_on_support P q (fun e => by rw [weight]; split <;> decide) s
    (fun e h => closed e (includes e (by by_contra miss; simp [weight,miss] at h)))
  have flat (e : Edge G) (diff : s (left G e) ≠ s (right G e)) : q (src G e) = q (dst G e) := by
    by_contra n
    have sel : selected P r e := fun eq => n (congrArg Nat.cast eq)
    have pos : 0 < load P q e := by rw [weight,if_pos sel]; decide
    have v := constant e pos
    cases b : P.part (src G e) <;> simp [tail,head,b] at v <;> tauto
  obtain ⟨j,bind⟩ := bond_boundary_value s q hi lo ct cf flat
  obtain ⟨a,ha⟩ := crossing_exists s hi lo
  let k := level P r (src G a)
  have ak := (bind a ha).1
  have cut : BoundaryAt s (level P r) k := by
    intro e h
    obtain ⟨b,c⟩ := bind e h
    exact ⟨Nat.cast_injective (R := ℚ) (b.trans ak.symm),Nat.cast_injective (R := ℚ) (c.trans ak.symm)⟩
  exact ⟨s,k,hi,lo,ct,cf,closed,cut,balanced_short_boundary P r sq cut (zero _),zero⟩

end HeZhang.FacialMap.Sphere
#print axioms HeZhang.FacialMap.Sphere.short_obstruction_of_failure
