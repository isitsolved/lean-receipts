import LeanResult

noncomputable section
namespace SplitSandpile

/-- Sorted recurrent configurations, encoded by their ordered gaps. -/
abbrev RecConfig (n d : ℕ) := {g : Gaps n d // Sorted g ∧ finishes .cti g}

private def fiber (o : Order) (n d : ℕ) (k : ℕ × List ℕ) : Finset (Gaps n d) :=
  ((profileSet o n d k.2).filter fun g => level g = k.1)

private theorem mem_fiber {o : Order} {g : Gaps n d} {k : ℕ × List ℕ} :
    g ∈ fiber o n d k ↔
      (Sorted g ∧ finishes .cti g) ∧ (level g, uncolored o g) = k := by
  cases k with
  | mk ell w =>
    cases o <;> simp [fiber, profileSet, Prod.mk.injEq, ← finishes_iff,
      and_assoc, and_comm, and_left_comm]

private def view (o : Order) (n d : ℕ) :
    RecConfig n d ≃ (Σ k : ℕ × List ℕ, ↥(fiber o n d k)) where
  toFun x := ⟨(level x.val, uncolored o x.val), x.val, mem_fiber.mpr ⟨x.property, rfl⟩⟩
  invFun x := ⟨x.2.val, (mem_fiber.mp x.2.property).1⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨k, g, hg⟩
    obtain ⟨_, rfl⟩ := mem_fiber.mp hg
    rfl

private def pairByRank {α : Type*} [LinearOrder α] (a b : Finset α)
    (hc : a.card = b.card) : ↥a ≃ ↥b :=
  (a.orderIsoOfFin rfl).symm.toEquiv.trans (b.orderIsoOfFin hc.symm).toEquiv

/-- Pair the sorted lists of elements in equal finite fibers in rank order. -/
private noncomputable def align (n d : ℕ) (k : ℕ × List ℕ) :
    ↥(fiber .cti n d k) ≃ ↥(fiber .itc n d k) := by
  letI : LinearOrder (Gaps n d) := LinearOrder.lift' Encodable.encode Encodable.encode_injective
  exact pairByRank _ _ (equidistribution_profile n d k.1 k.2)

noncomputable def rankBijection (n d : ℕ) : RecConfig n d ≃ RecConfig n d :=
  (view .cti n d).trans ((Equiv.sigmaCongrRight (align n d)).trans (view .itc n d).symm)

theorem rank_preserves (x : RecConfig n d) :
    (level (rankBijection n d x).val, uncolored .itc (rankBijection n d x).val) =
      (level x.val, uncolored .cti x.val) := by
  let y := align n d _ ((view .cti n d x).2)
  exact (mem_fiber.mp y.property).2

theorem wave_preserving_bijection (n d : ℕ) :
    ∃ e : RecConfig n d ≃ RecConfig n d, ∀ x,
      level (e x).val = level x.val ∧
      uncolored .itc (e x).val = uncolored .cti x.val ∧
      delay .itc (e x).val = delay .cti x.val := by
  refine ⟨rankBijection n d, fun x => ?_⟩
  obtain ⟨hl, hw⟩ := Prod.mk.inj (rank_preserves x)
  exact ⟨hl, hw, by rw [delay_as_list .itc _ ((finishes_iff _).mp (rankBijection n d x).property.2),
    delay_as_list .cti _ x.property.2, hw]⟩

/-- The total of all pile heights, with coordinates stored as deficits. -/
def sandHeight (g : Gaps n d) : ℕ :=
  n * (n+d-1) + d*n - ((∑ i, (g.1 i).val) + ∑ j, (g.2 j).val)

private theorem budget_eq (x : RecConfig n d) :
    (∑ i, (x.val.1 i).val) + (∑ j, (x.val.2 j).val) + level x.val = budget n d := by
  have h := accumulated_level x.property.1 .cti (n+d)
  rw [show afterRound .cti x.val (n+d) = (n,d) from x.property.2] at h
  have hall (m : ℕ) : @indexPrefix m m = Finset.univ := by ext j; simp [j.isLt]
  simpa only [spent, prefixSum, hall,
    level_decomposition x.property.1 .cti x.property.2] using h

/-- Conjecture 6.3, using total pile height and round numbers beginning at one. -/
theorem height_wtopple_bijection (n d : ℕ) :
    ∃ e : RecConfig n d ≃ RecConfig n d, ∀ x,
      sandHeight (e x).val = sandHeight x.val ∧
      delay .itc (e x).val + (n+d) = delay .cti x.val + (n+d) := by
  obtain ⟨e, he⟩ := wave_preserving_bijection n d
  refine ⟨e, fun x => ?_⟩
  obtain ⟨hl, _, hd⟩ := he x
  have hb := budget_eq (e x)
  have hx := budget_eq x
  refine ⟨?_, by rw [hd]⟩
  unfold sandHeight
  omega

end SplitSandpile

#print axioms SplitSandpile.height_wtopple_bijection
