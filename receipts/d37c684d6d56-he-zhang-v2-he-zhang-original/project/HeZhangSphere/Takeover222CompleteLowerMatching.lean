import HeZhangSphere.Takeover222CompleteLowerShore
import HeZhangSphere.Branch222RelayLowerEars
import HeZhangSphere.Split222RelayBelowInterior

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Seam Branch600 Branch330

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- Change the enumeration of the third list while retaining the same
matched cut and both directed crossings at its first layer. -/
private def RelayBond.reverseThird {A B C : List (List (Fin n))} {f : Fin n → ℚ}
    {ab bt ca : List (Edge G)} {floor : ℕ} (bond : RelayBond P r A B C f ab bt ca floor) :
    RelayBond P r A B C f ab bt ca.reverse floor where
  matching := bond.matching
  shore := bond.shore
  band := bond.band
  firstLayer := bond.firstLayer
  nonempty := bond.nonempty
  proper := bond.proper
  insideConnected := bond.insideConnected
  outsideConnected := bond.outsideConnected
  flat := bond.flat
  balanced := bond.balanced
  paired := bond.paired
  covered := bond.covered
  first := bond.first
  firstCrossings := by simpa only [List.mem_reverse] using bond.firstCrossings
  lowPair := by simpa only [List.mem_reverse] using bond.lowPair

theorem IntegerHalfSource.distinct_positive_slots {c : Face G → ZMod 3} {i j : ZMod 3}
    {q t : Face G} {k : ℕ} (a : IntegerHalfSource P r c i q k)
    (b : IntegerHalfSource P r c j t k) (qt : q ≠ t)
    {l : ℕ} (pos : 0 < l) (le : l ≤ k) {x y : Face G}
    (atX : a.vertices[2*l]? = some x) (atY : b.vertices[2*l]? = some y) :
    x ≠ y := by
  intro same
  obtain ⟨a',u,ha,armA⟩ := a.arm l le
  obtain ⟨b',v,hb,armB⟩ := b.arm l le
  have eq : a' = b' := Option.some.inj (ha.symm.trans (atX.trans ((congrArg some same).trans
    (atY.symm.trans hb))))
  subst b'
  have base := source_rays_disjoint P r pos armA armB
  have next : ArmEnds P r a.base t b.white := by rw [base]; exact b.ending
  exact qt (terminal_unique P r a.ending next).1

/-- No strict vertex of the nonroot shore lies below the first crossed
layer, once lower shore labels are known. -/
theorem RankedSquareHalfRepair.lower_pure_level {A B C : List (List (Fin n))}
    {q t : Face G} {d : SameHeightHalfRepairCase P r q t} (rep : RankedSquareHalfRepair P r A B d)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (qt : q ≠ t) (qs : 2 ≤ arity P r q)
    (bond : RelayBond P r A B C rep.potential rep.downB.edges
      (rep.upB.edges ++ rep.upC.edges) rep.downC.edges (d.layer+1))
    (early : bond.firstLayer < d.layer+1)
    (rootBelow : ∀ g : Face G, height P r (corner g) < 6*bond.firstLayer → bond.shore g = bond.shore r) :
    ∀ x : Fin n, Strict bond.shore (!bond.shore r) x → bond.firstLayer ≤ level P r x := by
  have pos := (rep.first_layer_range P r part ac bc cc ra qs bond).1
  obtain ⟨a⟩ := rep.downB.moves (bond.firstLayer-1) (by omega)
  obtain ⟨b⟩ := rep.downC.moves (bond.firstLayer-1) (by omega)
  have index : 2*(bond.firstLayer-1)+2 = 2*bond.firstLayer := by omega
  have distinct := rep.downB.distinct_positive_slots P r rep.downC qt pos
    (by omega : bond.firstLayer ≤ d.layer) (index ▸ a.finishSlot) (index ▸ b.finishSlot)
  let reverse := bond.reverseThird P r
  have bWalk : RelayWalk P r (classColor A B) 0 2 r t rep.downC.vertices rep.downC.edges.reverse.reverse := by
    simpa only [List.reverse_reverse] using rep.downC.walk
  have bRhombus : SourceRhombusOnWalk P r (reverse.firstLayer-1) rep.downC.vertices rep.downC.edges.reverse.reverse := by
    simpa only [List.reverse_reverse] using b
  have same : bRhombus.finish = b.finish := by
    have slot := bRhombus.finishSlot
    exact Option.some.inj (slot.symm.trans b.finishSlot)
  exact mixed_lower_pure_at_or_above_first P r (classColor_proper part ac bc cc)
    rep.downB.walk bWalk rep.downB.rank
    (by simpa only [List.reverse_reverse] using rep.downC.rank) rep.downB.once
    (by simpa [OneRemovalPerLayer] using rep.downC.once) sq reverse early rootBelow a bRhombus
    (by rwa [same])

#print axioms IntegerHalfSource.distinct_positive_slots
#print axioms RankedSquareHalfRepair.lower_pure_level

end HeZhang.FacialMap.Sphere.Branch222
