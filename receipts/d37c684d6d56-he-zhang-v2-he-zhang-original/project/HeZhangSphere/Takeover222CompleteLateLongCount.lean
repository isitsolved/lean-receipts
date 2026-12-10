import HeZhangSphere.Takeover222CompleteLateFloor

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330
open private centered_old_unique from HeZhangSphere.Split222RelayBetween

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- The same late cut has at most three old first withdrawals.
They use its late source, its late centered edge, or the early
strand on the common side. -/
theorem GuardedRelayResidual.long_late_first_crossings_le_three
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (uv : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (source : RelayNight222Sources P r u v cut)
    {outerP outerT innerU innerV : ℕ → Option (Edge G)}
    (record : ∀ e ∈ cut.bt, RelayNight222MiddleTrace P r u v w p t outerP outerT innerU innerV e)
    (early : level P r u < cut.bond.firstLayer)
    (late : cut.bond.firstLayer = level P r v) (long : level P r v < level P r w)
    {H : ℕ} (past : height P r (center u) ≤ H) (near : H < 6*cut.bond.firstLayer)
    (mother : ∃ z, (z = corner t ∨ z = center w) ∧ ∀ q, cut.bond.shore q = !cut.bond.shore r →
      Via (fun z => H < height P r z) (corner q) z) :
    (Finset.univ.filter (fun e : Edge G => cut.bond.shore (left G e) ≠ cut.bond.shore (right G e) ∧
      selected P r e ∧ oldEdgeLayer P r e = cut.bond.firstLayer)).card ≤ 3 := by
  classical
  let k := cut.bond.firstLayer
  let U := Finset.univ.filter (fun e : Edge G => cut.bond.shore (left G e) ≠ cut.bond.shore (right G e) ∧
    selected P r e ∧ oldEdgeLayer P r e = k)
  let X := U.filter (atVertex v)
  let Y := U.filter (fun e => e ∈ cut.ca)
  let Z := U.filter (fun e => innerU k = some e)
  have cover : U ⊆ X ∪ (Y ∪ Z) := by
    intro e on
    obtain ⟨cross,old,band⟩ := (Finset.mem_filter.mp on).2
    rcases cut.long_late_floor_crossing_slot P r part ac bc cc qa qb qc ra sq none uv pb tc
      first second record early late long past near mother cross old band with center|lateSource|earlySlot
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨on,center⟩)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨on,lateSource⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨on,earlySlot.2.1⟩))
  have xOne : X.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro e he f hf
    obtain ⟨eu,ev⟩ := Finset.mem_filter.mp he
    obtain ⟨fu,fv⟩ := Finset.mem_filter.mp hf
    exact centered_old_unique P r second.port ev fv
      (Finset.mem_filter.mp eu).2.2.1 (Finset.mem_filter.mp fu).2.2.1
  have yOne : Y.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro e he f hf
    obtain ⟨eu,eC⟩ := Finset.mem_filter.mp he
    obtain ⟨fu,fC⟩ := Finset.mem_filter.mp hf
    have eOld := (Finset.mem_filter.mp eu).2.2
    have fOld := (Finset.mem_filter.mp fu).2.2
    exact source.onceC e eC eOld.1 f fC fOld.1 (eOld.2.trans fOld.2.symm)
  have zOne : Z.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro e he f hf
    exact Option.some.inj ((Finset.mem_filter.mp he).2.symm.trans (Finset.mem_filter.mp hf).2)
  have bound := (Finset.card_le_card cover).trans
    ((Finset.card_union_le X (Y ∪ Z)).trans (Nat.add_le_add_left (Finset.card_union_le Y Z) _))
  change U.card ≤ 3
  omega

#print axioms GuardedRelayResidual.long_late_first_crossings_le_three

end HeZhang.FacialMap.Sphere.Branch222
