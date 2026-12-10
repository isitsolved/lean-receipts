import HeZhangSphere.Takeover222CompleteTerminalWidth
import HeZhangSphere.Takeover222RelayNine

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Seam Branch600 Branch330
open private source_rhombus_ear from HeZhangSphere.Split222RelayBelowInterior
open private not_white_center_peak from HeZhangSphere.Takeover222CompleteTerminalWidth
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

theorem RankedSquareHalfRepair.two_lower_ears {A B C : List (List (Fin n))}
    {q t : Face G} {d : SameHeightHalfRepairCase P r q t} (rep : RankedSquareHalfRepair P r A B d)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qt : q ≠ t) {k : ℕ} (interior : k+1 ≤ d.layer) :
    2 ≤ (fullEars P r (k+1)).card := by
  obtain ⟨moveA⟩ := rep.downB.moves k (by omega)
  obtain ⟨moveC⟩ := rep.downC.moves k (by omega)
  obtain ⟨pA,bA,slotA,armA⟩ := rep.downB.arm (k+1) interior
  obtain ⟨pC,bC,slotC,armC⟩ := rep.downC.arm (k+1) interior
  have idx : 2*k+2 = 2*(k+1) := by omega
  have aSlot : rep.downB.vertices[2*(k+1)]? = some moveA.finish := idx ▸ moveA.finishSlot
  have cSlot : rep.downC.vertices[2*(k+1)]? = some moveC.finish := idx ▸ moveC.finishSlot
  have eqA := Option.some.inj (aSlot.symm.trans slotA)
  have eqC := Option.some.inj (cSlot.symm.trans slotC)
  have earA := source_rhombus_ear P r moveA (eqA ▸ Branch600.arm_height P r armA)
  have earC := source_rhombus_ear P r moveC (eqC ▸ Branch600.arm_height P r armC)
  have dif := rep.downB.distinct_positive_slots P r rep.downC qt (Nat.succ_pos k) interior aSlot cSlot
  let c := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  have colA := Branch411.arrival_color P r c proper moveA.fan moveA.arrival
  have colC := Branch411.arrival_color P r c proper moveC.fan moveC.arrival
  have difWhite : moveA.white ≠ moveC.white := fun eq =>
    dif (around_distinct G c proper moveA.arrival.wedge.1 (eq.symm ▸ moveC.arrival.wedge.1)
      (colA.trans colC.symm))
  exact Finset.one_lt_card.mpr ⟨_,earA,_,earC,difWhite⟩

set_option maxHeartbeats 800000 in
/-- If a lower omission survives strictly before the saddle, its
upper original threshold has exactly nine edges. All black triangles
in its crossed ring lie on the root shore. -/
theorem square_core_interior_nine {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) {q t : Face G}
    (qt : q ≠ t) (qs : 2 ≤ arity P r q) (ts : 2 ≤ arity P r t)
    (d : SameHeightHalfRepairCase P r q t) (rep : RankedSquareHalfRepair P r A B d)
    (sep : ¬Disk.AdjacentSquares G)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x))
    (bond : RelayBond P r A B C rep.potential rep.downB.edges
      (rep.upB.edges ++ rep.upC.edges) rep.downC.edges (d.layer+1))
    (early : bond.firstLayer < d.layer+1)
    (bounds : ∀ e : Edge G, BondEdge bond.shore e →
      level P r (src G e) ≤ bond.firstLayer ∧ level P r (dst G e) ≤ bond.firstLayer) :
    let s := bond.shore
    let k := bond.firstLayer
    k+1 < d.layer+1 ∧
    (∀ g : Face G, height P r (corner g) < 6*k → s g = s r) ∧
    (∀ g : Face G, 6*k < height P r (corner g) → s g = !s r) ∧
    (∀ x, Strict s (!s r) x → k ≤ level P r x) ∧
    boundaryLength (G := G) (fun x => decide (k+1 ≤ level P r x)) = 9 ∧
    (fullEars P r (k+1)).card = 2 ∧
    charge P (fun g : Face G => decide (6*(k+1) ≤ height P r (corner g))) true = -1 ∧
    ∀ x ∈ flatBlackTriangles P r k, Strict s (s r) x := by
  classical
  dsimp only
  let k := bond.firstLayer
  have pos := (rep.first_layer_range P r part ac bc cc ra qs bond).1
  have interior := square_core_no_bounded_bond_below_terminal P r part ac bc cc qa qb qc ra sq qt qs ts
    d rep noThree bond early bounds
  obtain ⟨rootBelow,above⟩ := square_core_lower_shore_labels P r part ac bc cc qa qb qc ra sq qt qs ts
    d rep bond early bounds
  have pure := rep.lower_pure_level P r part ac bc cc ra sq qt qs bond early rootBelow
  obtain ⟨a,_,b,_,_,_,_,pair⟩ := bond.lowPair early
  obtain ⟨hi,tight⟩ := lower_relay_full_width_le_ear_budget P r above pure
    (not_white_center_peak P r part ac bc cc qa qb qc ra sq qt qs ts d) bond.matching (bond.paired _) pair
  have ears := rep.two_lower_ears P r part ac bc cc qt (by omega : k+1 ≤ d.layer)
  have earsBound := fullEars_card_le_two P r sq (h := k+1) (by omega)
  have exactEars : (fullEars P r (k+1)).card = 2 := by omega
  change (fullEars P r (k+1)).card = 2 at exactEars
  have anchorLevel : d.layer+1 ≤ level P r d.anchor :=
    ((highComponent_iff P r).mp ((d.common d.anchor).mpr (.inr (.inr d.anchorOnPeak)))).1
  have lo := ParallelLevelCounts.full_width_at_least_nine_of_two_ears_next P r sq
    (by omega : 2 ≤ k+1) ears ⟨d.anchor,by omega⟩ sep noThree
  have mask : (fun x : Fin n => decide (k < level P r x)) =
      (fun x => decide (k+1 ≤ level P r x)) := by
    funext x
    rfl
  change boundaryLength (G := G) (fun x => decide (k < level P r x)) ≤ _ at hi
  rw [mask,exactEars] at hi
  have width : boundaryLength (G := G) (fun x => decide (k+1 ≤ level P r x)) = 9 := by omega
  have mass := full_level_mass P r (k+1)
  change 3 * (-charge P (fun g : Face G => decide (6*(k+1) ≤ height P r (corner g))) true +
      ((fullEars P r (k+1)).card : ℤ)) =
      (boundaryLength (G := G) (fun x => decide (k+1 ≤ level P r x)) : ℤ) at mass
  rw [exactEars,width] at mass
  have chargeEq : charge P (fun g : Face G => decide (6*(k+1) ≤ height P r (corner g))) true = -1 := by omega
  refine ⟨interior,rootBelow,above,pure,width,exactEars,chargeEq,?_⟩
  intro x hx g xg
  by_cases on : bond.shore g = !bond.shore r
  · have cap := tight ⟨x,hx,g,xg,on⟩
    change boundaryLength (G := G) (fun x => decide (k < level P r x)) ≤ _ at cap
    rw [mask,width,exactEars] at cap
    omega
  · cases root : bond.shore r <;> cases side : bond.shore g <;> simp [root,side] at on ⊢

#print axioms RankedSquareHalfRepair.two_lower_ears
#print axioms square_core_interior_nine

end HeZhang.FacialMap.Sphere.Branch222
