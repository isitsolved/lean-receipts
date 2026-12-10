import HeZhangSphere.Branch222RelayLowerLabels
import HeZhangSphere.ShortBoundary
import HeZhangSphere.Branch222WedgeCorners

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600 Branch330
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem old_source_rhombus {c : Face G → ZMod 3} {j : ZMod 3}
    (j0 : (0 : ZMod 3) ≠ j) {p : Face G} {va : List (Face G)} {es : List (Edge G)}
    (walk : RelayWalk P r c 0 j r p va es)
    (order : va.map (relayRank P r c j) = List.range' 1 (es.length+1))
    {k : ℕ} (mv : SourceRhombusOnWalk P r k va es) :
    mv.oldEdge ∈ es ∧ selected P r mv.oldEdge ∧ oldEdgeLayer P r mv.oldEdge = k+1 ∧
      level P r mv.white = k ∧ ∀ g : Face G, mv.white ∈ g.val → height P r (corner g) = 6*(k+1) := by
  obtain ⟨a,b,_,atB,ends,tag⟩ := source_edge_slot P r j0 walk order mv.oldSlot
  have eq : b = mv.finish := Option.some.inj (atB.symm.trans mv.finishSlot)
  obtain ⟨old,_,band⟩ := tag.resolve_left (fun bad => by omega)
  have layer : oldEdgeLayer P r mv.oldEdge = k+1 := by unfold oldEdgeLayer; omega
  have heightFin := selected_at_height P r old (g := mv.finish) (by simp [ends,eq])
  change height P r (corner mv.finish) = 6*oldEdgeLayer P r mv.oldEdge at heightFin
  rw [layer] at heightFin
  have wh := height_of_radius P r mv.arrival.wedge.1
  have lo := mv.arrival.wedge.2.2.1
  simp only [phase,mv.arrival.wedge.2.1,if_true,heightFin] at wh lo
  refine ⟨List.mem_iff_getElem?.mpr ⟨_,mv.oldSlot⟩,old,layer,by unfold level; omega,?_⟩
  exact fun g wg => (wedge_level_corners P r mv.arrival.wedge wg).trans heightFin

set_option maxHeartbeats 800000 in
/-- The two exposed old white ears just below the crossed original ring
are both impure for the new lower bond. Consequently its nonroot
primal shore has no vertex below the first crossed layer. -/
theorem mixed_lower_pure_at_or_above_first
    {A B C : List (List (Fin n))} {F : Fin n → ℚ} {ab bt ca : List (Edge G)}
    {floor : ℕ} {c : Face G → ZMod 3} (proper : ∀ e, c (left G e) ≠ c (right G e))
    {p t : Face G} {va vc : List (Face G)}
    (walkA : RelayWalk P r c 0 1 r p va ab) (walkC : RelayWalk P r c 0 2 r t vc ca.reverse)
    (orderA : va.map (relayRank P r c 1) = List.range' 1 (ab.length+1))
    (orderC : vc.map (relayRank P r c 2) = List.range' 1 (ca.reverse.length+1))
    (onceA : OneRemovalPerLayer P r ab) (onceC : OneRemovalPerLayer P r ca)
    (sq : r.val.length = 4)
    (bond : RelayBond P r A B C F ab bt ca floor)
    (early : bond.firstLayer < floor)
    (rootBelow : ∀ g : Face G, height P r (corner g) < 6*bond.firstLayer → bond.shore g = bond.shore r)
    (mvA : SourceRhombusOnWalk P r (bond.firstLayer-1) va ab)
    (mvC : SourceRhombusOnWalk P r (bond.firstLayer-1) vc ca.reverse)
    (distinct : mvA.finish ≠ mvC.finish) :
    ∀ x : Fin n, Strict bond.shore (!bond.shore r) x → bond.firstLayer ≤ level P r x := by
  classical
  let s := bond.shore
  let k := bond.firstLayer
  obtain ⟨a,ha,d,hd,_,_,_,pair⟩ := bond.lowPair early
  obtain ⟨crossA,oldA,bandA⟩ := (pair a).mpr (.inl rfl)
  obtain ⟨crossC,oldC,bandC⟩ := (pair d).mpr (.inr rfl)
  have pos : 0 < k := by unfold oldEdgeLayer at bandA; unfold selected at oldA; omega
  obtain ⟨onA,selA,layerA,whiteLevelA,cornersA⟩ := old_source_rhombus P r (by decide) walkA orderA mvA
  obtain ⟨onC,selC,layerC,whiteLevelC,cornersC⟩ := old_source_rhombus P r (by decide) walkC orderC mvC
  have bandA' : oldEdgeLayer P r mvA.oldEdge = oldEdgeLayer P r a := by omega
  have bandC' : oldEdgeLayer P r mvC.oldEdge = oldEdgeLayer P r d := by omega
  have eqA : mvA.oldEdge = a := onceA _ onA selA _ ha oldA bandA'
  have eqC : mvC.oldEdge = d := onceC _ (List.mem_reverse.mp onC) selC _ hd oldC bandC'
  have impure {w : Fin n} {e : Edge G} (atW : atVertex w e) (cross : s (left G e) ≠ s (right G e)) :
      ¬Strict s (!s r) w := by
    intro pure
    exact cross ((pure _ (endpoints_on_face atW (by simp [sides]))).trans
      (pure _ (endpoints_on_face atW (by simp [sides]))).symm)
  have impureA := impure mvA.atOld (eqA.symm ▸ crossA)
  have impureC := impure mvC.atOld (eqC.symm ▸ crossC)
  have cA : c mvA.finish = 0 := by
    obtain ⟨_,g,_,slot,_,tag⟩ := walkA.edge_slot P r mvA.oldSlot
    have eq : g = mvA.finish := Option.some.inj (slot.symm.trans mvA.finishSlot)
    exact eq ▸ (tag.resolve_left (fun h => h.2.2 selA)).2.1
  have cC : c mvC.finish = 0 := by
    obtain ⟨_,g,_,slot,_,tag⟩ := walkC.edge_slot P r mvC.oldSlot
    have eq : g = mvC.finish := Option.some.inj (slot.symm.trans mvC.finishSlot)
    exact eq ▸ (tag.resolve_left (fun h => h.2.2 selC)).2.1
  have distinctWhite : mvA.white ≠ mvC.white := by
    intro same
    exact distinct (around_distinct G c proper mvA.arrival.wedge.1
      (same.symm ▸ mvC.arrival.wedge.1) (cA.trans cC.symm))
  let U (g : Face G) := decide (6*(k-1) < height P r (corner g))
  have Uroot : U r = false := by simp [U,root_height]
  have stable {g : Face G} {x : Fin n} (xg : x ∈ g.val) :
      (U g = true → k-1 ≤ level P r x) ∧ (U g = false → level P r x ≤ k-1) := by
    have radius := height_of_radius P r xg
    have gm := height_mod P r (corner g)
    simp only [phase] at gm
    unfold U level
    simp only [decide_eq_true_eq,decide_eq_false_iff_not]
    cases co : P.part x <;> simp [phase,co] at radius <;> constructor <;> omega
  have cut : BoundaryAt U (level P r) (k-1) := by
    intro e cross
    obtain ⟨al,bl⟩ := side_contains (show left G e ∈ sides e by simp [sides])
    obtain ⟨ar,br⟩ := side_contains (show right G e ∈ sides e by simp [sides])
    cases l : U (left G e) <;> cases d : U (right G e)
    · exact False.elim (cross (l.trans d.symm))
    · exact ⟨le_antisymm ((stable al).2 l) ((stable ar).1 d),
        le_antisymm ((stable bl).2 l) ((stable br).1 d)⟩
    · exact ⟨le_antisymm ((stable ar).2 d) ((stable al).1 l),
        le_antisymm ((stable br).2 d) ((stable bl).1 l)⟩
    · exact False.elim (cross (l.trans d.symm))
  let W := lowWhites P r U (k-1)
  have card : W.card ≤ 2 := lowWhites_card P r sq cut
  have contains (w : Fin n) (white : P.part w = true) (lev : level P r w = k-1)
      (corners : ∀ g : Face G, w ∈ g.val → height P r (corner g) = 6*k) : w ∈ W := by
    have pure : Strict U (!U r) w := by
      intro g wg
      rw [Uroot]
      simp [U,corners g wg,show 6*(k-1) < 6*k by omega]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,white,lev,pure⟩
  have memA : mvA.white ∈ W := contains _ mvA.arrival.wedge.2.1 whiteLevelA
    (fun g wg => (cornersA g wg).trans (by omega))
  have memC : mvC.white ∈ W := contains _ mvC.arrival.wedge.2.1 whiteLevelC
    (fun g wg => (cornersC g wg).trans (by omega))
  have all : ({mvA.white,mvC.white} : Finset (Fin n)) = W := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl
      · exact memA
      · exact memC
    · rw [Finset.card_pair distinctWhite]
      exact card
  intro x pure
  apply le_of_not_gt
  intro below
  have every (g : Face G) (xg : x ∈ g.val) : 6*k ≤ height P r (corner g) := by
    apply le_of_not_gt
    intro lo
    have impossible := (rootBelow g lo).symm.trans (pure g xg)
    change s r = !s r at impossible
    cases h : s r <;> simp [h] at impossible
  have white : P.part x = true := by
    cases xb : P.part x
    · obtain ⟨g,xg,lo⟩ := black_has_low_corner P r xb
      have gh := every g xg
      have mod := height_mod P r (center x)
      simp [phase,xb] at mod
      unfold level at below
      omega
    · rfl
  have corners (g : Face G) (xg : x ∈ g.val) : height P r (corner g) = 6*k := by
    have rad := height_of_radius P r xg
    have ge := every g xg
    have mod := height_mod P r (corner g)
    simp [phase,white] at rad mod
    unfold level at below
    omega
  obtain ⟨L⟩ := link_exists (G := G) x
  have lev : level P r x = k-1 := by
    have rad := height_of_radius P r (L.incident 0)
    rw [corners _ (L.incident 0)] at rad
    simp [phase,white] at rad
    unfold level at below ⊢
    omega
  have xW := contains x white lev corners
  rw [←all] at xW
  simp only [Finset.mem_insert,Finset.mem_singleton] at xW
  rcases xW with rfl|rfl
  · exact impureA pure
  · exact impureC pure

#print axioms mixed_lower_pure_at_or_above_first
end HeZhang.FacialMap.Sphere.Branch222
