import HeZhangSphere.Takeover222CompleteOldLayers
import HeZhangSphere.Branch222RelayLowerLabels

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600 Branch330
open private spoke_shore_constant from HeZhangSphere.Branch222RelayLowerShore
open private incident_pair_crossing source_prefix_root opened_layer_labels from HeZhangSphere.Branch222RelayLowerLabels
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

variable {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) {q t : Face G}
    (qt : q ≠ t) (qs : 2 ≤ arity P r q) (ts : 2 ≤ arity P r t)
    (d : SameHeightHalfRepairCase P r q t)

include part ac bc cc qa qb qc ra sq qt qs ts

private theorem square_core_high_shore_constant {s : Face G → Bool} {k : ℕ}
    (below : k < d.layer+1)
    (cut : ∀ e : Edge G, BondEdge s e →
      level P r (src G e) ≤ k ∧ level P r (dst G e) ≤ k)
    {a b : Face G} (ha : 6*k < height P r (corner a)) (hb : 6*k < height P r (corner b)) : s a = s b := by
  let h := 6*k+4
  have above {q : Face G} (qh : 6*k < height P r (corner q)) : h < height P r (corner q) := by
    have mod := height_mod P r (corner q)
    simp [phase] at mod
    dsimp [h]
    omega
  have path := square_core_high_connected P r part ac bc cc qa qb qc ra sq qt qs ts d
    (by dsimp [h]; omega : h < 6*(d.layer+1)) (above ha) (above hb)
  let mask (x : Fin n) : ℕ := if level P r x ≤ k then 0 else 1
  have bd : BoundaryAt s mask 0 := fun e diff => by simp only [mask,if_pos (cut e diff).1,if_pos (cut e diff).2, and_self]
  refine spoke_shore_constant (D := fun z => h < height P r z) ?_ path
  intro x xh q xq
  have hn : ¬level P r x ≤ k := by
    have mod := height_mod P r (center x)
    unfold level
    cases co : P.part x <;> simp [phase,co] at mod <;> dsimp [h] at xh <;> omega
  exact strict_off_level bd (by simp [mask,hn]) xq

/-- In an isolated lower band, only the first crossed old ring can
have corners with both shore labels. -/
theorem square_core_lower_shore_labels (rep : RankedSquareHalfRepair P r A B d)
    (bond : RelayBond P r A B C rep.potential rep.downB.edges
      (rep.upB.edges ++ rep.upC.edges) rep.downC.edges (d.layer+1))
    (before : bond.firstLayer < d.layer+1)
    (bounds : ∀ e : Edge G, BondEdge bond.shore e →
      level P r (src G e) ≤ bond.firstLayer ∧ level P r (dst G e) ≤ bond.firstLayer) :
    (∀ g : Face G, height P r (corner g) < 6*bond.firstLayer → bond.shore g = bond.shore r) ∧
    (∀ g : Face G, 6*bond.firstLayer < height P r (corner g) → bond.shore g = !bond.shore r) := by
  classical
  let k := bond.firstLayer
  let s := bond.shore
  let c := classColor (G := G) A B
  let va := rep.downB.vertices
  let ab := rep.downB.edges
  let order := rep.downB.rank
  let walk := rep.downB.walk
  let once := rep.downB.once
  have loads := rep.grouped_loads P r
  have full (j : ℕ) (small : j ≤ k+1) : 2*j ≤ rep.downB.edges.length := by
    rw [rep.downB.length]
    omega
  obtain ⟨e,on,z,_,_,_,_,exact⟩ := bond.lowPair before
  obtain ⟨cross,old,band⟩ := (exact e).mpr (.inl rfl)
  have pos : 0 < k := by unfold oldEdgeLayer at band; unfold selected at old; omega
  obtain ⟨a⟩ := source_layer_port P r (by decide) walk order pos (full k (by omega))
  obtain ⟨next⟩ := source_layer_port P r (by decide) walk order (by omega : 0 < k+1) (full (k+1) le_rfl)
  have portBand {j : ℕ} (x : SourceLayerPort P r c 1 j va ab) :
      oldEdgeLayer P r x.remove = j := by
    have h := selected_at_height P r x.old_edge (g := x.middle) (by simp [x.remove_sides])
    rw [x.middle_height] at h
    unfold oldEdgeLayer
    omega
  have agree {g : Face G} {i} (il : i < 2*k) (atG : va[i]? = some g) : s g = s r :=
    source_prefix_root P r walk order loads bond.flat bond.first il atG
  have entered : s a.below = s a.middle := by
    by_contra neq
    have sel := (relay_crossing P loads bond.flat a.enter ((incident_pair_crossing a.enter_sides).mpr neq)).mpr
      (.inl a.enter_mem)
    exact a.new_edge sel
  have side : s a.middle = s r := entered.symm.trans (agree (by omega) a.below_slot)
  have removed : a.remove = e := once _ a.remove_mem a.old_edge _ on old ((portBand a).trans band.symm)
  have different := (incident_pair_crossing a.remove_sides).mp (removed.symm ▸ cross)
  have opposite : s a.above = !s r := by
    change s a.middle ≠ s a.above at different
    rw [side] at different
    cases q : s a.above <;> cases rt : s r <;> simp_all
  have follows : next.below = a.above := by
    have ns := next.below_slot
    rw [show 2*(k+1)-2 = 2*k by omega] at ns
    exact Option.some.inj (ns.symm.trans a.above_slot)
  have nextSide : s next.middle = !s r := by
    have same : s next.below = s next.middle := by
      apply Classical.byContradiction
      intro contrary
      have crossNext : bond.shore (left G next.enter) ≠ bond.shore (right G next.enter) :=
        (incident_pair_crossing next.enter_sides).mpr contrary
      exact next.new_edge ((relay_crossing P loads bond.flat next.enter crossNext).mpr (.inl next.enter_mem))
    rw [←same,follows,opposite]
  constructor
  · intro g small
    have residue := height_mod P r (corner g)
    simp only [phase] at residue
    let j := height P r (corner g)/6
    have hg : height P r (corner g) = 6*j := by dsimp [j]; omega
    have jk : j < k := by omega
    by_cases jz : j = 0
    · have root : g = r := by
        apply Classical.byContradiction
        intro differentRoot
        obtain ⟨_,_,lt⟩ := lower_incident_center P r differentRoot
        omega
      rw [root]
    have jp : 0 < j := Nat.pos_of_ne_zero jz
    obtain ⟨port⟩ := source_layer_port P r (by decide) walk order jp (full j (by omega))
    have ep := (old_layer_positive_iff P r j port.remove).mpr ⟨port.old_edge,portBand port⟩
    obtain ⟨opened⟩ := square_core_open_layer_below P r part ac bc cc qa qb qc ra sq qt qs ts d
      jp (by omega : j < d.layer+1) ep
    have unchanged (d : Edge G) (dp : 0 < load P (layerPotential P r j) d) :
        s (left G d) = s (right G d) := by
      apply Classical.byContradiction
      intro contrary
      obtain ⟨oldD,bandD⟩ := (old_layer_positive_iff P r j d).mp dp
      have minimal := bond.first d contrary oldD
      unfold oldEdgeLayer at minimal
      omega
    exact (opened_layer_labels P r opened unchanged hg port.above_height).trans
      (agree (by omega) port.above_slot)
  · intro g high
    exact (square_core_high_shore_constant P r part ac bc cc qa qb qc ra sq qt qs ts d
      before bounds high (by rw [next.middle_height]; omega)).trans nextSide

#print axioms square_core_lower_shore_labels

end HeZhang.FacialMap.Sphere.Branch222
