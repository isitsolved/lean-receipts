import HeZhangSphere.Branch222RelayLowerShore
import HeZhangSphere.Branch222FractionalCutLowTrace
import HeZhangSphere.Branch222FractionalCutObstruction

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600 Branch330
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem incident_pair_crossing {s : Face G → Bool} {e : Edge G} {a b : Face G}
    (ends : sides e = {a,b}) :
    s (left G e) ≠ s (right G e) ↔ s a ≠ s b := by
  obtain ⟨c,proper⟩ := face_three_color G
  have ne : left G e ≠ right G e := fun eq => proper e (congrArg c eq)
  have hl : left G e ∈ sides e := by simp [sides]
  have hr : right G e ∈ sides e := by simp [sides]
  rw [ends] at hl hr
  simp only [Finset.mem_insert,Finset.mem_singleton] at hl hr
  rcases hl with h|h <;> rcases hr with j|j
  · exact False.elim (ne (h.trans j.symm))
  · simp [h,j]
  · simp [h,j,ne_comm]
  · exact False.elim (ne (h.trans j.symm))

private theorem source_prefix_root {c : Face G → ZMod 3} {p : Face G}
    {vs : List (Face G)} {ab bt ca : List (Edge G)} {f : Fin n → ℚ}
    (walk : RelayWalk P r c 0 1 r p vs ab)
    (order : vs.map (relayRank P r c 1) = List.range' 1 (ab.length+1))
    (loads : ∀ e, load P f e = load P (initial P r) e + toggle P r ab e
      + toggle P r bt e + toggle P r ca e)
    {s : Face G → Bool} {h : ℚ} {k : ℕ}
    (flat : ∀ e : Edge G, s (left G e) ≠ s (right G e) →
      f (src G e) = h ∧ f (dst G e) = h)
    (first : ∀ e : Edge G, s (left G e) ≠ s (right G e) → selected P r e →
      k ≤ oldEdgeLayer P r e)
    {i : ℕ} (il : i < 2*k) {q : Face G} (atQ : vs[i]? = some q) : s q = s r := by
  have lengthEq : vs.length = ab.length+1 := by
    simpa using congrArg List.length order
  induction i generalizing q with
  | zero =>
    have head : vs[0]? = some r := by cases walk <;> rfl
    exact congrArg s (Option.some.inj (atQ.symm.trans head))
  | succ i ih =>
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp atQ
    have len : i < ab.length := by omega
    let e := ab[i]
    have slot : ab[i]? = some e := List.getElem?_eq_getElem len
    obtain ⟨a,b,ha,hb,ends,tag⟩ := source_edge_slot P r (by decide) walk order slot
    have eq : q = b := Option.some.inj (atQ.symm.trans hb)
    have earlier := ih (by omega) ha
    have same : s a = s b := by
      by_contra contrary
      have cross := (incident_pair_crossing ends).mpr contrary
      rcases tag with ⟨old,_⟩|⟨old,_,band⟩
      · exact old ((relay_crossing P loads flat e cross).mpr (.inl (List.getElem_mem len)))
      · have min := first e cross old
        change max (level P r (src G e)) (level P r (dst G e)) = (i+1)/2 at band
        unfold oldEdgeLayer at min
        omega
    exact (congrArg s eq).trans (same.symm.trans earlier)

private theorem opened_layer_labels {s : Face G → Bool} {j : ℕ} {e : Edge G}
    (opened : OpenedLayer P r j e)
    (stay : ∀ d : Edge G, 0 < load P (layerPotential P r j) d →
      s (left G d) = s (right G d))
    {a b : Face G} (ha : height P r (corner a) = 6*j) (hb : height P r (corner b) = 6*j) :
    s a = s b := by
  have am := (opened.complete a).mpr ha
  have bm := (opened.complete b).mpr hb
  have step {q t : Face G} (arc : LayerArc P r j q t) : s q = s t := by
    obtain ⟨d,dp,rfl,rfl⟩ := arc
    have eq := stay d dp
    cases col : P.part (src G d) <;> simpa [tail,head,col,eq_comm] using eq
  have run (q : Face G) (xs : List (Face G)) (ch : (q::xs).Chain' (LayerArc P r j)) :
      ∀ x ∈ q::xs, s q = s x := by
    induction xs generalizing q with
    | nil => intro x hx; simpa using congrArg s ((List.mem_singleton.mp hx).symm)
    | cons t xs ih =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · rfl
      · exact (step (List.chain'_cons.mp ch).1).trans (ih _ (List.chain'_cons.mp ch).2 _ hx)
  have chain := opened.chain
  cases h : opened.faces with
  | nil => simp [h] at am
  | cons q xs =>
    rw [h] at am bm chain
    exact (run _ _ chain _ am).symm.trans (run _ _ chain _ bm)

set_option maxHeartbeats 800000 in
/-- A missed lower relay bond confined to its first old layer agrees
with the root below that layer and has the opposite shore above it.
Only the first crossed integer ring can have both labels. -/
theorem mixed_interior_shore_one_ring
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    {F : Fin n → ℚ} {ab bt ca : List (Edge G)} {c : Face G → ZMod 3}
    (p1 : c p = 1) {va : List (Face G)} (walk : RelayWalk P r c 0 1 r p va ab)
    (order : va.map (relayRank P r c 1) = List.range' 1 (ab.length+1))
    (once : OneRemovalPerLayer P r ab)
    (loads : ∀ e, load P F e = load P (initial P r) e + toggle P r ab e + toggle P r bt e + toggle P r ca e)
    (bond : RelayBond P r A B C F ab bt ca (min (level P r u) (level P r v)))
    (before : bond.firstLayer < min (level P r u) (level P r v))
    (bounds : ∀ e : Edge G, bond.shore (left G e) ≠ bond.shore (right G e) →
      level P r (src G e) ≤ bond.firstLayer ∧ level P r (dst G e) ≤ bond.firstLayer) :
    (∀ g : Face G, height P r (corner g) < 6*bond.firstLayer → bond.shore g = bond.shore r) ∧
    (∀ g : Face G, 6*bond.firstLayer < height P r (corner g) → bond.shore g = !bond.shore r) := by
  classical
  let k := bond.firstLayer
  let s := bond.shore
  obtain ⟨g,hg,strand⟩ := first.integerArm
  have pHeight : 6*(level P r u+1) ≤ height P r (corner p) := by
    have hp := (via_symm (strand_above P r strand
      (show 6*(level P r u+1)-1 < height P r (corner g) by omega))).1
    omega
  have rank := walk.end_rank P r order
  simp only [relayRank,p1,if_true,add_zero] at rank
  have full (j : ℕ) (small : j ≤ k+1) : 2*j ≤ ab.length := by omega
  obtain ⟨e,on,d,_,_,_,_,exact⟩ := bond.lowPair before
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
    obtain ⟨opened⟩ := mixed_open_layer_below P r part ac bc cc qa qb qc ra sq none pb tc first second
      jp (by unfold level at before; omega) (by unfold level at before; omega) ep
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
    exact (mixed_lower_high_shore_constant P r part ac bc cc qa qb qc ra sq none pb tc first second
      before bounds high (by rw [next.middle_height]; omega)).trans nextSide

#print axioms mixed_interior_shore_one_ring
end HeZhang.FacialMap.Sphere.Branch222
