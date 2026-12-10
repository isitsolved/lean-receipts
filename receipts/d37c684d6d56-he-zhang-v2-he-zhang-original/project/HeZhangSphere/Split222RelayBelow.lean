import HeZhangSphere.Branch222FractionalCutObstruction
import HeZhangSphere.Sprint222CommonLowInterval
import HeZhangSphere.Sprint222CommonLowMatching
import HeZhangSphere.ParallelLevelCountsMass

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Seam Branch411 Branch600 Branch330

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem edge_levels (e : Edge G) :
    level P r (src G e) ≤ level P r (dst G e) + 1 ∧
      level P r (dst G e) ≤ level P r (src G e) + 1 := by
  have adj := adjacent G e.val
  change dst G e ∈ G.neighbors (src G e) at adj
  cases col : P.part (src G e)
  · have step := level_step r adj col
    omega
  · have black : P.part (dst G e) = false := by simp [P.cross _ _ adj,col]
    have step := level_step r (G.symmetric _ _ adj) black
    omega

/-- A lower missed bond either stays in the two vertex levels of its
first crossing, or is immediately below the first saddle and also
crosses an old selected edge in the saddle's layer. -/
theorem lower_relay_boundary_or_first_saddle
    {A B C : List (List (Fin n))} {F : Fin n → ℚ} {ab bt ca : List (Edge G)} {floor : ℕ}
    (bond : RelayBond P r A B C F ab bt ca floor)
    (below : bond.firstLayer < floor)
    (unique : ∀ e : Edge G, bond.shore (left G e) ≠ bond.shore (right G e) → selected P r e →
      oldEdgeLayer P r e < floor → oldEdgeLayer P r e = bond.firstLayer) :
    let s := bond.shore
    let k := bond.firstLayer
    (∀ e : Edge G, s (left G e) ≠ s (right G e) →
      (k-1 ≤ level P r (src G e) ∧ level P r (src G e) ≤ k) ∧
      (k-1 ≤ level P r (dst G e) ∧ level P r (dst G e) ≤ k)) ∨
    (k+1 = floor ∧ ∃ e : Edge G, s (left G e) ≠ s (right G e) ∧ selected P r e ∧
      oldEdgeLayer P r e = floor) := by
  classical
  dsimp only
  let s := bond.shore
  let k := bond.firstLayer
  obtain ⟨a,tailA,headA,_,layerA,_⟩ := bond.firstCrossings true
  have dir : s (tail P a) ≠ s (head P a) := by simp [s,tailA,headA]
  have crossA : s (left G a) ≠ s (right G a) := by
    cases col : P.part (src G a) <;> simpa [tail,head,col,ne_comm] using dir
  have interval {j : ℕ} {e d : Edge G}
      (ec : s (left G e) ≠ s (right G e)) (dc : s (left G d) ≠ s (right G d))
      (lo : level P r (src G e) < j) (hi : j ≤ level P r (src G d)) :
      ∃ x : Edge G, s (left G x) ≠ s (right G x) ∧ selected P r x ∧ oldEdgeLayer P r x = j :=
    bond_crosses_intermediate_old_layer P r bond.nonempty bond.proper
      bond.insideConnected bond.outsideConnected ec dc lo hi
  have stepA := edge_levels P r a
  change max (level P r (src G a)) (level P r (dst G a)) = k at layerA
  have lower (e : Edge G) (ec : s (left G e) ≠ s (right G e)) :
      k-1 ≤ level P r (src G e) := by
    by_contra! lo
    obtain ⟨x,xc,xs,xk⟩ := interval ec crossA lo (show k-1 ≤ level P r (src G a) by omega)
    have least : k ≤ k-1 := xk ▸ bond.first x xc xs
    omega
  by_cases interior : k+1 < floor
  · exact Or.inl (lower_bond_boundary_two_old_levels P r bond.nonempty bond.proper
      bond.insideConnected bond.outsideConnected interior crossA layerA unique)
  have next : k+1 = floor := by omega
  by_cases hit : ∃ e : Edge G, s (left G e) ≠ s (right G e) ∧ selected P r e ∧
      oldEdgeLayer P r e = floor
  · exact Or.inr ⟨next,hit⟩
  left
  intro e ec
  have srcLo := lower e ec
  have srcHi : level P r (src G e) ≤ k := by
    by_contra! hi
    obtain ⟨x,xc,xs,xk⟩ := interval (j := k+1) crossA ec (show level P r (src G a) < k+1 by omega) (by omega)
    exact hit ⟨x,xc,xs,xk.trans next⟩
  have step := edge_levels P r e
  have dstHi : level P r (dst G e) ≤ k := by
    by_contra! hi
    exact hit ⟨e,ec,by change level P r (src G e) ≠ level P r (dst G e); omega,
      by change max (level P r (src G e)) (level P r (dst G e)) = floor; omega⟩
  refine ⟨⟨srcLo,srcHi⟩, ?_, dstHi⟩
  by_contra! lo
  have sel : selected P r e := by change level P r (src G e) ≠ level P r (dst G e); omega
  have bound := bond.first e ec sel
  change k ≤ max (level P r (src G e)) (level P r (dst G e)) at bound
  omega

open Classical in
/-- The actual matching gives a quantitative obstruction at the upper
rollback. Every crossing port contributes a distinct strict white at
level `k`. Only old ears can survive the rollback. -/
theorem lower_relay_rollback_port_deficit
    {s S : Face G → Bool} {k : ℕ}
    (old : BoundaryAt S (level P r) k)
    (highPreserved : ∀ x, k < level P r x → Strict S (!S r) x → Strict s (!s r) x)
    (M : Perfect G) (paired : ∀ b x, Strict s b x → Strict s b (M.mate x)) :
    let R := highShore P r S k
    let lost := (matchingPorts R M).filter (fun x => ¬ Strict S (!S r) (M.mate x))
    (∀ x ∈ lost, P.part (M.mate x) = true ∧ level P r (M.mate x) = k ∧
      Strict s (!s r) (M.mate x) ∧ ¬ Strict S (!S r) (M.mate x)) ∧
    boundaryLength (G := G) R ≤ 3 * ((lowWhites P r S k).card + lost.card) := by
  classical
  let R := highShore P r S k
  let T := matchingPorts R M
  let good := T.filter (fun x => Strict S (!S r) (M.mate x))
  let lost := T.filter (fun x => ¬ Strict S (!S r) (M.mate x))
  change (∀ x ∈ lost, _) ∧ _
  have gate (x : Fin n) (hx : x ∈ T) :
      P.part (M.mate x) = true ∧ level P r (M.mate x) = k ∧ Strict s (!s r) (M.mate x) := by
    obtain ⟨hi,lo⟩ := Bool.and_eq_true_iff.mp (Finset.mem_filter.mp hx).2
    obtain ⟨_,white,_,lev⟩ := old_high_gate P r old (M.adjacent x) hi (by simpa using lo)
    have data : k < level P r x ∧ Strict S (!S r) x := of_decide_eq_true hi
    exact ⟨white,lev,paired _ _ (highPreserved _ data.1 data.2)⟩
  constructor
  · intro x hx
    obtain ⟨port,no⟩ := Finset.mem_filter.mp hx
    obtain ⟨white,lev,pure⟩ := gate _ port
    exact ⟨white,lev,pure,no⟩
  · have color (d : Dart G) (hd : d ∈ crossings (G := G) R) :
        P.part d.val.1 = false := by
      obtain ⟨hi,lo⟩ := mem_crossings.mp hd
      exact (old_high_gate P r old (adjacent G d) hi lo).1
    have width : 3 * T.card = boundaryLength (G := G) R :=
      Disk.monochrome_matching_ports P M R color
    let E : Fin n ↪ Fin n := ⟨M.mate, fun x y h => by
      simpa only [M.invol] using congrArg M.mate h⟩
    have sub : good.map E ⊆ lowWhites P r S k := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hy
      obtain ⟨port,pure⟩ := Finset.mem_filter.mp hx
      obtain ⟨white,lev,_⟩ := gate _ port
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,white,lev,pure⟩
    have card := Finset.card_le_card sub
    rw [Finset.card_map] at card
    have split : good.card + lost.card = T.card :=
      Finset.filter_card_add_filter_neg_card_eq_card (fun x => Strict S (!S r) (M.mate x))
    change boundaryLength (G := G) R ≤ 3 * ((lowWhites P r S k).card + lost.card)
    omega

/-- At the lower full threshold, the matched crossing goes into a
black vertex at the first crossed layer. When the nonroot strict
shore has no vertices below that layer, each such black mate is
excluded from it by a non-upper incident corner. -/
theorem lower_relay_matching_stays_out_of_strict
    {s : Face G → Bool} {k : ℕ} (pos : 0 < k)
    (above : ∀ g : Face G, 6*k < height P r (corner g) → s g = !s r)
    (pureAt : ∀ x, Strict s (!s r) x → k ≤ level P r x)
    (M : Perfect G) (paired : ∀ b x, Strict s b x → Strict s b (M.mate x)) :
    let S (g : Face G) := decide (6*k ≤ height P r (corner g))
    let R := highShore P r S (k-1)
    3 * (matchingPorts R M).card = boundaryLength (G := G) R ∧
    ∀ x ∈ matchingPorts R M, P.part x = false ∧ level P r x = k ∧
      P.part (M.mate x) = true ∧ level P r (M.mate x) = k-1 ∧
      ∃ g : Face G, x ∈ g.val ∧ height P r (corner g) = 6*k ∧ s g = s r := by
  classical
  let S (g : Face G) := decide (6*k ≤ height P r (corner g))
  let R := highShore P r S (k-1)
  have old : BoundaryAt S (level P r) (k-1) := full_level_boundary P r k pos
  have color (d : Dart G) (hd : d ∈ crossings (G := G) R) : P.part d.val.1 = false := by
    obtain ⟨hi,lo⟩ := mem_crossings.mp hd
    exact (old_high_gate P r old (adjacent G d) hi lo).1
  refine ⟨Disk.monochrome_matching_ports P M R color,?_⟩
  intro x hx
  obtain ⟨hi,lo⟩ := Bool.and_eq_true_iff.mp (Finset.mem_filter.mp hx).2
  obtain ⟨black,white,lx,lm⟩ := old_high_gate P r old (M.adjacent x) hi (by simpa using lo)
  refine ⟨black,by omega,white,lm,?_⟩
  have impure : ¬ Strict s (!s r) x := fun yes => by
    have impossible := pureAt _ (paired _ _ yes)
    omega
  change ¬ (∀ g : Face G, x ∈ g.val → s g = !s r) at impure
  obtain ⟨g,ng⟩ := not_forall.mp impure
  obtain ⟨gx,notUpper⟩ := _root_.not_imp.mp ng
  have low : height P r (corner g) ≤ 6*k := le_of_not_gt (fun h => notUpper (above g h))
  have upper : 6*k ≤ height P r (corner g) := by
    have pure : Strict S (!S r) x := (of_decide_eq_true hi :
      k-1 < level P r x ∧ Strict S (!S r) x).2
    have sr : S r = false := by simp [S,root_height,show ¬6*k ≤ 0 by omega]
    simpa [S,sr] using pure g gx
  exact ⟨g,gx,le_antisymm low upper,by cases hs : s r <;> cases hg : s g <;> simp_all⟩

open Classical in
/-- Every lower relay bond admits a matching obstruction at the upper
rollback, unless it also crosses a withdrawn edge in the first saddle
layer. This disjunction applies at the layer immediately below the
first saddle as well. -/
theorem lower_relay_matching_residual
    {A B C : List (List (Fin n))} {F : Fin n → ℚ} {ab bt ca : List (Edge G)} {floor : ℕ}
    (sq : r.val.length = 4)
    (loads : ∀ e, load P F e = load P (Branch600.initial P r) e + toggle P r ab e +
      toggle P r bt e + toggle P r ca e)
    (bond : RelayBond P r A B C F ab bt ca floor)
    (below : bond.firstLayer < floor)
    (unique : ∀ e : Edge G, bond.shore (left G e) ≠ bond.shore (right G e) → selected P r e →
      oldEdgeLayer P r e < floor → oldEdgeLayer P r e = bond.firstLayer) :
    let s := bond.shore
    let k := bond.firstLayer
    let S (g : Face G) := if 6*k < height P r (corner g) then s g else s r
    let R := highShore P r S k
    let lost := (matchingPorts R bond.matching).filter (fun x => ¬ Strict S (!S r) (bond.matching.mate x))
    ((∀ e : Edge G, s (left G e) ≠ s (right G e) →
        (k-1 ≤ level P r (src G e) ∧ level P r (src G e) ≤ k) ∧
        (k-1 ≤ level P r (dst G e) ∧ level P r (dst G e) ≤ k)) ∧
      BoundaryAt S (level P r) k ∧
      boundaryLength (G := G) R ≤ 3 * ((lowWhites P r S k).card + lost.card) ∧
      (∀ x ∈ lost, P.part (bond.matching.mate x) = true ∧ level P r (bond.matching.mate x) = k ∧
        Strict s (!s r) (bond.matching.mate x) ∧
        ∃ g : Face G, bond.matching.mate x ∈ g.val ∧ height P r (corner g) = 6*k ∧ s g = !s r) ∧
      (boundaryLength (G := G) R = 9 →
        lost.Nonempty ∧
          (∑ y : Fin n, if Strict s (!s r) y ∧ ¬ Strict S (!S r) y then
            (if P.part y then (1 : ℤ) else -1) else 0) = 3 - ((lowWhites P r S k).card : ℤ))) ∨
    (k+1 = floor ∧ ∀ b : Bool, ∃ e : Edge G,
      s (tail P e) = b ∧ s (head P e) = !b ∧ selected P r e ∧
      oldEdgeLayer P r e = floor ∧ (e ∈ ab ∨ e ∈ bt ∨ e ∈ ca)) := by
  classical
  dsimp only
  let s := bond.shore
  let k := bond.firstLayer
  let S (g : Face G) := if 6*k < height P r (corner g) then s g else s r
  let R := highShore P r S k
  let lost := (matchingPorts R bond.matching).filter (fun x => ¬ Strict S (!S r) (bond.matching.mate x))
  rcases lower_relay_boundary_or_first_saddle P r bond below unique with bounded|⟨near,e,ec,es,ek⟩
  · have upper (e : Edge G) (ec : s (left G e) ≠ s (right G e)) :
        level P r (src G e) ≤ k ∧ level P r (dst G e) ≤ k :=
      ⟨(bounded e ec).1.2,(bounded e ec).2.2⟩
    obtain ⟨old,preserved⟩ := lower_bond_upper_rollback P r upper
    obtain ⟨profile,width⟩ := lower_relay_rollback_port_deficit P r old
      (fun x xh => (preserved x xh).mp) bond.matching bond.paired
    change ∀ x ∈ lost, _ at profile
    have atMostTwo := lowWhites_card P r sq old
    change (lowWhites P r S k).card ≤ 2 at atMostTwo
    change boundaryLength (G := G) R ≤ 3 * ((lowWhites P r S k).card + lost.card) at width
    left
    refine ⟨bounded,old,width,?_,?_⟩
    · intro x hx
      obtain ⟨white,lev,pure,lostStrict⟩ := profile x hx
      change ¬(∀ g : Face G, bond.matching.mate x ∈ g.val → S g = !S r) at lostStrict
      obtain ⟨g,ng⟩ := not_forall.mp lostStrict
      obtain ⟨xg,changed⟩ := _root_.not_imp.mp ng
      have sRoot : S r = s r := by simp [S,root_height]
      refine ⟨white,lev,pure,g,xg,?_,pure g xg⟩
      have hle : height P r (corner g) ≤ 6*k := by
        apply le_of_not_gt
        intro hi
        exact changed (by simpa only [S,if_pos hi,sRoot] using pure g xg)
      have rad := height_of_radius P r xg
      have rem := height_mod P r (center (bond.matching.mate x))
      simp [phase,white] at rad rem
      unfold level at lev
      omega
    · intro nine
      constructor
      · apply Finset.card_pos.mp
        change boundaryLength (G := G) R = 9 at nine
        change 0 < lost.card
        omega
      · apply lower_nine_rollback_charge P r old nine (bond.balanced _)
        intro x pure g xg
        have sRoot : S r = s r := by simp [S,root_height]
        by_cases hg : 6*k < height P r (corner g)
        · simpa only [S,if_pos hg,sRoot] using pure g xg
        · have clash : s r = !s r := by simpa only [S,if_neg hg,sRoot] using pure g xg
          cases hs : s r <;> simp [hs] at clash
  · right
    exact ⟨near,relay_bond_layer_opposite_removals P r loads bond.flat floor ec es ek⟩

#print axioms lower_relay_boundary_or_first_saddle
#print axioms lower_relay_rollback_port_deficit
#print axioms lower_relay_matching_stays_out_of_strict
#print axioms lower_relay_matching_residual

end HeZhang.FacialMap.Sphere.Branch222
