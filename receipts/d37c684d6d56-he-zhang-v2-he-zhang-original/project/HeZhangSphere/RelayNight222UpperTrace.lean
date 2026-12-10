import HeZhangSphere.RelayNight222UpperComponent

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330
open private mixed_above_peak_contacts from HeZhangSphere.Split222RelayAbove
open private relay_night_upper_join from HeZhangSphere.RelayNight222UpperComponent

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem relay_night_above_threshold_across_edge {k : ℕ} {a b : Face G} {e : Edge G}
    (side : sides e = {a,b}) (pos : 0 < k)
    (ha : 6*k ≤ height P r (corner a)) (hb : 6*k ≤ height P r (corner b)) :
    Via (fun z => 6*k-3 < height P r z) (corner a) (corner b) := by
  obtain ⟨asrc,adst⟩ := side_contains (show a ∈ sides e by rw [side]; simp)
  obtain ⟨bsrc,bdst⟩ := side_contains (show b ∈ sides e by rw [side]; simp)
  obtain ⟨x,xa,xb,xw⟩ : ∃ x, x ∈ a.val ∧ x ∈ b.val ∧ P.part x = true := by
    have adj := adjacent G e.val
    change dst G e ∈ G.neighbors (src G e) at adj
    cases col : P.part (src G e)
    · exact ⟨dst G e,adst,bdst,by simp [P.cross _ _ adj,col]⟩
    · exact ⟨src G e,asrc,bsrc,col⟩
  have rad := height_of_radius P r xa
  simp [phase,xw] at rad
  have xh : 6*k-3 < height P r (center x) := by omega
  have out : Relation.ReflTransGen
      (fun x y : Site G => Spoke x y ∧ 6*k-3 < height P r x ∧ 6*k-3 < height P r y)
      (corner a) (center x) := .single ⟨Spoke.out xa,by omega,xh⟩
  exact ⟨by omega,out.tail ⟨Spoke.back xb,xh,by omega⟩⟩

private theorem relay_night_ordered_source_reaches_above
    {c : Face G → ZMod 3} {j : ZMod 3} {a p : Face G} {vs es}
    (walk : RelayWalk P r c 0 j a p vs es)
    (ranks : vs.Pairwise (fun a b => relayRank P r c j a < relayRank P r c j b))
    {k : ℕ} (pos : 0 < k) (ha : 2*k ≤ relayRank P r c j a) :
    Via (fun z => 6*k-3 < height P r z) (corner a) (corner p) := by
  have high (g : Face G) (hi : 2*k ≤ relayRank P r c j g) :
      6*k ≤ height P r (corner g) := by
    unfold relayRank at hi
    split at hi <;> omega
  induction walk with
  | nil g =>
    have gh := high g ha
    exact ⟨by omega,.refl⟩
  | @cons a b d rest ds e sides _ tail ih =>
    have hb := ((List.pairwise_cons.mp ranks).1 b tail.start_mem).le
    exact relay_night_upper_join P r (relay_night_above_threshold_across_edge P r sides pos
      (high a ha) (high b (ha.trans hb))) (ih (List.pairwise_cons.mp ranks).2 (ha.trans hb))

/-- Continuing along a ranked source walk from an old selected edge
keeps both of that edge's faces in the component of the walk's peak. -/
theorem relay_night_ordered_source_crossing_component
    {c : Face G → ZMod 3} {j : ZMod 3} {a p : Face G} {vs es}
    (walk : RelayWalk P r c 0 j a p vs es)
    (ranks : vs.Pairwise (fun a b => relayRank P r c j a < relayRank P r c j b))
    {k : ℕ} (pos : 0 < k) {e : Edge G} (mem : e ∈ es)
    (old : selected P r e) (layer : oldEdgeLayer P r e = k) {g : Face G} (side : g ∈ sides e) :
    Via (fun z => 6*k-3 < height P r z) (corner g) (corner p) := by
  induction walk with
  | nil => simp at mem
  | @cons a b d rest ds x ends step tail ih =>
    rcases List.mem_cons.mp mem with rfl|mem
    · have bSide : b ∈ sides e := by rw [ends]; simp
      have aSide : a ∈ sides e := by rw [ends]; simp
      have hq (q : Face G) (sideQ : q ∈ sides e) : height P r (corner q) = 6*k := by
        have h := selected_at_height P r old sideQ
        change height P r (corner q) = 6*oldEdgeLayer P r e at h
        rwa [layer] at h
      have br : 2*k ≤ relayRank P r c j b := by
        unfold relayRank
        rw [hq b bSide]
        split <;> omega
      have route := relay_night_ordered_source_reaches_above P r tail (List.pairwise_cons.mp ranks).2 pos br
      rw [ends,Finset.mem_insert,Finset.mem_singleton] at side
      rcases side with rfl|rfl
      · exact relay_night_upper_join P r
          (relay_night_above_threshold_across_edge P r ends pos (hq g aSide).ge (hq b bSide).ge) route
      · exact route
    · exact ih (List.pairwise_cons.mp ranks).2 mem

private theorem relay_night_rank_range_pairwise {c : Face G → ZMod 3} {j : ZMod 3}
    {vs : List (Face G)} {m : ℕ} (ranks : vs.map (relayRank P r c j) = List.range' 1 m) :
    vs.Pairwise (fun a b => relayRank P r c j a < relayRank P r c j b) := by
  rw [←List.pairwise_map,ranks]
  exact List.pairwise_lt_range'

/-- If the entire nonroot shore is in the component of the shared
peak, both first-layer withdrawals are on the actual middle walk.
The outer source walks would put a nonroot corner in an integer
peak component instead. -/
theorem GuardedRelayResidual.shared_upper_first_crossings_on_middle
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (diff : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (pastU : height P r (center u) ≤ 6*cut.bond.firstLayer-3)
    (pastV : height P r (center v) ≤ 6*cut.bond.firstLayer-3)
    (component : ∀ q, cut.bond.shore q = !cut.bond.shore r →
      Via (fun x => 6*cut.bond.firstLayer-3 < height P r x) (corner q) (center w)) :
    ∀ e : Edge G, cut.bond.shore (left G e) ≠ cut.bond.shore (right G e) →
      selected P r e → oldEdgeLayer P r e = cut.bond.firstLayer → e ∈ cut.bt := by
  obtain ⟨_,_,pw,tw⟩ := mixed_above_peak_contacts P r part ac bc cc qa qb qc ra sq none
    pb tc first second diff pastU pastV
  intro e cross old layer
  let s := cut.bond.shore
  have pos : 0 < cut.bond.firstLayer := by
    unfold oldEdgeLayer at layer
    unfold selected at old
    omega
  obtain ⟨g,side,opp⟩ : ∃ g ∈ sides e, s g = !s r := by
    change s (left G e) ≠ s (right G e) at cross
    by_cases nonroot : s (left G e) = !s r
    · exact ⟨left G e,by simp [sides],nonroot⟩
    · have rightSide : s (right G e) = !s r := by
        cases rt : s r <;> cases le : s (left G e) <;> cases ri : s (right G e) <;>
          simp_all only [Bool.not_false,Bool.not_true,Bool.false_eq_true,Bool.true_eq_false,not_true_eq_false]
      exact ⟨right G e,by simp [sides],rightSide⟩
  have toW := component g opp
  rcases (relay_crossing P cut.loads cut.bond.flat e cross).mp old with ab|bt|ca
  · have order := relay_night_rank_range_pairwise P r cut.orderA
    have toP := relay_night_ordered_source_crossing_component P r cut.walkA order pos ab old layer side
    exact (pw (relay_night_upper_join P r (via_symm toP) toW)).elim
  · exact bt
  · have order := relay_night_rank_range_pairwise P r cut.orderC
    have toT := relay_night_ordered_source_crossing_component P r (cut.walkC.reverse P r)
      order pos (List.mem_reverse.mpr ca) old layer side
    exact (tw (relay_night_upper_join P r (via_symm toT) toW)).elim

#print axioms relay_night_ordered_source_crossing_component
#print axioms GuardedRelayResidual.shared_upper_first_crossings_on_middle

end HeZhang.FacialMap.Sphere.Branch222
