import HeZhangSphere.Branch222FractionalCutGate
import HeZhangSphere.Branch222FractionalCutObstruction
import HeZhangSphere.Branch222RelayLowerEars
import HeZhangSphere.Sprint222CommonLowInterval
import HeZhangSphere.Split222RelayAboveTerminal

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600 Branch330
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem lower_boundary_below_first_saddle_or_spans {A B C : List (List (Fin n))}
    {F : Fin n → ℚ} {ab bt ca : List (Edge G)} {floor : ℕ}
    (bond : RelayBond P r A B C F ab bt ca floor)
    (below : bond.firstLayer < floor)
    (unique : ∀ e : Edge G, bond.shore (left G e) ≠ bond.shore (right G e) → selected P r e →
      oldEdgeLayer P r e < floor → oldEdgeLayer P r e = bond.firstLayer) :
    (∀ e : Edge G, bond.shore (left G e) ≠ bond.shore (right G e) →
      level P r (src G e) ≤ bond.firstLayer ∧ level P r (dst G e) ≤ bond.firstLayer) ∨
    (bond.firstLayer+1 = floor ∧ ∃ e : Edge G,
      bond.shore (left G e) ≠ bond.shore (right G e) ∧ selected P r e ∧ oldEdgeLayer P r e = floor) := by
  classical
  obtain ⟨a,atA,ahA,old,layer,_⟩ := bond.firstCrossings true
  have different : bond.shore (tail P a) ≠ bond.shore (head P a) := by simp [atA,ahA]
  have ac : bond.shore (left G a) ≠ bond.shore (right G a) := by
    cases c : P.part (src G a) <;> simpa [tail,head,c,ne_comm] using different
  have aBelow : level P r (src G a) < bond.firstLayer+1 := by
    unfold oldEdgeLayer at layer
    omega
  by_cases quiet : bond.firstLayer+1 < floor
  · have b := lower_bond_boundary_two_old_levels P r bond.nonempty bond.proper bond.insideConnected
      bond.outsideConnected quiet ac layer unique
    exact .inl (fun e cross => ⟨(b e cross).1.2,(b e cross).2.2⟩)
  have next : bond.firstLayer+1 = floor := by omega
  by_cases hit : ∃ e : Edge G, bond.shore (left G e) ≠ bond.shore (right G e) ∧
      selected P r e ∧ oldEdgeLayer P r e = floor
  · exact .inr ⟨next,hit⟩
  left
  intro e cross
  have srcLow : level P r (src G e) ≤ bond.firstLayer := by
    apply le_of_not_gt
    intro hi
    obtain ⟨d,dc,oldD,layerD⟩ := bond_crosses_intermediate_old_layer P r bond.nonempty bond.proper
      bond.insideConnected bond.outsideConnected ac cross aBelow hi
    exact hit ⟨d,dc,oldD,layerD.trans next⟩
  refine ⟨srcLow,le_of_not_gt ?_⟩
  intro hi
  have adj : dst G e ∈ G.neighbors (src G e) := adjacent G e.val
  have step : level P r (dst G e) ≤ level P r (src G e)+1 := by
    cases color : P.part (src G e)
    · have := level_step r adj color
      omega
    · have black : P.part (dst G e) = false := by simp [P.cross _ _ adj,color]
      have := level_step r (G.symmetric _ _ adj) black
      omega
  exact hit ⟨e,cross,by unfold selected; omega,by unfold oldEdgeLayer; omega⟩

/-- If the traced relay fails to force, it gives an actual matched bond.
All crossed old edges strictly below both saddles belong to its first
crossed layer. In that layer, the two source walks supply the only crossings. -/
theorem mixed_relay_forces_or_bond
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (separated : ¬Disk.AdjacentSquares G)
    (none : saddles P r = ∅) {u v w : Fin n} (different : u ≠ v)
    {p t : Face G} (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w) :
    cfSize G (2*A.length+B.length) ∨
    ∃ (F : Fin n → ℚ) (ab bt ca : List (Edge G)),
      let floor := min (level P r u) (level P r v)
      let c := classColor (G := G) A B
      Binary P F ∧ (support P F).card = 2*A.length+B.length ∧ (∀ g, occupancyQ P F g = 1) ∧
      (∀ e, load P F e = load P (initial P r) e + toggle P r ab e + toggle P r bt e + toggle P r ca e) ∧
      (∃ va, RelayWalk P r c 0 1 r p va ab ∧ va.Nodup ∧
        va.map (relayRank P r c 1) = List.range' 1 (ab.length+1)) ∧
      (∃ vb, RelayWalk P r c 1 2 p t vb bt ∧ vb.Nodup) ∧
      (∃ vc, RelayWalk P r c 2 0 t r vc ca ∧ vc.Nodup ∧
        vc.reverse.map (relayRank P r c 2) = List.range' 1 (ca.length+1)) ∧
      ∃ bond : RelayBond P r A B C F ab bt ca floor,
        (∀ e : Edge G, bond.shore (left G e) ≠ bond.shore (right G e) → selected P r e →
          oldEdgeLayer P r e < floor → oldEdgeLayer P r e = bond.firstLayer) ∧
        ((bond.firstLayer < floor) →
          ((∀ g : Face G, height P r (corner g) < 6*bond.firstLayer → bond.shore g = bond.shore r) ∧
            (∀ g : Face G, 6*bond.firstLayer < height P r (corner g) → bond.shore g = !bond.shore r) ∧
            (∀ x : Fin n, Strict bond.shore (!bond.shore r) x → bond.firstLayer ≤ level P r x)) ∨
          (bond.firstLayer+1 = floor ∧ ∃ e : Edge G,
             bond.shore (left G e) ≠ bond.shore (right G e) ∧ selected P r e ∧ oldEdgeLayer P r e = floor)) ∧
        (max (level P r u) (level P r v) < bond.firstLayer →
          6*bond.firstLayer < height P r (corner p) ∨ 6*bond.firstLayer < height P r (corner t) ∨
          bond.firstLayer < level P r w ∨ (bond.firstLayer = level P r w ∧ P.part w = true)) := by
  classical
  let floor := min (level P r u) (level P r v)
  let c := classColor (G := G) A B
  let proper := classColor_proper part ac bc cc
  have rootColor : c r = 0 := by simp [c,classColor,ra]
  obtain ⟨F,ab,bt,ca,bin,size,unit,loads,⟨baseA,va,wa,na,oa,sa,ta,ma⟩,⟨vb,wb,nb,high⟩,
    ⟨baseC,vc,wc,nc,oc,sc,tt,mc⟩,onceA,onceC,bands⟩ :=
    traced_mixed_relay_on_rays P r part ac bc cc qa qb qc ra sq none pb tc first second
  by_cases force : forcing G (primalEdges G (support P F))
  · let U := support P F
    refine Or.inl ⟨primalEdges G U,U.nodup_toList.map (fun _ _ h => Subtype.ext (Subtype.ext h)),
      by simpa [primalEdges,U] using size,?_,force⟩
    intro e he
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp he
    exact ⟨a.property,adjacent G a.val⟩
  obtain ⟨bond⟩ := relay_bond_of_failure P r part ac bc cc ra sq separated bin unit loads bands onceA onceC force
  obtain ⟨d,dt,dh,ds,dk,_⟩ := bond.firstCrossings true
  have directed : bond.shore (tail P d) ≠ bond.shore (head P d) := by simp [dt,dh]
  have dcross : bond.shore (left G d) ≠ bond.shore (right G d) := by
    cases color : P.part (src G d) <;> simpa [tail,head,color,ne_comm] using directed
  have unique (e : Edge G) (cross : bond.shore (left G e) ≠ bond.shore (right G e))
      (old : selected P r e) (low : oldEdgeLayer P r e < floor) :
      oldEdgeLayer P r e = bond.firstLayer := by
    have dlow : oldEdgeLayer P r d < floor := by rw [dk]; exact (bond.first e cross old).trans_lt low
    have same := missed_regular_lower_layer_unique P r bin loads proper rootColor wa na wb wc oa oc
      different sa sc ta tt ma (min_le_left _ _) (min_le_right _ _) high bands onceA onceC
      bond.flat cross dcross old ds low dlow
    exact same.trans dk
  obtain ⟨abnd,_,sep⟩ := List.pairwise_append.mp (part.nodup_iff.mpr (faces_nodup G))
  have pA : p.val ∉ A := fun ha => (List.pairwise_append.mp abnd).2.2 _ ha _ pb rfl
  have tA : t.val ∉ A := fun ha => sep _ (List.mem_append_left _ ha) _ tc rfl
  have tB : t.val ∉ B := fun hb => sep _ (List.mem_append_right _ hb) _ tc rfl
  have p1 : c p = 1 := by simp [c,classColor,pA,pb]
  have t2 : c t = 2 := by simp [c,classColor,tA,tB]
  refine Or.inr ⟨F,ab,bt,ca,bin,size,unit,loads,⟨va,wa,na,oa⟩,⟨vb,wb,nb⟩,⟨vc,wc,nc,oc⟩,
    bond,unique,?_,?_⟩
  · intro early
    rcases lower_boundary_below_first_saddle_or_spans P r bond early unique with ordinary|span
    · left
      obtain ⟨below,above⟩ := mixed_interior_shore_one_ring P r part ac bc cc qa qb qc ra sq none pb tc first second
        p1 wa oa onceA loads bond early ordinary
      have pos : 0 < bond.firstLayer := by
        unfold oldEdgeLayer at dk
        unfold selected at ds
        omega
      let k := bond.firstLayer
      obtain ⟨moveA⟩ := ma (k-1) (by omega)
      obtain ⟨moveC⟩ := mc (k-1) (by omega)
      obtain ⟨q,b,aq,armA⟩ := ta k (by omega)
      obtain ⟨z,w',cz,armC⟩ := tt k (by omega)
      have idx : 2*(k-1)+2 = 2*k := by omega
      have finishA := moveA.finishSlot
      have finishC := moveC.finishSlot
      rw [idx] at finishA finishC
      have eqA := Option.some.inj (finishA.symm.trans aq)
      have eqC := Option.some.inj (finishC.symm.trans cz)
      have fins : moveA.finish ≠ moveC.finish := by
        rw [eqA,eqC]
        exact distinct_stopped_source_corners P r different sa sc pos armA armC
      have wr := wc.reverse P r
      have ord : vc.reverse.map (relayRank P r c 2) = List.range' 1 (ca.reverse.length+1) := by
        simpa using oc
      exact ⟨below,above,mixed_lower_pure_at_or_above_first P r proper wa wr oa ord onceA onceC sq
        bond (by omega) below moveA moveC fins⟩
    · exact .inr span
  · intro above
    exact mixed_relay_above_remaining_bands_of_ordered_sources P r part ac bc cc qa qb qc
      ra sq none pb tc first second different c proper p1 t2 wa wb wc oa oc bond loads above

/-- For a missed relay bond whose first crossing lies in the interior
lower range, all of its crossing endpoints lie in two adjacent levels.
The entire old upper disk has one shore value and the strict lower disk
has the root value. -/
theorem mixed_interior_bond_shores
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    {F : Fin n → ℚ} {ab bt ca : List (Edge G)}
    (bond : RelayBond P r A B C F ab bt ca (min (level P r u) (level P r v)))
    (unique : ∀ e : Edge G, bond.shore (left G e) ≠ bond.shore (right G e) → selected P r e →
      oldEdgeLayer P r e < min (level P r u) (level P r v) → oldEdgeLayer P r e = bond.firstLayer)
    (lower : bond.firstLayer+1 < min (level P r u) (level P r v)) :
    let s := bond.shore
    let k := bond.firstLayer
    (∀ e : Edge G, s (left G e) ≠ s (right G e) →
      (k-1 ≤ level P r (src G e) ∧ level P r (src G e) ≤ k) ∧
      (k-1 ≤ level P r (dst G e) ∧ level P r (dst G e) ≤ k)) ∧
    (∀ a b : Face G, 6*k < height P r (corner a) → 6*k < height P r (corner b) → s a = s b) ∧
    (∀ q : Face G, height P r (corner q) < 6*(k-1) → s q = s r) := by
  obtain ⟨e,tE,hE,_,layer,_⟩ := bond.firstCrossings true
  have directed : bond.shore (tail P e) ≠ bond.shore (head P e) := by simp [tE,hE]
  have cross : bond.shore (left G e) ≠ bond.shore (right G e) := by
    cases color : P.part (src G e) <;> simpa [tail,head,color,ne_comm] using directed
  have bounds := lower_bond_boundary_two_old_levels P r bond.nonempty bond.proper bond.insideConnected
    bond.outsideConnected lower cross layer unique
  exact ⟨bounds,fun a b ha hb => mixed_lower_high_shore_constant P r part ac bc cc qa qb qc ra sq none pb tc
    first second (Nat.lt_of_succ_lt lower) (fun d near => ⟨(bounds d near).1.2,(bounds d near).2.2⟩) ha hb,
    fun _ h => mixed_lower_root_shore_constant P r (fun d near => ⟨(bounds d near).1.1,(bounds d near).2.1⟩) h⟩

#print axioms mixed_relay_forces_or_bond
#print axioms mixed_interior_bond_shores
end HeZhang.FacialMap.Sphere.Branch222
