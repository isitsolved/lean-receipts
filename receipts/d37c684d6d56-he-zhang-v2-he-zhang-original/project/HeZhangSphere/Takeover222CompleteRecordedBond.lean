import HeZhangSphere.Takeover222CompleteMiddlePorts
import HeZhangSphere.Takeover222CompleteSourceTrace
import HeZhangSphere.Takeover222RelayBuildClosure

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600 Branch330

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- The three real walks use a single chosen outer approach at each
of their integer cap endpoints. -/
structure RelayCapRoutes (c : Face G → ZMod 3) (u v w : Fin n) (p t : Face G) (ab bt ca : List (Edge G)) : Prop where
  sourced : ∃ seedP seedT,
    (∀ e ∈ ab, OuterSourceEdgeWithTip P r u seedP p e) ∧
    (∀ e ∈ ca, OuterSourceEdgeWithTip P r v seedT t e) ∧
    MiddleCaps P r c u v w seedP seedT p t bt

/-- Both actual source paths retain the edge leaving their saddle. -/
structure RelaySaddleEntries (u v w : Fin n) (p t : Face G) (ab ca : List (Edge G)) : Prop where
  entries : ∃ seedP seedT,
    MixedPortSeed P r u p w seedP ∧ MixedPortSeed P r v t w seedT ∧
    SourceSeedEdge P r u seedP ab ∧ SourceSeedEdge P r v seedT ca

theorem SourceSeedEdge.reverse {v : Fin n} {seed : Face G} {es : List (Edge G)}
    (record : SourceSeedEdge P r v seed es) : SourceSeedEdge P r v seed es.reverse := by
  obtain ⟨q,e,mem,sides,new,h⟩ := record
  exact ⟨q,e,List.mem_reverse.mpr mem,sides,new,h⟩

section
variable {A B C : List (List (Fin n))}
variable (part : (A ++ B ++ C).Perm G.faces)
variable (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
variable (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
include part ac bc cc qa qb qc


private theorem relay_candidate_with_middle_provenance (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w) :
    let c := classColor (G := G) A B
    ∃ (f : Fin n → ℚ) (ab bc ca : List (Edge G)), Binary P f ∧
      (support P f).card = 2*A.length+B.length ∧ (∀ g, occupancyQ P f g = 1) ∧
      (∀ e, load P f e = load P (initial P r) e + toggle P r ab e + toggle P r bc e + toggle P r ca e) ∧
      (∃ (base : Fin n) (vs : List (Face G)), RelayWalk P r c 0 1 r p vs ab ∧ vs.Nodup ∧
        vs.map (relayRank P r c 1) = List.range' 1 (ab.length+1) ∧
        StopsAt P r base (center u) ∧ (∀ j < level P r u, ∃ z b, vs[2*j]? = some z ∧ Arm P r base j z b) ∧
        ∀ j, j+1 ≤ level P r u → Nonempty (SourceRhombusOnWalk P r j vs ab)) ∧
      (∃ vs, RelayWalk P r c 1 2 p t vs bc ∧ vs.Nodup ∧
        ∀ g ∈ vs, 6*min (level P r u) (level P r v) ≤ height P r (corner g)) ∧
      (∃ (base : Fin n) (vs : List (Face G)), RelayWalk P r c 2 0 t r vs ca ∧ vs.Nodup ∧
        vs.reverse.map (relayRank P r c 2) = List.range' 1 (ca.length+1) ∧
        StopsAt P r base (center v) ∧ (∀ j < level P r v, ∃ z b, vs.reverse[2*j]? = some z ∧ Arm P r base j z b) ∧
        ∀ j, j+1 ≤ level P r v → Nonempty (SourceRhombusOnWalk P r j vs.reverse ca.reverse)) ∧
      OneRemovalPerLayer P r ab ∧ OneRemovalPerLayer P r ca ∧
      (∀ e ∈ bc, selected P r e → min (level P r u) (level P r v) ≤
        max (level P r (src G e)) (level P r (dst G e))) ∧
      (min (level P r u) (level P r v) < level P r w →
        ∀ e ∈ bc, RelayGateAbove P r (min (level P r u) (level P r v))
          (fun e => selected P r e ∧ (atVertex u e ∨ atVertex v e)) e) ∧
      RelayCapRoutes P r c u v w p t ab bc ca ∧ MiddleRoute P r u v w p t bc ∧
      RelaySaddleEntries P r u v w p t ab ca := by
  classical
  dsimp only
  let c := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  obtain ⟨abnd,_,sep⟩ := List.pairwise_append.mp (part.nodup_iff.mpr (faces_nodup G))
  have pA : p.val ∉ A := fun ha => (List.pairwise_append.mp abnd).2.2 _ ha _ pb rfl
  have tA : t.val ∉ A := fun ha => sep _ (List.mem_append_left _ ha) _ tc rfl
  have tB : t.val ∉ B := fun hb => sep _ (List.mem_append_right _ hb) _ tc rfl
  have r0 : c r = 0 := by simp [c,classColor,ra]
  have p1 : c p = 1 := by simp [c,classColor,pA,pb]
  have t2 : c t = 2 := by simp [c,classColor,tA,tB]
  have br : (1 : ZMod 3) ≠ c r := by rw [r0]; decide
  have cr : (2 : ZMod 3) ≠ c r := by rw [r0]; decide
  obtain ⟨seedP,portP⟩ := first.port.outer_seed P r
  obtain ⟨seedT,portT⟩ := second.port.outer_seed P r
  obtain ⟨baseA,va,ab,pathA,ndA,orderA,onceA,stopA,traceA,movesA,outerA,entryA⟩ :=
    mixed_source_walk_seeded_with_entry P r proper br p1 none portP
  obtain ⟨baseC,vc,ac',pathC,ndC,orderC,onceC,stopC,traceC,movesC,outerC,entryC⟩ :=
    mixed_source_walk_seeded_with_entry P r proper cr t2 none portT
  obtain ⟨vb,bc',pathB,ndB,high,above,clear,provenance,cap⟩ :=
    recorded_mid_walk_seeded P r proper (by decide) br cr p1 t2 first second portP portT
  have pathCr := RelayWalk.reverse P r pathC
  rw [show classColor A B r = 0 from r0] at pathA pathCr
  have revNd : vc.reverse.Nodup := by simpa using ndC
  obtain ⟨f,bin,card,occ,toggle'⟩ := cycle_toggle_walks P r c proper r0 p1 t2 pathA ndA pathB ndB pathCr revNd
  have profile := no_integer_saddle_profile P r part ac bc cc qa qb qc ra sq none
  have old := profile.2.2.2.2
  have unique (x : Fin n) (peak : CenterPeak P r x) : x = w :=
    Finset.card_le_one.mp profile.2.2.2.1 _
      (Finset.mem_filter.mpr ⟨by simp,peak⟩) _
      (Finset.mem_filter.mpr ⟨by simp,first.fractional⟩)
  rw [initial_support] at card
  have exactBudget := old.trans (balanced_sizes part ac bc cc qa qb qc).2.2.symm
  have rp : r ≠ p := fun e => pA (e ▸ ra)
  have rt : r ≠ t := fun e => tA (e ▸ ra)
  have pt : p ≠ t := fun e => tB (e ▸ pb)
  refine ⟨f,ab,bc',ac'.reverse,bin,by omega,?_,toggle',⟨baseA,va,pathA,ndA,orderA,stopA,traceA,movesA⟩,
    ⟨vb,pathB,ndB,high⟩,⟨baseC,vc.reverse,pathCr,revNd,by simpa using orderC,stopC,by simpa using traceC,
      by simpa using movesC⟩,onceA,?_,above,(fun high e he => clear high unique e he),
      ⟨⟨seedP,seedT,outerA,(fun e h => outerC e (List.mem_reverse.mp h)),cap⟩⟩,provenance,⟨⟨seedP,seedT,portP,portT,entryA,entryC.reverse P r⟩⟩⟩
  · intro g
    rw [occ,initial_occ]
    exact three_holes P r rp rt pt first.integer second.integer none exactBudget g
  · simpa [OneRemovalPerLayer] using onceC


end

/-- Geometry retained on the actual three walks of the exact support. -/
structure FullRelayRecord {A B C : List (List (Fin n))} {u v w : Fin n} {p t : Face G}
    (cut : GuardedRelayResidual P r A B C u v w p t) : Prop where
  caps : RelayCapRoutes P r (classColor A B) u v w p t cut.ab cut.bt cut.ca
  route : MiddleRoute P r u v w p t cut.bt

theorem FullRelayRecord.sourceP {A B C : List (List (Fin n))} {u v w : Fin n} {p t : Face G}
    {cut : GuardedRelayResidual P r A B C u v w p t} (record : FullRelayRecord P r cut) :
    ∀ e ∈ cut.ab, OuterSourceEdge P r u p e := by
  obtain ⟨_,_,trace,_,_⟩ := record.caps.sourced
  exact fun e he => (trace e he).1

theorem FullRelayRecord.sourceT {A B C : List (List (Fin n))} {u v w : Fin n} {p t : Face G}
    {cut : GuardedRelayResidual P r A B C u v w p t} (record : FullRelayRecord P r cut) :
    ∀ e ∈ cut.ca, OuterSourceEdge P r v t e := by
  obtain ⟨_,_,_,trace,_⟩ := record.caps.sourced
  exact fun e he => (trace e he).1

theorem FullRelayRecord.middle {A B C : List (List (Fin n))} {u v w : Fin n} {p t : Face G}
    {cut : GuardedRelayResidual P r A B C u v w p t} (record : FullRelayRecord P r cut) :
    ∃ outerP outerT innerU innerV : ℕ → Option (Edge G),
    (∃ g, StrandSlots P r g (corner p) outerP) ∧
    (∃ g, StrandSlots P r g (corner t) outerT) ∧
    (innerU = (fun _ => Option.none) ∨ ∃ g, StrandSlots P r g (center w) innerU) ∧
    (innerV = (fun _ => Option.none) ∨ ∃ g, StrandSlots P r g (center w) innerV) ∧
    ∀ e ∈ cut.bt, MiddleWithdrawalTrace P r u v w p t outerP outerT innerU innerV e ∧
      MiddleAllTrace P r u v w p t e := record.route.withdrawals P r

theorem FullRelayRecord.withdrawals {A B C : List (List (Fin n))} {u v w : Fin n} {p t : Face G}
    {cut : GuardedRelayResidual P r A B C u v w p t} (record : FullRelayRecord P r cut) :
    ∃ outerP outerT innerU innerV : ℕ → Option (Edge G),
      ∀ e ∈ cut.bt, MiddleWithdrawalTrace P r u v w p t outerP outerT innerU innerV e := by
  obtain ⟨a,b,c,d,_,_,_,_,on⟩ := record.middle P r
  exact ⟨a,b,c,d,fun e em => (on e em).1⟩

/-- The exact quota construction uses a middle walk that retains the
origin of all of its withdrawn edges. -/
theorem mixed_relay_forces_or_fully_recorded_entry_bond
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (separated : ¬Disk.AdjacentSquares G)
    (none : saddles P r = ∅) {u v w : Fin n} (different : u ≠ v)
    {p t : Face G} (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w) :
    cfSize G (2*A.length+B.length) ∨
    ∃ cut : GuardedRelayResidual P r A B C u v w p t, FullRelayRecord P r cut ∧ RelaySaddleEntries P r u v w p t cut.ab cut.ca := by
  classical
  let floor := min (level P r u) (level P r v)
  let c := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  have rootColor : c r = 0 := by simp [c,classColor,ra]
  obtain ⟨F,ab,bt,ca,bin,size,unit,loads,⟨baseA,va,wa,na,oa,sa,ta,ma⟩,⟨vb,wb,nb,high⟩,
    ⟨baseC,vc,wc,nc,oc,sc,tt,mc⟩,onceA,onceC,bands,guard,capRoutes,provenance,entries⟩ :=
    relay_candidate_with_middle_provenance P r part ac bc cc qa qb qc ra sq none pb tc first second
  have higher : floor < level P r w := by
    rcases le_total (level P r u) (level P r v) with ordered | reversed
    · simpa [floor,min_eq_left ordered] using
        upper_arm_floor P r (relay_shared_floors P r first second different ordered).1
    · simpa [floor,min_eq_right reversed] using
        upper_arm_floor P r (relay_shared_floors P r second first different.symm reversed).1
  by_cases force : forcing G (primalEdges G (support P F))
  · let U := support P F
    refine .inl ⟨primalEdges G U,U.nodup_toList.map (fun _ _ h => Subtype.ext (Subtype.ext h)),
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
      (old : selected P r e) (low : oldEdgeLayer P r e < floor) : oldEdgeLayer P r e = bond.firstLayer := by
    have dlow : oldEdgeLayer P r d < floor := by rw [dk]; exact (bond.first e cross old).trans_lt low
    have same := missed_regular_lower_layer_unique P r bin loads proper rootColor wa na wb wc oa oc
      different sa sc ta tt (fun j h => ma j h.le) (min_le_left _ _) (min_le_right _ _) high bands onceA onceC
      bond.flat cross dcross old ds low dlow
    exact same.trans dk
  obtain ⟨abnd,_,sep⟩ := List.pairwise_append.mp (part.nodup_iff.mpr (faces_nodup G))
  have pA : p.val ∉ A := fun ha => (List.pairwise_append.mp abnd).2.2 _ ha _ pb rfl
  have tA : t.val ∉ A := fun ha => sep _ (List.mem_append_left _ ha) _ tc rfl
  have tB : t.val ∉ B := fun hb => sep _ (List.mem_append_right _ hb) _ tc rfl
  have p1 : c p = 1 := by simp [c,classColor,pA,pb]
  have t2 : c t = 2 := by simp [c,classColor,tA,tB]
  refine .inr ⟨⟨F,ab,bt,ca,bin,size,unit,loads,va,vb,vc,wa,wb,wc,na,nb,nc,oa,oc,high,guard higher,
    bond,unique,?_,?_,?_⟩,⟨capRoutes,provenance⟩,entries⟩
  · intro early
    rcases lower_relay_boundary_or_first_saddle P r bond early unique with bounded | spanning
    · left
      have upper (e : Edge G) (cross : bond.shore (left G e) ≠ bond.shore (right G e)) :
          level P r (src G e) ≤ bond.firstLayer ∧ level P r (dst G e) ≤ bond.firstLayer :=
        ⟨(bounded e cross).1.2,(bounded e cross).2.2⟩
      obtain ⟨below,above⟩ := mixed_interior_shore_one_ring P r part ac bc cc qa qb qc ra sq none
        pb tc first second p1 wa oa onceA loads bond early upper
      let k := bond.firstLayer
      have pos : 0 < k := by
        change oldEdgeLayer P r d = k at dk
        unfold oldEdgeLayer at dk
        unfold selected at ds
        omega
      obtain ⟨moveA⟩ := ma (k-1) (by omega)
      obtain ⟨moveC⟩ := mc (k-1) (by omega)
      obtain ⟨q,x,atA,armA⟩ := ta k (by omega)
      obtain ⟨z,y,atC,armC⟩ := tt k (by omega)
      have idx : 2*(k-1)+2 = 2*k := by omega
      have finishA := moveA.finishSlot
      have finishC := moveC.finishSlot
      rw [idx] at finishA finishC
      have eqA := Option.some.inj (finishA.symm.trans atA)
      have eqC := Option.some.inj (finishC.symm.trans atC)
      have fins : moveA.finish ≠ moveC.finish := by
        rw [eqA,eqC]
        exact distinct_stopped_source_corners P r different sa sc pos armA armC
      have orderC : vc.reverse.map (relayRank P r c 2) = List.range' 1 (ca.reverse.length+1) := by
        simpa using oc
      exact ⟨below,above,mixed_lower_pure_at_or_above_first P r proper wa (wc.reverse P r)
        oa orderC onceA onceC sq bond (by omega) below moveA moveC fins⟩
    · exact .inr spanning
  · exact mixed_relay_above_remaining_bands_of_ordered_sources P r part ac bc cc qa qb qc
      ra sq none pb tc first second different c proper p1 t2 wa wb wc oa oc bond loads
  · rintro next ⟨e,cross,old,layer⟩
    exact centered_floor_crossings_form_pair P r different first second loads bond.flat cross old layer
      (fun _ dc ds dl => spanning_relay_floor_crossing_is_centered P r bin loads proper rootColor
        wa na wb wc nc oa oc different sa sc ta tt ma mc onceA onceC (guard higher) bond next dc ds dl)


theorem mixed_relay_forces_or_fully_recorded_bond
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (separated : ¬Disk.AdjacentSquares G)
    (none : saddles P r = ∅) {u v w : Fin n} (different : u ≠ v)
    {p t : Face G} (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w) :
    cfSize G (2*A.length+B.length) ∨
    ∃ cut : GuardedRelayResidual P r A B C u v w p t, FullRelayRecord P r cut := by
  rcases mixed_relay_forces_or_fully_recorded_entry_bond P r part ac bc cc qa qb qc ra sq separated none
    different pb tc first second with done|⟨cut,record,_⟩
  · exact .inl done
  · exact .inr ⟨cut,record⟩

theorem mixed_relay_forces_or_recorded_bond
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (separated : ¬Disk.AdjacentSquares G)
    (none : saddles P r = ∅) {u v w : Fin n} (different : u ≠ v)
    {p t : Face G} (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w) :
    cfSize G (2*A.length+B.length) ∨
    ∃ cut : GuardedRelayResidual P r A B C u v w p t,
      ∃ outerP outerT innerU innerV : ℕ → Option (Edge G),
        ∀ e ∈ cut.bt, MiddleWithdrawalTrace P r u v w p t outerP outerT innerU innerV e := by
  rcases mixed_relay_forces_or_fully_recorded_bond P r part ac bc cc qa qb qc ra sq separated none
    different pb tc first second with done|⟨cut,trace⟩
  · exact .inl done
  · exact .inr ⟨cut,trace.withdrawals P r⟩

#print axioms mixed_relay_forces_or_fully_recorded_entry_bond
#print axioms mixed_relay_forces_or_fully_recorded_bond
#print axioms mixed_relay_forces_or_recorded_bond

end HeZhang.FacialMap.Sphere.Branch222
