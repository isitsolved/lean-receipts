import HeZhangSphere.RelayNight222MiddleSpan
import HeZhangSphere.RelayNight222Remaining
import HeZhangSphere.RelayNight222MiddleTrace
import HeZhangSphere.RelayNight222MiddleSource
import HeZhangSphere.Takeover222CompleteRecordedBond

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- Both source departures and the middle cap routes retain the
same pair of seeds on the chosen candidate. -/
def RelayNight222SourcePorts {A B : List (List (Fin n))} (u v w baseA baseC : Fin n)
    (p t : Face G) (va vc : List (Face G)) (ab bt ca : List (Edge G)) : Prop :=
  ∃ seedP seedT, MixedPortSeed P r u p w seedP ∧ MixedPortSeed P r v t w seedT ∧
    RelayNight222SourcePortOnWalk P r baseA u seedP va ab ∧
    RelayNight222SourcePortOnWalk P r baseC v seedT vc.reverse ca.reverse ∧
    MiddleCaps P r (classColor A B) u v w seedP seedT p t bt ∧
    (∀ e ∈ bt, RelayNight222MiddleBand P r u v w p t e)

/-- The same candidate supplies the full original strand prefixes for
its two ordered source walks and the matching middle cap seeds. -/
def RelayNight222SourceOrigins {A B : List (List (Fin n))} (u v w : Fin n)
    (p t : Face G) (va vc : List (Face G)) (ab bt ca : List (Edge G)) : Prop :=
  ∃ baseA baseC seedP seedT,
    MixedPortSeed P r u p w seedP ∧ MixedPortSeed P r v t w seedT ∧
    RelayNight222SourcePortOnWalk P r baseA u seedP va ab ∧
    RelayNight222SourcePortOnWalk P r baseC v seedT vc.reverse ca.reverse ∧
    MiddleCaps P r (classColor A B) u v w seedP seedT p t bt ∧
    (∀ e ∈ ab, RelayNight222SourceOrigin P r u seedP p e) ∧
    (∀ e ∈ ca, RelayNight222SourceOrigin P r v seedT t e)

/-- Source-slot data retained from the exact candidate on which the
matched bond was extracted. -/
structure RelayNight222Sources {A B C : List (List (Fin n))} (u v : Fin n)
    {w : Fin n} {p t : Face G} (cut : GuardedRelayResidual P r A B C u v w p t) where
  baseA : Fin n
  baseC : Fin n
  stopA : StopsAt P r baseA (center u)
  stopC : StopsAt P r baseC (center v)
  traceA : ∀ j < level P r u, ∃ q b, cut.va[2*j]? = some q ∧ Arm P r baseA j q b
  traceC : ∀ j < level P r v, ∃ q b, cut.vc.reverse[2*j]? = some q ∧ Arm P r baseC j q b
  movesA : ∀ j, j+1 ≤ level P r u → Nonempty (SourceRhombusOnWalk P r j cut.va cut.ab)
  movesC : ∀ j, j+1 ≤ level P r v → Nonempty (SourceRhombusOnWalk P r j cut.vc.reverse cut.ca.reverse)
  terminalA : ∀ g, Third P r g u → cut.va[2*level P r u]? = some g
  terminalC : ∀ g, Third P r g v → cut.vc.reverse[2*level P r v]? = some g
  onceA : OneRemovalPerLayer P r cut.ab
  onceC : OneRemovalPerLayer P r cut.ca
  outerA : ∀ e ∈ cut.ab, RelayNight222SourceDetailed P r u p e
  outerC : ∀ e ∈ cut.ca, RelayNight222SourceDetailed P r v t e
  ports : RelayNight222SourcePorts P r (A := A) (B := B) u v w baseA baseC p t
    cut.va cut.vc cut.ab cut.bt cut.ca

section
variable {A B C : List (List (Fin n))}
variable (part : (A ++ B ++ C).Perm G.faces)
variable (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
variable (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
include part ac bc cc qa qb qc


private theorem relay_candidate_with_side_layers (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w) :
    let c := classColor (G := G) A B
    ∃ (f : Fin n → ℚ) (ab bc ca : List (Edge G)), Binary P f ∧
      (support P f).card = 2*A.length+B.length ∧ (∀ g, occupancyQ P f g = 1) ∧
      (∀ e, load P f e = load P (initial P r) e + toggle P r ab e + toggle P r bc e + toggle P r ca e) ∧
      ∃ (baseA baseC : Fin n) (va vc : List (Face G)),
      (RelayWalk P r c 0 1 r p va ab ∧ va.Nodup ∧
        va.map (relayRank P r c 1) = List.range' 1 (ab.length+1) ∧
        StopsAt P r baseA (center u) ∧ (∀ j < level P r u, ∃ z b, va[2*j]? = some z ∧ Arm P r baseA j z b) ∧
        (∀ j, j+1 ≤ level P r u → Nonempty (SourceRhombusOnWalk P r j va ab)) ∧
        (∀ g, Third P r g u → va[2*level P r u]? = some g) ∧
        (∀ e ∈ ab, RelayNight222SourceDetailed P r u p e)) ∧
      (∃ vs, RelayWalk P r c 1 2 p t vs bc ∧ vs.Nodup ∧
        ∀ g ∈ vs, 6*min (level P r u) (level P r v) ≤ height P r (corner g)) ∧
      (RelayWalk P r c 2 0 t r vc ca ∧ vc.Nodup ∧
        vc.reverse.map (relayRank P r c 2) = List.range' 1 (ca.length+1) ∧
        StopsAt P r baseC (center v) ∧ (∀ j < level P r v, ∃ z b, vc.reverse[2*j]? = some z ∧ Arm P r baseC j z b) ∧
        (∀ j, j+1 ≤ level P r v → Nonempty (SourceRhombusOnWalk P r j vc.reverse ca.reverse)) ∧
        (∀ g, Third P r g v → vc.reverse[2*level P r v]? = some g) ∧
        (∀ e ∈ ca, RelayNight222SourceDetailed P r v t e)) ∧
      OneRemovalPerLayer P r ab ∧ OneRemovalPerLayer P r ca ∧
      (∀ e ∈ bc, selected P r e → min (level P r u) (level P r v) ≤
        max (level P r (src G e)) (level P r (dst G e))) ∧
      (min (level P r u) (level P r v) < level P r w →
        ∀ e ∈ bc, RelayGateAbove P r (min (level P r u) (level P r v))
          (fun e => selected P r e ∧ (atVertex u e ∨ atVertex v e)) e) ∧
      RelayCapRoutes P r c u v w p t ab bc ca ∧ MiddleRoute P r u v w p t bc ∧
      RelaySaddleEntries P r u v w p t ab ca ∧
      RelayNight222SourcePorts P r (A := A) (B := B) u v w baseA baseC p t va vc ab bc ca ∧
      RelayNight222SourceOrigins P r (A := A) (B := B) u v w p t va vc ab bc ca ∧
      (∃ outerP outerT innerU innerV : ℕ → Option (Edge G),
        (∀ e ∈ bc, RelayNight222MiddleTrace P r u v w p t outerP outerT innerU innerV e) ∧
        RelayNight222OuterStart P r u w p outerP ∧ RelayNight222OuterStart P r v w t outerT ∧
        RelayNight222SharedStarts P r c 1 2 u v w innerU innerV ∧
        RelayNight222InnerSeed P r u w innerU ∧ RelayNight222InnerSeed P r v w innerV) := by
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
  obtain ⟨baseA,va,ab,pathA,ndA,orderA,onceA,stopA,traceA,movesA,terminalA,outerA,entryA⟩ :=
    mixed_source_walk_with_origin_records P r proper br p1 none portP
  obtain ⟨baseC,vc,ac',pathC,ndC,orderC,onceC,stopC,traceC,movesC,terminalC,outerC,entryC⟩ :=
    mixed_source_walk_with_origin_records P r proper cr t2 none portT
  obtain ⟨vb,bc',pathB,ndB,high,above,clear,wholeRoute,caps,middleBands,provenance⟩ :=
    recorded_mid_walk_with_inner_seeds P r proper (by decide) br cr p1 t2 first second none portP portT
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
  refine ⟨f,ab,bc',ac'.reverse,bin,by omega,?_,toggle',baseA,baseC,va,vc.reverse,⟨pathA,ndA,orderA,stopA,traceA,movesA,terminalA,(fun e h => (outerA e h).1)⟩,
    ⟨vb,pathB,ndB,high⟩,⟨pathCr,revNd,by simpa using orderC,stopC,by simpa using traceC,
      by simpa using movesC,by simpa using terminalC,fun e h => (outerC e (List.mem_reverse.mp h)).1⟩,onceA,?_,above,(fun high e he => clear high unique e he),
    ⟨⟨seedP,seedT,(fun e h => (outerA e h).2.1),(fun e h => (outerC e (List.mem_reverse.mp h)).2.1),caps⟩⟩,
    wholeRoute,⟨⟨seedP,seedT,portP,portT,entryA.seedEdge P r,(entryC.seedEdge P r).reverse P r⟩⟩,
    ⟨seedP,seedT,portP,portT,entryA,by simpa using entryC,caps,middleBands⟩,
    ⟨baseA,baseC,seedP,seedT,portP,portT,entryA,by simpa using entryC,caps,
      (fun e h => (outerA e h).2.2),(fun e h => (outerC e (List.mem_reverse.mp h)).2.2)⟩,
    provenance⟩
  · intro g
    rw [occ,initial_occ]
    exact three_holes P r rp rt pt first.integer second.integer none exactBudget g
  · simpa [OneRemovalPerLayer] using onceC


end

/-- If the exact recorded candidate misses a bond, its first old
crossing is at or above the earlier saddle floor. -/
theorem mixed_relay_forces_or_middle_bond_with_origin_records
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (separated : ¬Disk.AdjacentSquares G)
    (none : saddles P r = ∅)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x))
    {u v w : Fin n} (different : u ≠ v)
    {p t : Face G} (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w) :
    cfSize G (2*A.length+B.length) ∨
    ∃ cut : GuardedRelayResidual P r A B C u v w p t,
      min (level P r u) (level P r v) ≤ cut.bond.firstLayer ∧
      Nonempty (RelayNight222Sources P r u v cut) ∧ FullRelayRecord P r cut ∧
      RelaySaddleEntries P r u v w p t cut.ab cut.ca ∧
      RelayNight222SourceOrigins P r (A := A) (B := B) u v w p t cut.va cut.vc cut.ab cut.bt cut.ca ∧
      ∃ outerP outerT innerU innerV : ℕ → Option (Edge G),
        (∀ e ∈ cut.bt, RelayNight222MiddleTrace P r u v w p t outerP outerT innerU innerV e) ∧
        RelayNight222OuterStart P r u w p outerP ∧ RelayNight222OuterStart P r v w t outerT ∧
        RelayNight222SharedStarts P r (classColor A B) 1 2 u v w innerU innerV ∧
        RelayNight222InnerSeed P r u w innerU ∧ RelayNight222InnerSeed P r v w innerV := by
  classical
  let floor := min (level P r u) (level P r v)
  let c := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  have rootColor : c r = 0 := by simp [c,classColor,ra]
  obtain ⟨F,ab,bt,ca,bin,size,unit,loads,baseA,baseC,va,vc,⟨wa,na,oa,sa,ta,ma,termA,outerA⟩,⟨vb,wb,nb,high⟩,
    ⟨wc,nc,oc,sc,tt,mc,termC,outerC⟩,onceA,onceC,bands,guard,caps,wholeRoute,entries,ports,origins,provenance⟩ :=
    relay_candidate_with_side_layers P r part ac bc cc qa qb qc ra sq none pb tc first second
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
  let cut : GuardedRelayResidual P r A B C u v w p t := by
    refine ⟨F,ab,bt,ca,bin,size,unit,loads,
      va,vb,vc,wa,wb,wc,na,nb,nc,oa,oc,high,guard higher,bond,unique,?_,?_,?_⟩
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
  
  
  have source : RelayNight222Sources P r u v cut :=
    ⟨baseA,baseC,sa,sc,ta,tt,ma,mc,termA,termC,onceA,onceC,outerA,outerC,ports⟩
  have atLeast : floor ≤ cut.bond.firstLayer := by
    by_contra! before
    obtain ⟨next,hit⟩ := cut.below_first_floor_must_span P r part ac bc cc qa qb qc ra sq none
      separated noThree different pb tc first second before
    exact cut.no_spanning_cut_of_source_trace P r part ac bc cc ra different first second
      source.stopA source.stopC source.traceA source.traceC source.movesA source.movesC source.onceA next hit
  exact .inr ⟨cut,atLeast,⟨source⟩,⟨caps,wholeRoute⟩,entries,origins,provenance⟩

theorem mixed_relay_forces_or_middle_bond_with_inner_seeds
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (separated : ¬Disk.AdjacentSquares G)
    (none : saddles P r = ∅)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x))
    {u v w : Fin n} (different : u ≠ v)
    {p t : Face G} (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w) :
    cfSize G (2*A.length+B.length) ∨
    ∃ cut : GuardedRelayResidual P r A B C u v w p t,
      min (level P r u) (level P r v) ≤ cut.bond.firstLayer ∧
      Nonempty (RelayNight222Sources P r u v cut) ∧ FullRelayRecord P r cut ∧
      RelaySaddleEntries P r u v w p t cut.ab cut.ca ∧
      ∃ outerP outerT innerU innerV : ℕ → Option (Edge G),
        (∀ e ∈ cut.bt, RelayNight222MiddleTrace P r u v w p t outerP outerT innerU innerV e) ∧
        RelayNight222OuterStart P r u w p outerP ∧ RelayNight222OuterStart P r v w t outerT ∧
        RelayNight222SharedStarts P r (classColor A B) 1 2 u v w innerU innerV ∧
        RelayNight222InnerSeed P r u w innerU ∧ RelayNight222InnerSeed P r v w innerV := by
  rcases mixed_relay_forces_or_middle_bond_with_origin_records P r part ac bc cc qa qb qc ra sq separated
    none noThree different pb tc first second with done|⟨cut,lower,source,full,entries,_,
      outP,outT,inU,inV,trace,startP,startT,starts,innerU,innerV⟩
  · exact .inl done
  · exact .inr ⟨cut,lower,source,full,entries,outP,outT,inU,inV,trace,startP,startT,starts,innerU,innerV⟩

theorem mixed_relay_forces_or_middle_bond
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (separated : ¬Disk.AdjacentSquares G)
    (none : saddles P r = ∅)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x))
    {u v w : Fin n} (different : u ≠ v)
    {p t : Face G} (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w) :
    cfSize G (2*A.length+B.length) ∨
    ∃ cut : GuardedRelayResidual P r A B C u v w p t,
      min (level P r u) (level P r v) ≤ cut.bond.firstLayer ∧
      Nonempty (RelayNight222Sources P r u v cut) ∧ FullRelayRecord P r cut ∧
      RelaySaddleEntries P r u v w p t cut.ab cut.ca ∧
      ∃ outerP outerT innerU innerV : ℕ → Option (Edge G),
        (∀ e ∈ cut.bt, RelayNight222MiddleTrace P r u v w p t outerP outerT innerU innerV e) ∧
        RelayNight222OuterStart P r u w p outerP ∧ RelayNight222OuterStart P r v w t outerT ∧
        RelayNight222SharedStarts P r (classColor A B) 1 2 u v w innerU innerV := by
  rcases mixed_relay_forces_or_middle_bond_with_inner_seeds P r part ac bc cc qa qb qc ra sq separated
    none noThree different pb tc first second with done|⟨cut,lower,source,full,entries,
      outP,outT,inU,inV,trace,startP,startT,starts,_,_⟩
  · exact .inl done
  · exact .inr ⟨cut,lower,source,full,entries,outP,outT,inU,inV,trace,startP,startT,starts⟩

#print axioms mixed_relay_forces_or_middle_bond_with_origin_records
#print axioms mixed_relay_forces_or_middle_bond_with_inner_seeds
#print axioms mixed_relay_forces_or_middle_bond

end HeZhang.FacialMap.Sphere.Branch222
