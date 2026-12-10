import HeZhangSphere.Takeover222RelayBuildGate
import HeZhangSphere.Branch222MatchedReduction
import HeZhangSphere.Branch222RelayFronts
import HeZhangSphere.Split222RelayBelow
import HeZhangSphere.Split222RelayBetweenCentered

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Branch600 Branch330

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- The exact shared-peak candidate and a matched omission of its support,
with the cut restrictions supplied by its actual traced walks. -/
structure GuardedRelayResidual (A B C : List (List (Fin n))) (u v w : Fin n)
    (p t : Face G) where
  F : Fin n → ℚ
  ab : List (Edge G)
  bt : List (Edge G)
  ca : List (Edge G)
  binary : Binary P F
  size : (support P F).card = 2*A.length+B.length
  unit : ∀ g, occupancyQ P F g = 1
  loads : ∀ e, load P F e = load P (initial P r) e + toggle P r ab e + toggle P r bt e + toggle P r ca e
  va : List (Face G)
  vb : List (Face G)
  vc : List (Face G)
  walkA : RelayWalk P r (classColor A B) 0 1 r p va ab
  walkB : RelayWalk P r (classColor A B) 1 2 p t vb bt
  walkC : RelayWalk P r (classColor A B) 2 0 t r vc ca
  simpleA : va.Nodup
  simpleB : vb.Nodup
  simpleC : vc.Nodup
  orderA : va.map (relayRank P r (classColor A B) 1) = List.range' 1 (ab.length+1)
  orderC : vc.reverse.map (relayRank P r (classColor A B) 2) = List.range' 1 (ca.length+1)
  middleHeight : ∀ q ∈ vb, 6*min (level P r u) (level P r v) ≤ height P r (corner q)
  gate : ∀ e ∈ bt,
    RelayGateAbove P r (min (level P r u) (level P r v))
      (fun e => selected P r e ∧ (atVertex u e ∨ atVertex v e)) e
  bond : RelayBond P r A B C F ab bt ca (min (level P r u) (level P r v))
  lowerUnique : ∀ e : Edge G, bond.shore (left G e) ≠ bond.shore (right G e) → selected P r e →
    oldEdgeLayer P r e < min (level P r u) (level P r v) → oldEdgeLayer P r e = bond.firstLayer
  lowerShore : bond.firstLayer < min (level P r u) (level P r v) →
    ((∀ g : Face G, height P r (corner g) < 6*bond.firstLayer → bond.shore g = bond.shore r) ∧
      (∀ g : Face G, 6*bond.firstLayer < height P r (corner g) → bond.shore g = !bond.shore r) ∧
      (∀ x : Fin n, Strict bond.shore (!bond.shore r) x → bond.firstLayer ≤ level P r x)) ∨
    (bond.firstLayer+1 = min (level P r u) (level P r v) ∧ ∃ e : Edge G,
      bond.shore (left G e) ≠ bond.shore (right G e) ∧ selected P r e ∧
        oldEdgeLayer P r e = min (level P r u) (level P r v))
  upperBands : max (level P r u) (level P r v) < bond.firstLayer →
    6*bond.firstLayer < height P r (corner p) ∨ 6*bond.firstLayer < height P r (corner t) ∨
    bond.firstLayer < level P r w ∨ (bond.firstLayer = level P r w ∧ P.part w = true)
  spanningPair : bond.firstLayer+1 = min (level P r u) (level P r v) →
    (∃ e : Edge G, bond.shore (left G e) ≠ bond.shore (right G e) ∧ selected P r e ∧
      oldEdgeLayer P r e = min (level P r u) (level P r v)) →
    level P r u = level P r v ∧
      ∃ d ∈ bt, ∃ f ∈ bt, atVertex u d ∧ atVertex v f ∧
        (∀ x, ¬(atVertex x d ∧ atVertex x f)) ∧
        bond.shore (tail P d) = bond.shore (head P f) ∧
        bond.shore (head P d) = bond.shore (tail P f) ∧
        ∀ a : Edge G, (bond.shore (left G a) ≠ bond.shore (right G a) ∧ selected P r a ∧
          oldEdgeLayer P r a = min (level P r u) (level P r v)) ↔ a = d ∨ a = f

/-- Use the terminal source rhombi and guarded middle walk to build a
single exact support, then extract the cut data from that same support. -/
theorem mixed_relay_forces_or_guarded_bond
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (separated : ¬Disk.AdjacentSquares G)
    (none : saddles P r = ∅) {u v w : Fin n} (different : u ≠ v)
    {p t : Face G} (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w) :
    cfSize G (2*A.length+B.length) ∨ Nonempty (GuardedRelayResidual P r A B C u v w p t) := by
  classical
  let floor := min (level P r u) (level P r v)
  let c := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  have rootColor : c r = 0 := by simp [c,classColor,ra]
  obtain ⟨F,ab,bt,ca,bin,size,unit,loads,⟨baseA,va,wa,na,oa,sa,ta,ma⟩,⟨vb,wb,nb,high⟩,
    ⟨baseC,vc,wc,nc,oc,sc,tt,mc⟩,onceA,onceC,bands,guard⟩ :=
    traced_mixed_relay_with_terminal_rhombi P r part ac bc cc qa qb qc ra sq none pb tc first second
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
    bond,unique,?_,?_,?_⟩⟩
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

/-- Below unequal saddles, every crossing stays at or below the first
crossed original layer. -/
theorem GuardedRelayResidual.lower_shore_of_unequal_saddles
    {A B C : List (List (Fin n))} {u v w : Fin n} {p t : Face G}
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (unequal : level P r u ≠ level P r v)
    (early : cut.bond.firstLayer < min (level P r u) (level P r v)) :
    let s := cut.bond.shore
    let k := cut.bond.firstLayer
    (∀ e : Edge G, s (left G e) ≠ s (right G e) →
      (k-1 ≤ level P r (src G e) ∧ level P r (src G e) ≤ k) ∧
      (k-1 ≤ level P r (dst G e) ∧ level P r (dst G e) ≤ k)) ∧
    (∀ g : Face G, height P r (corner g) < 6*k → s g = s r) ∧
    (∀ g : Face G, 6*k < height P r (corner g) → s g = !s r) ∧
    (∀ x : Fin n, Strict s (!s r) x → k ≤ level P r x) := by
  have noSpan (next : cut.bond.firstLayer+1 = min (level P r u) (level P r v))
      (hit : ∃ e : Edge G, cut.bond.shore (left G e) ≠ cut.bond.shore (right G e) ∧
        selected P r e ∧ oldEdgeLayer P r e = min (level P r u) (level P r v)) : False :=
    unequal (cut.spanningPair next hit).1
  have bounds := (lower_relay_boundary_or_first_saddle P r cut.bond early cut.lowerUnique).resolve_right
    (fun ⟨next,hit⟩ => noSpan next hit)
  exact ⟨bounds,(cut.lowerShore early).resolve_right (fun ⟨next,hit⟩ => noSpan next hit)⟩

/-- A guarded spanning omission exhausts the two root rays with one-third
saddles. It leaves no original fan at or above their layer. -/
theorem GuardedRelayResidual.no_fan_above_spanning_floor
    {A B C : List (List (Fin n))} {u v w : Fin n} {p t : Face G}
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (different : u ≠ v) (sq : r.val.length = 4)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (next : cut.bond.firstLayer+1 = min (level P r u) (level P r v))
    (hit : ∃ e : Edge G, cut.bond.shore (left G e) ≠ cut.bond.shore (right G e) ∧
      selected P r e ∧ oldEdgeLayer P r e = min (level P r u) (level P r v)) :
    ∀ {g : Face G} {x : Fin n}, 6*min (level P r u) (level P r v) ≤ height P r (corner g) →
      ¬Fan P r g x := by
  obtain ⟨_,d,_,f,_,du,fv,_,_,_,pair⟩ := cut.spanningPair next hit
  obtain ⟨_,dOld,dLayer⟩ := (pair d).mpr (.inl rfl)
  obtain ⟨_,fOld,fLayer⟩ := (pair f).mpr (.inr rfl)
  obtain ⟨q,hq,qHeight⟩ := mixed_centered_old_third P r first.port du dOld
  obtain ⟨z,hz,zHeight⟩ := mixed_centered_old_third P r second.port fv fOld
  rw [dLayer] at qHeight
  rw [fLayer] at zHeight
  exact relay_pair_of_third_stops_no_fan P r different sq hq hz qHeight zHeight

/-- The matched reduction with the guarded shared-peak residual exposed
directly to the quota assembly. -/
theorem exact_or_guarded_matched_bonds {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2) :
    cfSize G (2*A.length+B.length) ∨
    (¬Disk.AdjacentSquares G ∧
      (¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧ largeShore R ∧ largeShore (fun x => !R x)) ∧
      ∃ (Q : Bipartition G) (a : Face G), a.val ∈ A ∧ a.val.length = 4 ∧
        (SimultaneousIntegerBond Q a ∨ (saddles Q a = ∅ ∧
          ∃ (u v w : Fin n) (p t : Face G), u ≠ v ∧ p.val ∈ B ∧ t.val ∈ C ∧
            MixedExit Q a u p w ∧ MixedExit Q a v t w ∧
              Nonempty (GuardedRelayResidual Q a A B C u v w p t)))) := by
  rcases exact_or_two_matched_bonds part ac bc cc qa qb qc with done | ⟨sep,noThree,Q,a,ra,sq,branch⟩
  · exact .inl done
  rcases branch with integer | ⟨none,u,v,w,p,t,uv,pb,tc,first,second,_⟩
  · exact .inr ⟨sep,noThree,Q,a,ra,sq,.inl integer⟩
  rcases mixed_relay_forces_or_guarded_bond Q a part ac bc cc qa qb qc ra sq sep none uv pb tc first second with done | cut
  · exact .inl done
  · exact .inr ⟨sep,noThree,Q,a,ra,sq,.inr ⟨none,u,v,w,p,t,uv,pb,tc,first,second,cut⟩⟩

#print axioms mixed_relay_forces_or_guarded_bond
#print axioms GuardedRelayResidual.lower_shore_of_unequal_saddles
#print axioms GuardedRelayResidual.no_fan_above_spanning_floor
#print axioms exact_or_guarded_matched_bonds

end HeZhang.FacialMap.Sphere.Branch222
