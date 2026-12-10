import HeZhangSphere.Split222RelayBetween

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Branch600 Branch330

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem source_rhombus_old_layer {c : Face G → ZMod 3} {a : ZMod 3}
    (na : (0 : ZMod 3) ≠ a) {p vs es}
    (walk : RelayWalk P r c 0 a r p vs es)
    (order : vs.map (relayRank P r c a) = List.range' 1 (es.length+1))
    {j : ℕ} (move : SourceRhombusOnWalk P r j vs es) :
    move.oldEdge ∈ es ∧ selected P r move.oldEdge ∧ oldEdgeLayer P r move.oldEdge = j+1 := by
  obtain ⟨_,_,_,_,_,state⟩ := source_edge_slot P r na walk order move.oldSlot
  refine ⟨List.mem_iff_getElem?.mpr ⟨_,move.oldSlot⟩,?_⟩
  rcases state with ⟨_,even⟩ | ⟨old,_,layer⟩
  · omega
  · exact ⟨old,by unfold oldEdgeLayer; omega⟩

/-- A flat cut cannot cross consecutive source withdrawals at the relay floor
when the middle walk has no addition with both corners on that floor. -/
theorem no_source_crossing_into_guarded_floor
    {F : Fin n → ℚ} {ab bt ca : List (Edge G)}
    (bin : Binary P F)
    (loads : ∀ e, load P F e = load P (initial P r) e + toggle P r ab e + toggle P r bt e + toggle P r ca e)
    {c : Face G → ZMod 3} (proper : ∀ e, c (left G e) ≠ c (right G e)) (rootColor : c r = 0)
    {a b : ZMod 3} (na : (0 : ZMod 3) ≠ a) (nb : (0 : ZMod 3) ≠ b)
    {p t : Face G} {va vb vc : List (Face G)}
    (wa : RelayWalk P r c 0 a r p va ab) (nda : va.Nodup)
    (wb : RelayWalk P r c a b p t vb bt) (wc : RelayWalk P r c b 0 t r vc ca)
    (oa : va.map (relayRank P r c a) = List.range' 1 (ab.length+1))
    (oc : vc.reverse.map (relayRank P r c b) = List.range' 1 (ca.length+1))
    {u v baseA baseC : Fin n} (different : u ≠ v)
    (stopA : StopsAt P r baseA (center u)) (stopC : StopsAt P r baseC (center v))
    {k : ℕ} (pos : 0 < k) {q z : Face G} {x y : Fin n}
    (armA : Arm P r baseA k q x) (armC : Arm P r baseC k z y)
    (atA : va[2*k]? = some q) (atC : vc.reverse[2*k]? = some z)
    (lower : SourceRhombusOnWalk P r (k-1) va ab) (upper : SourceRhombusOnWalk P r k va ab)
    {allowed : Edge G → Prop}
    (guard : ∀ e ∈ bt, RelayGateAbove P r (k+1) allowed e)
    (allowedOld : ∀ e, allowed e → selected P r e)
    {s : Face G → Bool} {h : ℚ}
    (flat : ∀ e : Edge G, s (left G e) ≠ s (right G e) → F (src G e) = h ∧ F (dst G e) = h)
    (lowCross : s (left G lower.oldEdge) ≠ s (right G lower.oldEdge)) :
    s (left G upper.oldEdge) = s (right G upper.oldEdge) := by
  classical
  by_contra highCross
  obtain ⟨e,on,new,level⟩ := successive_source_crossings_require_middle_addition P r bin loads
    proper rootColor na nb wa nda wb wc oa oc different stopA stopC pos armA armC atA atC
    lower upper flat lowCross highCross
  rcases guard e on with permitted | ⟨g,hg,high⟩
  · exact new (allowedOld e permitted)
  · exact (Nat.lt_irrefl _ <| (level g hg) ▸ high)

/-- A floor withdrawal on a middle walk with the gate property is incident
with one of the two actual saddle centers. -/
theorem guarded_middle_floor_removal {bt : List (Edge G)} {u v : Fin n} {floor : ℕ}
    (guard : ∀ e ∈ bt, RelayGateAbove P r floor
      (fun e => selected P r e ∧ (atVertex u e ∨ atVertex v e)) e)
    {e : Edge G} (on : e ∈ bt) (old : selected P r e) (layer : oldEdgeLayer P r e = floor) :
    atVertex u e ∨ atVertex v e := by
  rcases guard e on with h | ⟨g,hg,high⟩
  · exact h.2
  · have eq := selected_at_height P r old hg
    change height P r (corner g) = 6 * oldEdgeLayer P r e at eq
    omega

private theorem no_guarded_floor_crossing_on_source
    {F : Fin n → ℚ} {ab bt ca : List (Edge G)} (bin : Binary P F)
    (loads : ∀ e, load P F e = load P (initial P r) e + toggle P r ab e + toggle P r bt e + toggle P r ca e)
    {c : Face G → ZMod 3} (proper : ∀ e, c (left G e) ≠ c (right G e)) (rootColor : c r = 0)
    {a b : ZMod 3} (na : (0 : ZMod 3) ≠ a) (nb : (0 : ZMod 3) ≠ b)
    {p t : Face G} {va vb vc : List (Face G)}
    (wa : RelayWalk P r c 0 a r p va ab) (nda : va.Nodup)
    (wb : RelayWalk P r c a b p t vb bt) (wc : RelayWalk P r c b 0 t r vc ca)
    (oa : va.map (relayRank P r c a) = List.range' 1 (ab.length+1))
    (oc : vc.reverse.map (relayRank P r c b) = List.range' 1 (ca.length+1))
    {u v baseA baseC : Fin n} (different : u ≠ v)
    (stopA : StopsAt P r baseA (center u)) (stopC : StopsAt P r baseC (center v))
    {k : ℕ} (pos : 0 < k) {q z : Face G} {x y : Fin n}
    (armA : Arm P r baseA k q x) (armC : Arm P r baseC k z y)
    (atA : va[2*k]? = some q) (atC : vc.reverse[2*k]? = some z)
    (lower : SourceRhombusOnWalk P r (k-1) va ab) (upper : SourceRhombusOnWalk P r k va ab)
    (once : OneRemovalPerLayer P r ab)
    (guard : ∀ e ∈ bt, RelayGateAbove P r (k+1)
      (fun e => selected P r e ∧ (atVertex u e ∨ atVertex v e)) e)
    {s : Face G → Bool} {h : ℚ}
    (flat : ∀ e : Edge G, s (left G e) ≠ s (right G e) → F (src G e) = h ∧ F (dst G e) = h)
    {d : Edge G} (dOn : d ∈ ab) (dOld : selected P r d) (dLayer : oldEdgeLayer P r d = k)
    (dCross : s (left G d) ≠ s (right G d))
    {e : Edge G} (eOld : selected P r e) (eLayer : oldEdgeLayer P r e = k+1)
    (eCross : s (left G e) ≠ s (right G e)) : e ∉ ab := by
  obtain ⟨loOn,loOld,loLayer⟩ := source_rhombus_old_layer P r na wa oa lower
  obtain ⟨hiOn,hiOld,hiLayer⟩ := source_rhombus_old_layer P r na wa oa upper
  have deq : d = lower.oldEdge :=
    once d dOn dOld _ loOn loOld (by change oldEdgeLayer P r d = oldEdgeLayer P r lower.oldEdge; omega)
  intro eOn
  have eeq : e = upper.oldEdge := once e eOn eOld _ hiOn hiOld (eLayer.trans hiLayer.symm)
  exact eCross (eeq ▸ no_source_crossing_into_guarded_floor P r bin loads proper rootColor na nb
    wa nda wb wc oa oc different stopA stopC pos armA armC atA atC lower upper guard
    (fun _ h => h.1) flat (deq ▸ dCross))

/-- A cut that spans the last lower layer and the floor can cross old floor
edges only at the actual saddle centers on the middle walk. -/
theorem spanning_relay_floor_crossing_is_centered
    {A B C : List (List (Fin n))} {F : Fin n → ℚ} {ab bt ca : List (Edge G)}
    (bin : Binary P F)
    (loads : ∀ e, load P F e = load P (initial P r) e + toggle P r ab e + toggle P r bt e + toggle P r ca e)
    {c : Face G → ZMod 3} (proper : ∀ e, c (left G e) ≠ c (right G e)) (rootColor : c r = 0)
    {p t : Face G} {va vb vc : List (Face G)}
    (wa : RelayWalk P r c 0 1 r p va ab) (nda : va.Nodup)
    (wb : RelayWalk P r c 1 2 p t vb bt)
    (wc : RelayWalk P r c 2 0 t r vc ca) (ndc : vc.Nodup)
    (oa : va.map (relayRank P r c 1) = List.range' 1 (ab.length+1))
    (oc : vc.reverse.map (relayRank P r c 2) = List.range' 1 (ca.length+1))
    {u v baseA baseC : Fin n} (diff : u ≠ v)
    (stopA : StopsAt P r baseA (center u)) (stopC : StopsAt P r baseC (center v))
    (traceA : ∀ j < level P r u, ∃ q b, va[2*j]? = some q ∧ Arm P r baseA j q b)
    (traceC : ∀ j < level P r v, ∃ q b, vc.reverse[2*j]? = some q ∧ Arm P r baseC j q b)
    (movesA : ∀ j, j+1 ≤ level P r u → Nonempty (SourceRhombusOnWalk P r j va ab))
    (movesC : ∀ j, j+1 ≤ level P r v → Nonempty (SourceRhombusOnWalk P r j vc.reverse ca.reverse))
    (onceA : OneRemovalPerLayer P r ab) (onceC : OneRemovalPerLayer P r ca)
    (guard : ∀ e ∈ bt, RelayGateAbove P r (min (level P r u) (level P r v))
      (fun e => selected P r e ∧ (atVertex u e ∨ atVertex v e)) e)
    (bond : RelayBond P r A B C F ab bt ca (min (level P r u) (level P r v)))
    (next : bond.firstLayer+1 = min (level P r u) (level P r v))
    {e : Edge G} (cross : bond.shore (left G e) ≠ bond.shore (right G e))
    (old : selected P r e) (layer : oldEdgeLayer P r e = min (level P r u) (level P r v)) :
    e ∈ bt ∧ (atVertex u e ∨ atVertex v e) := by
  classical
  let k := bond.firstLayer
  have loA : k+1 ≤ level P r u := next.trans_le (min_le_left ..)
  have loC : k+1 ≤ level P r v := next.trans_le (min_le_right ..)
  have early : k < min (level P r u) (level P r v) := next ▸ Nat.lt_succ_self _
  obtain ⟨d,dOn,f,fOn,_,_,_,pair⟩ := bond.lowPair early
  obtain ⟨dCross,dOld,dLayer⟩ := (pair d).mpr (.inl rfl)
  obtain ⟨fCross,fOld,fLayer⟩ := (pair f).mpr (.inr rfl)
  have pos : 0 < k := by
    change oldEdgeLayer P r d = k at dLayer
    unfold oldEdgeLayer at dLayer
    unfold selected at dOld
    omega
  obtain ⟨q,x,atA,armA⟩ := traceA k (by omega)
  obtain ⟨z,y,atC,armC⟩ := traceC k (by omega)
  obtain ⟨lowA⟩ := movesA (k-1) (by omega)
  obtain ⟨lowC⟩ := movesC (k-1) (by omega)
  obtain ⟨highA⟩ := movesA k loA
  obtain ⟨highC⟩ := movesC k loC
  have gate := next.symm ▸ guard
  have eLayer : oldEdgeLayer P r e = k+1 := layer.trans next.symm
  have noA := no_guarded_floor_crossing_on_source P r bin loads proper rootColor (by decide) (by decide)
    wa nda wb wc oa oc diff stopA stopC pos armA armC atA atC lowA highA onceA gate bond.flat
    dOn dOld dLayer dCross old eLayer cross
  have reverseLoads (a : Edge G) : load P F a = load P (initial P r) a +
      toggle P r ca.reverse a + toggle P r bt.reverse a + toggle P r ab.reverse a := by
    simp only [toggle,List.mem_reverse]
    simpa only [toggle] using (loads a).trans (by ring :
      _ = load P (initial P r) a + toggle P r ca a + toggle P r bt a + toggle P r ab a)
  have reverseGate : ∀ d ∈ bt.reverse, RelayGateAbove P r (k+1)
      (fun d => selected P r d ∧ (atVertex v d ∨ atVertex u d)) d := by
    intro d on
    rcases gate d (List.mem_reverse.mp on) with ⟨old,atSaddle⟩ | high
    · exact .inl ⟨old,atSaddle.symm⟩
    · exact .inr high
  have noC := no_guarded_floor_crossing_on_source P r bin reverseLoads proper rootColor (by decide) (by decide)
    (wc.reverse P r) (by simpa using ndc) (wb.reverse P r) (wa.reverse P r)
    (by simpa using oc) (by simpa using oa) diff.symm stopC stopA pos armC armA atC
    (by simpa using atA) lowC highC (by simpa [OneRemovalPerLayer] using onceC) reverseGate bond.flat
    (List.mem_reverse.mpr fOn) fOld fLayer fCross old eLayer cross
  have on : e ∈ bt := by
    rcases (relay_crossing P loads bond.flat e cross).mp old with ha|hb|hc
    · exact (noA ha).elim
    · exact hb
    · exact (noC (List.mem_reverse.mpr hc)).elim
  exact ⟨on,guarded_middle_floor_removal P r guard on old layer⟩

/-- A selected edge incident with a mixed saddle identifies a one-third
saddle at the original layer of that edge. -/
theorem mixed_centered_old_third {u w : Fin n} {p : Face G}
    (port : MixedPort P r u p w) {e : Edge G} (atU : atVertex u e) (old : selected P r e) :
    ∃ q : Face G, Third P r q u ∧ height P r (corner q) = 6*oldEdgeLayer P r e := by
  cases port with
  | third L _ _ _ one _ _ _ _ =>
    have eq := selected_at_height P r old (g := left G e) (by simp [sides])
    have flat := one.flat (left G e) (endpoints_on_face atU (by simp [sides]))
    exact ⟨_,one,flat.symm.trans eq⟩
  | twoThirds two _ _ _ _ _ _ _ =>
    exact (two_thirds_center_unselected P r two atU old).elim

private theorem centered_old_layer {u w : Fin n} {p : Face G}
    (port : MixedPort P r u p w) {e : Edge G} (atU : atVertex u e) (old : selected P r e) :
    oldEdgeLayer P r e = level P r u := by
  cases port with
  | @third u w p g L a b d ab ad bd one xi xout ap shared =>
    have eq := selected_at_height P r old (g := left G e) (by simp [sides])
    have flat := one.flat (left G e) (endpoints_on_face atU (by simp [sides]))
    have base := (third_base_levels P r L a one).1
    change height P r (corner (left G e)) = 6*oldEdgeLayer P r e at eq
    omega
  | twoThirds two _ _ _ _ _ _ _ =>
    exact (two_thirds_center_unselected P r two atU old).elim

private theorem centered_old_unique {u w : Fin n} {p : Face G}
    (port : MixedPort P r u p w) {e d : Edge G}
    (atE : atVertex u e) (atD : atVertex u d) (oldE : selected P r e) (oldD : selected P r d) :
    e = d := by
  cases port with
  | third L _ _ _ one _ _ _ _ =>
    exact ((third_center_selected_spoke P r L one _ atE).mp oldE).trans
      ((third_center_selected_spoke P r L one _ atD).mp oldD).symm
  | twoThirds two _ _ _ _ _ _ _ =>
    exact (two_thirds_center_unselected P r two atE oldE).elim

/-- Once a missed floor cut has only centered withdrawals, the two saddles
have the same level and the cut uses their two disjoint spokes in opposite
directions. -/
theorem centered_floor_crossings_form_pair
    {u v w : Fin n} {p t : Face G} (different : u ≠ v)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    {F : Fin n → ℚ} {ab bt ca : List (Edge G)}
    (loads : ∀ e, load P F e = load P (initial P r) e + toggle P r ab e + toggle P r bt e + toggle P r ca e)
    {s : Face G → Bool} {h : ℚ}
    (flat : ∀ e : Edge G, s (left G e) ≠ s (right G e) → F (src G e) = h ∧ F (dst G e) = h)
    {e : Edge G} (cross : s (left G e) ≠ s (right G e)) (old : selected P r e)
    (layer : oldEdgeLayer P r e = min (level P r u) (level P r v))
    (centered : ∀ d : Edge G, s (left G d) ≠ s (right G d) → selected P r d →
      oldEdgeLayer P r d = min (level P r u) (level P r v) → d ∈ bt ∧ (atVertex u d ∨ atVertex v d)) :
    level P r u = level P r v ∧
      ∃ d ∈ bt, ∃ f ∈ bt, atVertex u d ∧ atVertex v f ∧
        (∀ x, ¬(atVertex x d ∧ atVertex x f)) ∧
        s (tail P d) = s (head P f) ∧ s (head P d) = s (tail P f) ∧
        ∀ a : Edge G, (s (left G a) ≠ s (right G a) ∧ selected P r a ∧
          oldEdgeLayer P r a = min (level P r u) (level P r v)) ↔ a = d ∨ a = f := by
  let floor := min (level P r u) (level P r v)
  obtain ⟨a,atA,ahA,ao,al,_⟩ := relay_bond_layer_opposite_removals P r loads flat floor cross old layer true
  obtain ⟨b,atB,ahB,bo,bl,_⟩ := relay_bond_layer_opposite_removals P r loads flat floor cross old layer false
  have directed {d : Edge G} (h : s (tail P d) ≠ s (head P d)) : s (left G d) ≠ s (right G d) := by
    cases col : P.part (src G d) <;> simpa [tail,head,col,ne_comm] using h
  have ac := directed (d := a) (by simp [atA,ahA])
  have bc := directed (d := b) (by simp [atB,ahB])
  have ne : a ≠ b := fun eq => by simp [eq,atB] at atA
  obtain ⟨aOn,aAt⟩ := centered a ac ao al
  obtain ⟨bOn,bAt⟩ := centered b bc bo bl
  have pair (d f : Edge G) (dOn : d ∈ bt) (fOn : f ∈ bt)
      (dAt : atVertex u d) (fAt : atVertex v f)
      (dc : s (left G d) ≠ s (right G d)) (fc : s (left G f) ≠ s (right G f))
      (dOld : selected P r d) (fOld : selected P r f)
      (dl : oldEdgeLayer P r d = floor) (fl : oldEdgeLayer P r f = floor)
      (out : s (tail P d) = s (head P f)) (back : s (head P d) = s (tail P f)) :
      level P r u = level P r v ∧
        ∃ d ∈ bt, ∃ f ∈ bt, atVertex u d ∧ atVertex v f ∧
          (∀ x, ¬(atVertex x d ∧ atVertex x f)) ∧ s (tail P d) = s (head P f) ∧
          s (head P d) = s (tail P f) ∧ ∀ a : Edge G,
            (s (left G a) ≠ s (right G a) ∧ selected P r a ∧ oldEdgeLayer P r a = floor) ↔ a = d ∨ a = f := by
    have same := (centered_old_layer P r first.port dAt dOld).symm.trans
      (dl.trans (fl.symm.trans (centered_old_layer P r second.port fAt fOld)))
    refine ⟨same,d,dOn,f,fOn,dAt,fAt,?_,out,back,?_⟩
    · exact fun _ hx => same_band_mixed_removed_spokes_disjoint P r first second different same
        dAt fAt dOld fOld hx.1 hx.2
    · intro a
      constructor
      · rintro ⟨ac,ao,al⟩
        rcases (centered a ac ao al).2 with au|av
        · exact .inl (centered_old_unique P r first.port au dAt ao dOld)
        · exact .inr (centered_old_unique P r second.port av fAt ao fOld)
      · rintro (rfl|rfl)
        · exact ⟨dc,dOld,dl⟩
        · exact ⟨fc,fOld,fl⟩
  rcases aAt with au|av <;> rcases bAt with bu|bv
  · exact (ne (centered_old_unique P r first.port au bu ao bo)).elim
  · exact pair a b aOn bOn au bv ac bc ao bo al bl (by simp [atA,ahB]) (by simp [ahA,atB])
  · exact pair b a bOn aOn bu av bc ac bo ao bl al (by simp [atB,ahA]) (by simp [ahB,atA])
  · exact (ne (centered_old_unique P r second.port av bv ao bo)).elim

#print axioms no_source_crossing_into_guarded_floor
#print axioms guarded_middle_floor_removal
#print axioms spanning_relay_floor_crossing_is_centered
#print axioms mixed_centered_old_third
#print axioms centered_floor_crossings_form_pair

end HeZhang.FacialMap.Sphere.Branch222
