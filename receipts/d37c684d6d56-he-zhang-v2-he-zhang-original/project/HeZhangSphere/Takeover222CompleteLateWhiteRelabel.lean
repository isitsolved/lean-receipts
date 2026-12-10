import HeZhangSphere.Takeover222CompleteLateWhiteSeeds
import HeZhangSphere.Takeover222CompleteUpperShell

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Branch600 Branch330
open private high_join from HeZhangSphere.Takeover222CompleteHighProvenance
open private high_peak_partition from HeZhangSphere.Takeover222CompleteHighShore
open private shell_old_edge_label shell_before_deep_walk shell_faces_join_from_high_vertex face_height_of_high_vertex
  from HeZhangSphere.Takeover222CompleteUpperShell
open private corner_interior_levels from HeZhangSphere.Takeover222CompleteUpperIndicator
open private upper_path_lower_threshold from HeZhangSphere.Takeover222CompleteLateWhiteComponent
open private first_strand_center_wedge from HeZhangSphere.RelayNight222MiddleSeeds
open private above_iff from HeZhangSphere.Sprint222CommonDifferent

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem regular_selected_rim_exhaust {j : ℕ} {h : Face G} (reg : arity P r h = 1)
    (heightH : height P r (corner h) = 6*j) {d f : Edge G} (df : d ≠ f)
    (dOld : selected P r d) (fOld : selected P r f) (dh : h ∈ sides d) (fh : h ∈ sides f)
    {e : Edge G} (eOld : selected P r e) (eh : h ∈ sides e) : e = d ∨ e = f := by
  obtain ⟨⟨a,_,aUnique⟩,⟨b,_,bUnique⟩⟩ := regular_layer_ports P r reg heightH
  have represented {e : Edge G} (old : selected P r e) (on : h ∈ sides e) : e = a ∨ e = b := by
    have layer : height P r (corner h) = 6*oldEdgeLayer P r e := selected_at_height P r old on
    have band : oldEdgeLayer P r e = j := by omega
    have ep := (old_layer_positive_iff P r j e).mpr ⟨old,band⟩
    have incidence : tail P e = h ∨ head P e = h := by
      cases col : P.part (src G e) <;> simpa [tail,head,sides, col,eq_comm,or_comm] using on
    exact incidence.imp (fun atA => aUnique e ⟨ep,atA⟩) (fun atB => bUnique e ⟨ep,atB⟩)
  rcases represented dOld dh with da|db <;> rcases represented fOld fh with fa|fb
  · exact (df (da.trans fa.symm)).elim
  · simpa [←da,←fb] using represented eOld eh
  · simpa [←fa,←db,or_comm] using represented eOld eh
  · exact (df (db.trans fb.symm)).elim

private theorem narrow_seed_no_deep_neighbor {j : ℕ} {h : Face G} (heightH : height P r (corner h) = 6*j)
    {x : Fin n} (wedge : HighWedge P r h x) (reg : arity P r h = 1)
    {y : Face G} (adj : HeZhang.FacialMap.Sphere.Adjacent h y) :
    height P r (corner y) ≤ 6*j := by
  by_contra! deep
  obtain ⟨d,hd,yd⟩ := adj
  obtain ⟨xh,zh⟩ := dart_ends ((faceOf_eq G).mp hd)
  obtain ⟨zy,xy⟩ := dart_ends ((faceOf_eq G).mp yd)
  have highA := (corner_interior_levels P r xy).1 deep
  have highB := (corner_interior_levels P r zy).1 deep
  have only (a : Fin n) (ah : a ∈ h.val) (high : 6*j < height P r (center a)) : a = x := by
    by_contra ne
    have low := regular_wedge_only_high P r wedge reg a ah ne
    omega
  have eq := (only _ xh highA).trans (only _ zh highB).symm
  exact (G.simple d.val.1).2 (by simpa only [←eq] using adjacent G d)

/-- Clearing the exterior successor seed removes all high edge
crossings. The common center remains on the retained side. -/
theorem GuardedRelayResidual.late_white_clear_successor_seed
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (uv : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w) (white : P.part v = true)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (early : level P r u < cut.bond.firstLayer) (late : cut.bond.firstLayer = level P r v)
    (long : level P r v < level P r w)
    {H : ℕ} (past : height P r (center u) ≤ H) (near : H < 6*cut.bond.firstLayer)
    (mother : ∃ z, (z = corner t ∨ z = center w) ∧ ∀ q, cut.bond.shore q = !cut.bond.shore r →
      Via (fun z => H < height P r z) (corner q) z)
    {g h : Face G} (gh : g ≠ h) (gHeight : height P r (corner g) = 6*(level P r v+1))
    (hHeight : height P r (corner h) = 6*(level P r v+1))
    (gSide : cut.bond.shore g = !cut.bond.shore r) (hSide : cut.bond.shore h = !cut.bond.shore r)
    (gStrand : Strand P r g (center w)) (hStrand : Strand P r h (corner t))
    (hReg : arity P r h = 1) {x : Fin n} (wedge : HighWedge P r h x)
    {d f : Edge G} (df : d ≠ f) (hd : h ∈ sides d) (hf : h ∈ sides f)
    (both : ∀ z ∈ ({d,f} : Finset (Edge G)), selected P r z ∧ oldEdgeLayer P r z = level P r v+1 ∧
      cut.bond.shore (left G z) ≠ cut.bond.shore (right G z))
    (all : ∀ z : Edge G, selected P r z → oldEdgeLayer P r z = level P r v+1 →
      cut.bond.shore (left G z) ≠ cut.bond.shore (right G z) → z = d ∨ z = f) :
    let S (q : Face G) := if q = h then cut.bond.shore r else cut.bond.shore q
    (∀ e : Edge G, S (left G e) ≠ S (right G e) →
      level P r (src G e) ≤ cut.bond.firstLayer ∧ level P r (dst G e) ≤ cut.bond.firstLayer) ∧
      Strict S (!S r) w ∧
    (∀ q, height P r (corner q) = 6*(level P r v+1) →
      (∃ x ∈ q.val, level P r v+1 ≤ level P r x) →
      Via (fun z => 6*(level P r v+1)-2 < height P r z) (corner q) (center w) →
      S q = !S r) := by
  classical
  let j := level P r v+1
  let K := 6*j-2
  let D (z : Site G) := K < height P r z
  let s := cut.bond.shore
  let S (q : Face G) := if q = h then s r else s q
  have pos : 0 < j := by dsimp [j]; omega
  have uLow : height P r (center u) ≤ K := by dsimp [K,j]; unfold level at early late ⊢; omega
  have vLow : height P r (center v) ≤ K := by
    have mod := height_mod P r (center v)
    simp [phase,white] at mod
    dsimp [K,j]; unfold level; omega
  have K6 : K ≤ 6*j := Nat.sub_le _ _
  obtain ⟨cover,pt,pw,tw⟩ := high_peak_partition P r part ac bc cc qa qb qc ra sq none pb tc first second uv uLow vLow
  obtain ⟨strict,_,_,_⟩ := high_peak_partition P r part ac bc cc qa qb qc ra sq none pb tc first second uv
    (uLow.trans K6) (vLow.trans K6)
  obtain ⟨off,_⟩ := cut.late_mother_no_early_source P r part ac bc cc qa qb qc ra sq none
    uv pb tc first second early late.le past near mother
  have sr : S r = s r := by simp [S]
  have hr : h ≠ r := fun eq => by rw [eq,root_height] at hHeight; dsimp [j] at pos; omega
  have clash : s r ≠ !s r := by cases s r <;> decide
  have hMark : s h = !s r := hSide
  have gMark : s g = !s r := gSide
  have atD := both d (by simp)
  have atF := both f (by simp)
  have faceAgree (e : Edge G) (hit : h ∈ sides e)
      (cross : s (left G e) ≠ s (right G e)) : S (left G e) = S (right G e) := by
    rw [sides,Finset.mem_insert,Finset.mem_singleton] at hit
    rcases hit with eq|eq
    · rw [←eq,hMark] at cross
      have opposite := (by decide : ∀ a b : Bool, (!a) ≠ b → b = a) _ _ cross
      simp [S,←eq,opposite]
    · rw [←eq,hMark] at cross
      have opposite := (by decide : ∀ a b : Bool, b ≠ (!a) → b = a) _ _ cross
      simp [S,←eq,opposite]
  have wholeRing (e : Edge G) (ep : 0 < load P (layerPotential P r j) e) : S (left G e) = S (right G e) := by
    obtain ⟨old,band⟩ := (old_layer_positive_iff P r j e).mp ep
    by_cases hit : h ∈ sides e
    · rcases regular_selected_rim_exhaust P r hReg hHeight df atD.1 atF.1 hd hf old hit with rfl|rfl
      · exact faceAgree _ hd atD.2.2
      · exact faceAgree _ hf atF.2.2
    · by_cases cross : s (left G e) ≠ s (right G e)
      · rcases all e old band cross with rfl|rfl
        · exact (hit hd).elim
        · exact (hit hf).elim
      · have wl : left G e ≠ h := fun eq => hit (by simp [sides,eq])
        have wr : right G e ≠ h := fun eq => hit (by simp [sides,eq])
        simpa [S,wl,wr] using not_ne_iff.mp cross
  have hToT : Via D (corner h) (corner t) := strand_above P r hStrand (by dsimp [D,K,j]; omega)
  have gToW : Via D (corner g) (center w) := strand_above P r gStrand (by dsimp [D,K,j]; omega)
  have hiH : ∃ z ∈ h.val, j ≤ level P r z := by
    refine ⟨x,wedge.onFace,?_⟩
    have hi := wedge.high
    unfold level
    dsimp [j] at *
    omega
  obtain ⟨y,gWedge⟩ := first_strand_center_wedge P r gStrand
  have hiG : ∃ z ∈ g.val, j ≤ level P r z := by
    refine ⟨y,gWedge.onFace,?_⟩
    have hi := gWedge.high
    unfold level
    dsimp [j] at *
    omega
  have coverT (x : Site G) (hx : 6*j < height P r x) :
      ∃ y : Site G, Via (fun z => 6*j < height P r z) x y ∧ (Via D y (corner t) → y = corner t) := by
    rcases strict x hx with pP|tP|wP
    · exact ⟨corner p,pP,fun bad => (pt bad).elim⟩
    · exact ⟨corner t,tP,fun _ => rfl⟩
    · exact ⟨center w,wP,fun bad => (tw (via_symm bad)).elim⟩
  have coverW (x : Site G) (hx : 6*j < height P r x) :
      ∃ y : Site G, Via (fun z => 6*j < height P r z) x y ∧ (Via D y (center w) → y = center w) := by
    rcases strict x hx with pP|tP|wP
    · exact ⟨corner p,pP,fun bad => (pw bad).elim⟩
    · exact ⟨corner t,tP,fun bad => (tw bad).elim⟩
    · exact ⟨center w,wP,fun _ => rfl⟩
  have vSmall : level P r v < j := by dsimp [j]; omega
  have tShell {f : Face G} (fHeight : height P r (corner f) = 6*j)
      (toT : Via D (corner f) (corner t)) (fHi : ∃ x ∈ f.val, j ≤ level P r x) : S f = s r := by
    have eq := shell_old_edge_label P r vSmall pos none S coverT (fun e live _ => wholeRing e live)
      fHeight hHeight toT hToT fHi hiH
    simpa [S] using eq
  have wShell {f : Face G} (fHeight : height P r (corner f) = 6*j)
      (toW : Via D (corner f) (center w)) (fHi : ∃ x ∈ f.val, j ≤ level P r x) : S f = !s r := by
    have eq := shell_old_edge_label P r vSmall pos none S coverW (fun e live _ => wholeRing e live)
      fHeight gHeight toW gToW fHi hiG
    simpa [S,gh,gMark] using eq
  have connNonroot : ConnectedSide (fun q => s q = !s r) := by
    cases sr : s r
    · simpa [s,sr] using cut.bond.insideConnected
    · simpa [s,sr] using cut.bond.outsideConnected
  have connRoot : ConnectedSide (fun q => s q = s r) := by
    cases sr : s r
    · simpa [s,sr] using cut.bond.outsideConnected
    · simpa [s,sr] using cut.bond.insideConnected
  have tDeep {f : Face G} (fDeep : 6*j < height P r (corner f))
      (toT : Via D (corner f) (corner t)) : S f = s r := by
    apply Classical.byContradiction
    intro mark
    have sMark : s f = !s r := by
      have fh : f ≠ h := fun eq => by rw [eq,hHeight] at fDeep; omega
      have disagree : s f ≠ s r := by simpa [S,fh] using mark
      exact (by decide : ∀ a b : Bool, a ≠ b → a = !b) _ _ disagree
    have path := connNonroot g gSide f sMark
    obtain ⟨a,aSide,aHeight,aToT,ahi,z,az,zDeep⟩ := shell_before_deep_walk P r pos path
      (fun hi _ => by dsimp [j] at hi; omega) fDeep toT
    have rSide := tShell aHeight aToT ahi
    by_cases eq : a = h
    · exact (not_lt_of_ge (narrow_seed_no_deep_neighbor P r hHeight wedge hReg (eq ▸ az))) zDeep
    · exact clash ((by simpa [S,eq] using rSide.symm : s r = s a).trans aSide)
  have wDeep {f : Face G} (fDeep : 6*j < height P r (corner f))
      (toW : Via D (corner f) (center w)) : S f = !s r := by
    apply Classical.byContradiction
    intro mark
    have fh : f ≠ h := fun eq => by rw [eq,hHeight] at fDeep; omega
    have sRoot : s f = s r := by
      have diff : s f ≠ !s r := by simpa [S,fh] using mark
      exact (by decide : ∀ a b : Bool, a ≠ !b → a = b) _ _ diff
    have path := connRoot r rfl f sRoot
    obtain ⟨a,aSide,aHeight,aToW,ahi,_,_,_⟩ := shell_before_deep_walk P r pos path
      (fun hi _ => by rw [root_height] at hi; omega) fDeep toW
    have eq : S a = s r := by by_cases eq : a = h <;> simp [S,eq,aSide]
    exact clash (eq.symm.trans (wShell aHeight aToW ahi))
  have labelOf (z : Site G) (f : Face G) (toZ : Via D (corner f) z)
      (existsHigh : ∃ x ∈ f.val, j ≤ level P r x)
      (choice : z = corner p ∨ z = corner t ∨ z = center w) :
      S f = if z = center w then !s r else s r := by
    obtain ⟨x,xf,xHigh⟩ := show ∃ y ∈ f.val, j ≤ level P r y from existsHigh
    have fH := face_height_of_high_vertex P r xf xHigh
    rcases choice with rfl|rfl|rfl
    · have apart : corner p ≠ center w := by simp
      have root : s f = s r := by
        apply Classical.byContradiction
        intro different
        have mark := (by decide : ∀ a b : Bool, a ≠ b → a = !b) _ _ different
        have hK : H ≤ K := by dsimp [K,j]; omega
        exact off f mark (upper_path_lower_threshold P r hK toZ)
      by_cases eq : f = h <;> simp [S,eq,root,apart]
    · have apart : corner t ≠ center w := by simp
      rw [if_neg apart]
      rcases eq_or_lt_of_le fH with eq|deep
      · exact tShell eq.symm toZ existsHigh
      · exact tDeep deep toZ
    · simp only [if_pos rfl]
      rcases eq_or_lt_of_le fH with eq|deep
      · exact wShell eq.symm toZ existsHigh
      · exact wDeep deep toZ
  have sameFromHigh {f g : Face G} {x : Fin n} (xf : x ∈ f.val) (xg : x ∈ g.val)
      (high : j ≤ level P r x) : S f = S g := by
    have path := shell_faces_join_from_high_vertex P r pos xf xg high
    have chosen : ∃ z, (z = corner p ∨ z = corner t ∨ z = center w) ∧ Via D (corner g) z := by
      rcases cover _ (via_symm path).1 with pP|tP|wP
      · exact ⟨_,.inl rfl,pP⟩
      · exact ⟨_,.inr (.inl rfl),tP⟩
      · exact ⟨_,.inr (.inr rfl),wP⟩
    obtain ⟨z,k,fromG⟩ := chosen
    exact (labelOf z f (high_join path fromG) ⟨x,xf,high⟩ k).trans (labelOf z g fromG ⟨x,xg,high⟩ k).symm
  refine ⟨?_,?_,?_⟩
  · intro e cross
    obtain ⟨el,er⟩ := side_contains (show left G e ∈ sides e by simp [sides])
    obtain ⟨fl,fr⟩ := side_contains (show right G e ∈ sides e by simp [sides])
    refine ⟨?_,?_⟩
    · apply Nat.le_of_not_gt
      intro high
      exact cross (sameFromHigh el fl (by dsimp [j]; omega))
    · apply Nat.le_of_not_gt
      intro high
      exact cross (sameFromHigh er fr (by dsimp [j]; omega))
  · intro f wf
    have wl : j ≤ level P r w := by dsimp [j]; omega
    have fHigh := face_height_of_high_vertex P r wf wl
    have wHigh : D (center w) := by dsimp [D,K]; unfold level at wl; omega
    have path : Via D (corner f) (center w) := ⟨by dsimp [D,K]; omega,.single
      ⟨Spoke.out wf,by dsimp [D,K]; omega,wHigh⟩⟩
    have eq := labelOf (center w) f path ⟨w,wf,wl⟩ (.inr (.inr rfl))
    simpa [sr] using eq
  · intro f fh hi route
    change S f = !S r
    exact (wShell fh route hi).trans (congrArg (fun b : Bool => !b) sr.symm)

#print axioms GuardedRelayResidual.late_white_clear_successor_seed

end HeZhang.FacialMap.Sphere.Branch222
