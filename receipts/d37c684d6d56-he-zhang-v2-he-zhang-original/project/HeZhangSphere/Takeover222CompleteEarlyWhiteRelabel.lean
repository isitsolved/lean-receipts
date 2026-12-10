import HeZhangSphere.Takeover222CompleteEarlyWhiteDefect
import HeZhangSphere.Takeover222CompleteUpperShell

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Branch600 Branch330
open private high_join from HeZhangSphere.Takeover222CompleteHighProvenance
open private shell_old_edge_label shell_before_deep_walk shell_faces_join_from_high_vertex face_height_of_high_vertex
  from HeZhangSphere.Takeover222CompleteUpperShell
open private regular_selected_rim_exhaust narrow_seed_no_deep_neighbor
  from HeZhangSphere.Takeover222CompleteLateWhiteRelabel
open private first_strand_center_wedge from HeZhangSphere.RelayNight222MiddleSeeds

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- Clearing the early exterior seed removes all high crossings
while keeping the later integer peak on the nonroot side. -/
theorem GuardedRelayResidual.early_white_clear_successor_seed
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (uv : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w) (white : P.part u = true)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (atFloor : cut.bond.firstLayer = level P r u) (early : level P r u < level P r v)
    {g h : Face G} (gh : g ≠ h) (gHeight : height P r (corner g) = 6*(level P r u+1))
    (hHeight : height P r (corner h) = 6*(level P r u+1))
    (gSide : cut.bond.shore g = !cut.bond.shore r) (hSide : cut.bond.shore h = !cut.bond.shore r)
    (gStrand : Strand P r g (center w)) (hStrand : Strand P r h (corner p))
    (hReg : arity P r h = 1) {x : Fin n} (wedge : HighWedge P r h x)
    {d f : Edge G} (df : d ≠ f) (hd : h ∈ sides d) (hf : h ∈ sides f)
    (both : ∀ z ∈ ({d,f} : Finset (Edge G)), selected P r z ∧ oldEdgeLayer P r z = level P r u+1 ∧
      cut.bond.shore (left G z) ≠ cut.bond.shore (right G z))
    (all : ∀ z : Edge G, selected P r z → oldEdgeLayer P r z = level P r u+1 →
      cut.bond.shore (left G z) ≠ cut.bond.shore (right G z) → z = d ∨ z = f) :
    let S (q : Face G) := if q = h then cut.bond.shore r else cut.bond.shore q
    (∀ e : Edge G, S (left G e) ≠ S (right G e) →
      level P r (src G e) ≤ cut.bond.firstLayer ∧ level P r (dst G e) ≤ cut.bond.firstLayer) ∧
    S t = !S r := by
  classical
  let j := level P r u+1
  let K := 6*j-2
  let D (z : Site G) := K < height P r z
  let s := cut.bond.shore
  let S (q : Face G) := if q = h then s r else s q
  have pos : 0 < j := by dsimp [j]; omega
  have order : height P r (center u) ≤ height P r (center v) := by unfold level at early; omega
  have uLow : height P r (center u) ≤ K := by
    have mod := height_mod P r (center u)
    simp [phase,white] at mod
    dsimp [K,j]; unfold level; omega
  have vHigh : 6*j < height P r (center v) := by
    have mod := height_mod P r (center v)
    dsimp [j]
    unfold level at early ⊢
    cases co : P.part v <;> simp [phase,co] at mod <;> omega
  have K6 : K ≤ 6*j := Nat.sub_le _ _
  obtain ⟨cover,pt,_,tw⟩ := mixed_high_regions_after P r part ac bc cc qa qb qc ra sq none
    pb tc first second uv order uLow
  obtain ⟨strict,_,_,twStrict⟩ := mixed_high_regions_after P r part ac bc cc qa qb qc ra sq none
    pb tc first second uv order (uLow.trans K6)
  have twPath := tw.mpr (K6.trans_lt vHigh)
  have strictTW := twStrict.mpr vHigh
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
  have hToP : Via D (corner h) (corner p) := strand_above P r hStrand (by dsimp [D,K,j]; omega)
  have gToT : Via D (corner g) (corner t) := high_join
    (strand_above P r gStrand (by dsimp [D,K,j]; omega)) (via_symm twPath)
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
  have coverExterior (x : Site G) (hx : 6*j < height P r x) :
      ∃ y : Site G, Via (fun z => 6*j < height P r z) x y ∧ (Via D y (corner p) → y = corner p) := by
    rcases strict x hx with pP|tP|wP
    · exact ⟨corner p,pP,fun _ => rfl⟩
    · exact ⟨corner t,tP,fun bad => (pt (via_symm bad)).elim⟩
    · exact ⟨corner t,high_join wP (via_symm strictTW),fun bad => (pt (via_symm bad)).elim⟩
  have coverMother (x : Site G) (hx : 6*j < height P r x) :
      ∃ y : Site G, Via (fun z => 6*j < height P r z) x y ∧ (Via D y (corner t) → y = corner t) := by
    rcases strict x hx with pP|tP|wP
    · exact ⟨corner p,pP,fun bad => (pt bad).elim⟩
    · exact ⟨corner t,tP,fun _ => rfl⟩
    · exact ⟨corner t,high_join wP (via_symm strictTW),fun _ => rfl⟩
  have uSmall : level P r u < j := by dsimp [j]; omega
  have exteriorShell {f : Face G} (fHeight : height P r (corner f) = 6*j)
      (toP : Via D (corner f) (corner p)) (fHi : ∃ x ∈ f.val, j ≤ level P r x) : S f = s r := by
    have eq := shell_old_edge_label P r uSmall pos none S coverExterior (fun e live _ => wholeRing e live)
      fHeight hHeight toP hToP fHi hiH
    simpa [S] using eq
  have motherShell {f : Face G} (fHeight : height P r (corner f) = 6*j)
      (toT : Via D (corner f) (corner t)) (fHi : ∃ x ∈ f.val, j ≤ level P r x) : S f = !s r := by
    have eq := shell_old_edge_label P r uSmall pos none S coverMother (fun e live _ => wholeRing e live)
      fHeight gHeight toT gToT fHi hiG
    simpa [S,gh,gMark] using eq
  have connNonroot : ConnectedSide (fun q => s q = !s r) := by
    cases sr : s r
    · simpa [s,sr] using cut.bond.insideConnected
    · simpa [s,sr] using cut.bond.outsideConnected
  have connRoot : ConnectedSide (fun q => s q = s r) := by
    cases sr : s r
    · simpa [s,sr] using cut.bond.outsideConnected
    · simpa [s,sr] using cut.bond.insideConnected
  have exteriorDeep {f : Face G} (fDeep : 6*j < height P r (corner f))
      (toP : Via D (corner f) (corner p)) : S f = s r := by
    apply Classical.byContradiction
    intro mark
    have sMark : s f = !s r := by
      have fh : f ≠ h := fun eq => by rw [eq,hHeight] at fDeep; omega
      have disagree : s f ≠ s r := by simpa [S,fh] using mark
      exact (by decide : ∀ a b : Bool, a ≠ b → a = !b) _ _ disagree
    have path := connNonroot g gSide f sMark
    obtain ⟨a,aSide,aHeight,aToP,ahi,z,az,zDeep⟩ := shell_before_deep_walk P r pos path
      (fun hi _ => by dsimp [j] at hi; omega) fDeep toP
    have rSide := exteriorShell aHeight aToP ahi
    by_cases eq : a = h
    · exact (not_lt_of_ge (narrow_seed_no_deep_neighbor P r hHeight wedge hReg (eq ▸ az))) zDeep
    · exact clash ((by simpa [S,eq] using rSide.symm : s r = s a).trans aSide)
  have motherDeep {f : Face G} (fDeep : 6*j < height P r (corner f))
      (toT : Via D (corner f) (corner t)) : S f = !s r := by
    apply Classical.byContradiction
    intro mark
    have fh : f ≠ h := fun eq => by rw [eq,hHeight] at fDeep; omega
    have sRoot : s f = s r := by
      have diff : s f ≠ !s r := by simpa [S,fh] using mark
      exact (by decide : ∀ a b : Bool, a ≠ !b → a = b) _ _ diff
    have path := connRoot r rfl f sRoot
    obtain ⟨a,aSide,aHeight,aToT,ahi,_,_,_⟩ := shell_before_deep_walk P r pos path
      (fun hi _ => by rw [root_height] at hi; omega) fDeep toT
    have eq : S a = s r := by by_cases eq : a = h <;> simp [S,eq,aSide]
    exact clash (eq.symm.trans (motherShell aHeight aToT ahi))
  have labelOf (z : Site G) (f : Face G) (toZ : Via D (corner f) z)
      (existsHigh : ∃ x ∈ f.val, j ≤ level P r x)
      (choice : z = corner p ∨ z = corner t) :
      S f = if z = corner t then !s r else s r := by
    obtain ⟨x,xf,xHigh⟩ := show ∃ y ∈ f.val, j ≤ level P r y from existsHigh
    have fH := face_height_of_high_vertex P r xf xHigh
    rcases choice with rfl|rfl
    · have steps := high_join (via_symm hToP) hToP
      have sep : corner p ≠ corner t := fun eq => pt (eq ▸ steps)
      rw [if_neg sep]
      rcases eq_or_lt_of_le fH with eq|deep
      · exact exteriorShell eq.symm toZ existsHigh
      · exact exteriorDeep deep toZ
    · simp only [if_pos rfl]
      rcases eq_or_lt_of_le fH with eq|deep
      · exact motherShell eq.symm toZ existsHigh
      · exact motherDeep deep toZ
  have sameFromHigh {f g : Face G} {x : Fin n} (xf : x ∈ f.val) (xg : x ∈ g.val)
      (high : j ≤ level P r x) : S f = S g := by
    have path := shell_faces_join_from_high_vertex P r pos xf xg high
    have chosen : ∃ z, (z = corner p ∨ z = corner t) ∧ Via D (corner g) z := by
      rcases cover _ (via_symm path).1 with pP|tP|wP
      · exact ⟨_,.inl rfl,pP⟩
      · exact ⟨_,.inr rfl,tP⟩
      · exact ⟨_,.inr rfl,high_join wP (via_symm twPath)⟩
    obtain ⟨z,k,fromG⟩ := chosen
    exact (labelOf z f (high_join path fromG) ⟨x,xf,high⟩ k).trans (labelOf z g fromG ⟨x,xg,high⟩ k).symm
  refine ⟨?_,?_⟩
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
  · obtain ⟨tSeed,tHeight,tPath⟩ := second.integerArm
    have inT := (via_symm (strand_above P r tPath
      (show 6*j < height P r (corner tSeed) by dsimp [j]; omega))).1
    change 6*j < height P r (corner t) at inT
    have route : Via D (corner t) (corner t) := ⟨K6.trans_lt inT,.refl⟩
    change S t = !S r
    rw [sr]
    exact motherDeep inT route

#print axioms GuardedRelayResidual.early_white_clear_successor_seed

end HeZhang.FacialMap.Sphere.Branch222
