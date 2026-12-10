import HeZhangSphere.Branch222FractionalCutAbove
import HeZhangSphere.Branch222FractionalCut
import HeZhangSphere.Branch222FractionalCutRays

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600 Branch330
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)
variable {A B C : List (List (Fin n))}
variable (part : (A ++ B ++ C).Perm G.faces)
variable (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
variable (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
include part ac bc cc qa qb qc

/-- There is at most one withdrawn old selected edge in each original layer. -/
def OneRemovalPerLayer (es : List (Edge G)) : Prop :=
  ∀ e ∈ es, selected P r e → ∀ d ∈ es, selected P r d →
    max (level P r (src G e)) (level P r (dst G e)) =
      max (level P r (src G d)) (level P r (dst G d)) → e = d

/-- The mixed relay can use the full traced AB and CA walks, with one
removed edge per old integer layer on either source arm. -/
theorem traced_mixed_relay_with_terminal_rhombi (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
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
          (fun e => selected P r e ∧ (atVertex u e ∨ atVertex v e)) e) := by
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
  obtain ⟨baseA,va,ab,pathA,ndA,orderA,onceA,stopA,traceA,movesA⟩ := mixed_source_walk_on_ray P r proper br p1 none first.port
  obtain ⟨baseC,vc,ac',pathC,ndC,orderC,onceC,stopC,traceC,movesC⟩ := mixed_source_walk_on_ray P r proper cr t2 none second.port
  obtain ⟨vb,bc',pathB,ndB,high,above,clear⟩ := relay_via_peak_walk_above P r proper (by decide) br cr p1 t2 first second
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
      by simpa using movesC⟩,onceA,?_,above,fun high e he => clear high unique e he⟩
  · intro g
    rw [occ,initial_occ]
    exact three_holes P r rp rt pt first.integer second.integer none exactBudget g
  · simpa [OneRemovalPerLayer] using onceC

/-- The mixed relay can use the full traced AB and CA walks, with one
removed edge per old integer layer on either source arm. -/
theorem traced_mixed_relay_on_rays (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w) :
    let c := classColor (G := G) A B
    ∃ (f : Fin n → ℚ) (ab bc ca : List (Edge G)), Binary P f ∧
      (support P f).card = 2*A.length+B.length ∧ (∀ g, occupancyQ P f g = 1) ∧
      (∀ e, load P f e = load P (initial P r) e + toggle P r ab e + toggle P r bc e + toggle P r ca e) ∧
      (∃ (base : Fin n) (vs : List (Face G)), RelayWalk P r c 0 1 r p vs ab ∧ vs.Nodup ∧
        vs.map (relayRank P r c 1) = List.range' 1 (ab.length+1) ∧
        StopsAt P r base (center u) ∧ (∀ j < level P r u, ∃ z b, vs[2*j]? = some z ∧ Arm P r base j z b) ∧
        ∀ j, j+1 < level P r u → Nonempty (SourceRhombusOnWalk P r j vs ab)) ∧
      (∃ vs, RelayWalk P r c 1 2 p t vs bc ∧ vs.Nodup ∧
        ∀ g ∈ vs, 6*min (level P r u) (level P r v) ≤ height P r (corner g)) ∧
      (∃ (base : Fin n) (vs : List (Face G)), RelayWalk P r c 2 0 t r vs ca ∧ vs.Nodup ∧
        vs.reverse.map (relayRank P r c 2) = List.range' 1 (ca.length+1) ∧
        StopsAt P r base (center v) ∧ (∀ j < level P r v, ∃ z b, vs.reverse[2*j]? = some z ∧ Arm P r base j z b) ∧
        ∀ j, j+1 < level P r v → Nonempty (SourceRhombusOnWalk P r j vs.reverse ca.reverse)) ∧
      OneRemovalPerLayer P r ab ∧ OneRemovalPerLayer P r ca ∧
      (∀ e ∈ bc, selected P r e → min (level P r u) (level P r v) ≤
        max (level P r (src G e)) (level P r (dst G e))) := by
  obtain ⟨f,ab,bt,ca,bin,cost,unit,loads,⟨baseA,va,walkA,ndA,orderA,stopA,traceA,moveA⟩,
    middle,⟨baseC,vc,walkC,ndC,orderC,stopC,traceC,moveC⟩,onceA,onceC,above,_⟩ :=
    traced_mixed_relay_with_terminal_rhombi P r part ac bc cc qa qb qc ra sq none pb tc first second
  exact ⟨f,ab,bt,ca,bin,cost,unit,loads,⟨baseA,va,walkA,ndA,orderA,stopA,traceA,fun j h => moveA j h.le⟩,
    middle,⟨baseC,vc,walkC,ndC,orderC,stopC,traceC,fun j h => moveC j h.le⟩,onceA,onceC,above⟩


theorem traced_mixed_relay_construction (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w) :
    let c := classColor (G := G) A B
    ∃ (f : Fin n → ℚ) (ab bc ca : List (Edge G)), Binary P f ∧
      (support P f).card = 2*A.length+B.length ∧ (∀ g, occupancyQ P f g = 1) ∧
      (∀ e, load P f e = load P (initial P r) e + toggle P r ab e + toggle P r bc e + toggle P r ca e) ∧
      (∃ vs, RelayWalk P r c 0 1 r p vs ab ∧ vs.Nodup ∧
        vs.map (relayRank P r c 1) = List.range' 1 (ab.length+1)) ∧
      (∃ vs, RelayWalk P r c 1 2 p t vs bc ∧ vs.Nodup) ∧
      (∃ vs, RelayWalk P r c 2 0 t r vs ca ∧ vs.Nodup ∧
        vs.reverse.map (relayRank P r c 2) = List.range' 1 (ca.length+1)) ∧
      OneRemovalPerLayer P r ab ∧ OneRemovalPerLayer P r ca ∧
      (∀ e ∈ bc, selected P r e → min (level P r u) (level P r v) ≤
        max (level P r (src G e)) (level P r (dst G e))) := by
  obtain ⟨f,ab,bc',ca,bin,card,unit,loads,⟨_,va,pathA,ndA,orderA,_,_,_⟩,⟨vb,pathB,ndB,_⟩,
    ⟨_,vc,pathC,ndC,orderC,_,_,_⟩,oneA,oneC,above⟩ :=
    traced_mixed_relay_on_rays P r part ac bc cc qa qb qc ra sq none pb tc first second
  exact ⟨f,ab,bc',ca,bin,card,unit,loads,⟨va,pathA,ndA,orderA⟩,⟨vb,pathB,ndB⟩,⟨vc,pathC,ndC,orderC⟩,oneA,oneC,above⟩

omit part ac bc cc qa qb qc in
/-- Below the first saddle, a missed bond meeting an original layer
must split both source walks in that layer. They are the only removed
edges it can use there. -/
theorem relay_bond_low_layer_pair {f : Fin n → ℚ} {ab bc ca : List (Edge G)}
    (loads : ∀ e, load P f e = load P (initial P r) e + toggle P r ab e + toggle P r bc e + toggle P r ca e)
    {s : Face G → Bool} {h : ℚ}
    (flat : ∀ e : Edge G, s (left G e) ≠ s (right G e) → f (src G e) = h ∧ f (dst G e) = h)
    (onceA : OneRemovalPerLayer P r ab) (onceC : OneRemovalPerLayer P r ca) {k floor : ℕ}
    (bcHigh : ∀ e ∈ bc, selected P r e → floor ≤ max (level P r (src G e)) (level P r (dst G e)))
    (low : k < floor) {e : Edge G} (cross : s (left G e) ≠ s (right G e)) (sel : selected P r e)
    (band : max (level P r (src G e)) (level P r (dst G e)) = k) :
    ∃ a ∈ ab, ∃ d ∈ ca, a ≠ d ∧
      s (tail P a) = s (head P d) ∧ s (tail P d) = s (head P a) ∧
      (∀ u : Edge G, (s (left G u) ≠ s (right G u) ∧ selected P r u ∧
        max (level P r (src G u)) (level P r (dst G u)) = k) ↔ u = a ∨ u = d) := by
  obtain ⟨t,tT,tH,tOld,tK,tOn⟩ := relay_bond_layer_opposite_removals P r loads flat k cross sel band true
  obtain ⟨u,uT,uH,uOld,uK,uOn⟩ := relay_bond_layer_opposite_removals P r loads flat k cross sel band false
  have tu : t ≠ u := fun same => by rw [same,uT] at tT; contradiction
  have pairOf {d : Edge G} (ho : selected P r d)
      (hl : max (level P r (src G d)) (level P r (dst G d)) = k) (dOn : d ∈ ab ∨ d ∈ bc ∨ d ∈ ca) :
      d ∈ ab ∨ d ∈ ca := by
    rcases dOn with left|mid|right
    · exact Or.inl left
    · have h := bcHigh _ mid ho
      omega
    · exact Or.inr right
  have tcross : s (left G t) ≠ s (right G t) := by
    intro eq
    have same : s (tail P t) = s (head P t) := by
      cases co : P.part (src G t)
      · simpa [tail,head,co] using eq
      · simpa [tail,head,co] using eq.symm
    simp [tT,tH] at same
  have ucross : s (left G u) ≠ s (right G u) := by
    intro eq
    have same : s (tail P u) = s (head P u) := by
      cases co : P.part (src G u)
      · simpa [tail,head,co] using eq
      · simpa [tail,head,co] using eq.symm
    simp [uT,uH] at same
  have only (a d : Edge G) (aOn : a ∈ ab) (dOn : d ∈ ca) (aOld : selected P r a) (dOld : selected P r d)
      (aK : max (level P r (src G a)) (level P r (dst G a)) = k)
      (dK : max (level P r (src G d)) (level P r (dst G d)) = k)
      (aCross : s (left G a) ≠ s (right G a)) (dCross : s (left G d) ≠ s (right G d)) :
      ∀ u : Edge G, (s (left G u) ≠ s (right G u) ∧ selected P r u ∧
        max (level P r (src G u)) (level P r (dst G u)) = k) ↔ u = a ∨ u = d := by
    intro x
    constructor
    · rintro ⟨xc,xo,xk⟩
      rcases pairOf xo xk ((relay_crossing P loads flat x xc).mp xo) with ab|ca
      · exact Or.inl (onceA x ab xo _ aOn aOld (xk.trans aK.symm))
      · exact Or.inr (onceC x ca xo _ dOn dOld (xk.trans dK.symm))
    · rintro (rfl|rfl)
      · exact ⟨aCross,aOld,aK⟩
      · exact ⟨dCross,dOld,dK⟩
  rcases pairOf tOld tK tOn with ta|td
  · obtain ua|ud := pairOf uOld uK uOn
    · exact False.elim (tu (onceA t ta tOld u ua uOld (tK.trans uK.symm)))
    exact ⟨t,ta,u,ud,tu,tT.trans uH.symm,uT.trans tH.symm,only t u ta ud tOld uOld tK uK tcross ucross⟩
  · obtain ua|ud := pairOf uOld uK uOn
    · exact ⟨u,ua,t,td,tu.symm,uT.trans tH.symm,tT.trans uH.symm,only u t ua td uOld tOld uK tK ucross tcross⟩
    · exact False.elim (tu (onceC t td tOld u ud uOld (tK.trans uK.symm)))

#print axioms traced_mixed_relay_construction
#print axioms traced_mixed_relay_with_terminal_rhombi
#print axioms traced_mixed_relay_on_rays
#print axioms relay_bond_low_layer_pair
end HeZhang.FacialMap.Sphere.Branch222
