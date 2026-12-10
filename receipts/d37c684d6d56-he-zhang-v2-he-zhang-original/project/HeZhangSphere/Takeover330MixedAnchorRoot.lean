import HeZhangSphere.Takeover330MixedNegativeSix

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600 Seam

open private ray_low_from_strict root_below_ray_tip from HeZhangSphere.Branch330FractionalJunction
open private unchanged_outside_pair from HeZhangSphere.Parallel330MixedUpper

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- A root-side anchor allows the entire source ray to be removed
from the actual omitted cut at its own layer, even with an active
integer repair at that layer. -/
theorem MixedRepairs.anchor_root_projected_cut
    {s u : Face G} {x : Fin n} {f h z F : Fin n → ℚ} (rep : MixedRepairs P r s u f h z)
    (anchor : level P r x = height P r (corner u)/6) (pos : 0 < level P r x)
    (xu : x ∈ u.val)
    (join : F = anchorPotential P (Branch222.combine (initial P r) f
      (Branch222.combine (initial P r) h z)) x)
    (full : ∀ e, atVertex x e → load P F e = 1)
    (occ : ∀ q, 0 < occupancyQ P F q)
    {d : Face G → Bool} (cut : MixedLevelCut F d (level P r x : ℚ)) (rootX : Strict d (d r) x) :
    let H := Branch222.combine (initial P r) h z
    let k := level P r x
    MixedLevelCut H d (k : ℚ) ∧
      ∀ g : Face G, d g = !d r → ∃ v ∈ g.val, (k : ℚ) < H v ∧ Strict d (!d r) v := by
  classical
  let H := Branch222.combine (initial P r) h z
  let k := level P r x
  change MixedLevelCut F d (k : ℚ) at cut
  obtain ⟨m,ray⟩ := rep.source
  obtain ⟨j,jk⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  change k = j.succ at jk
  have uH : height P r (corner u) = 6*k := by
    have mod := height_mod P r (corner u)
    simp [phase] at mod
    omega
  have fHigh {v : Fin n} (hi : k ≤ level P r v) : f v = initial P r v :=
    (ray.invariants P r).2.1 v (by omega)
  have noX {e : Edge G} (cross : BondEdge d e) : ¬atVertex x e := by
    intro hit
    have one := full e hit
    obtain ⟨a,b⟩ := cut e cross
    simp [load,a,b] at one
  have upper {v : Fin n} (vx : v ≠ x) (hi : k ≤ level P r v) : F v = H v := by
    simp [join,H,anchorPotential,Branch222.combine,vx,fHigh hi]
  have lower {v : Fin n} (vx : v ≠ x) (lo : level P r v < k) : F v ≤ f v := by
    have zFixed := rep.bLow v (by omega)
    rcases rep.aBands.range P r v with hv|hv <;>
      simp only [join,anchorPotential,if_neg vx,add_zero,Branch222.combine,hv,zFixed] <;> linarith
  have atLower {v : Fin n} (lo : level P r v < k) (atK : f v = (k : ℚ)) :
      F v = (k : ℚ) := by
    have vx : v ≠ x := fun eq => by subst v; exact (lt_irrefl _ lo)
    have moved : f v ≠ initial P r v := by
      unfold initial
      rw [atK]
      exact (show (level P r v : ℚ) < k by exact_mod_cast lo).ne'
    have hFixed := (mixed_vertex_disjoint P r ray rep.aBands v).resolve_left moved
    have zFixed := rep.bLow v (by omega)
    simp [join,anchorPotential,Branch222.combine,vx,hFixed,zFixed,atK]
  let mask (v : Fin n) : ℕ := if F v = (k : ℚ) then 0 else 1
  have bd : BoundaryAt d mask 0 := fun e diff => by simp [mask,(cut e diff).1,(cut e diff).2]
  have lowF (v : Fin n) (small : f v < (k : ℚ)) : Strict d (d r) v := by
    apply ray_low_from_strict P r ray j d
    · intro w hw q wq
      have lt : f w < (k : ℚ) := by simpa only [jk,Nat.cast_succ] using hw
      have low : level P r w < k := by
        apply lt_of_not_ge
        intro hi
        have lower : (k : ℚ) ≤ (level P r w : ℚ) := by exact_mod_cast hi
        rw [fHigh hi,initial] at lt
        linarith
      have wx : w ≠ x := fun e => by subst w; exact (lt_irrefl _ low)
      have lt' := (lower wx low).trans_lt lt
      exact strict_off_level bd (show mask w ≠ 0 by simp [mask,lt'.ne]) wq
    · simpa only [jk,Nat.cast_succ] using small
  obtain ⟨_,z',zu,zw,zl,zRoot,altered,blackRoot⟩ := root_below_ray_tip P r ray pos uH lowF
  have allZ : Strict d (d r) z' := by
    intro g zg
    by_cases eq : g = u
    · exact eq.symm ▸ rootX u xu
    · exact zRoot g zg eq
  have preRoot {v : Fin n} (lo : level P r v < k) (atK : f v = (k : ℚ)) :
      Strict d (d r) v := by
    have rough : (k : ℚ) ≤ (level P r v : ℚ)+1 := by
      rcases ray.range P r v with a|a <;> unfold Branch411.initial at a <;> linarith
    have same : level P r v+1 = k := by
      have b : k ≤ level P r v+1 := by exact_mod_cast rough
      omega
    have change : f v ≠ initial P r v := by
      rw [atK,initial]
      exact (show (level P r v : ℚ) < k by exact_mod_cast lo).ne'
    cases co : P.part v
    · exact blackRoot v co same change
    · exact (altered v co same change).symm ▸ allZ
  have cutH : MixedLevelCut H d (k : ℚ) := by
    intro e cross
    have restore (v : Fin n) (ve : atVertex v e) (atK : F v = (k : ℚ)) : H v = (k : ℚ) := by
      have vx : v ≠ x := fun eq => noX cross (eq ▸ ve)
      by_cases hi : k ≤ level P r v
      · exact (upper vx hi).symm.trans atK
      have lo := lt_of_not_ge hi
      have bound : (level P r v : ℚ)+1 ≤ k := by
        exact_mod_cast (show level P r v+1 ≤ k by omega)
      have fLe : f v ≤ (k : ℚ) := by
        rcases ray.range P r v with h|h <;> unfold Branch411.initial at h <;> linarith
      have root := preRoot lo (le_antisymm fLe (atK ▸ lower vx lo))
      exact (cross ((root _ (Branch222.endpoints_on_face ve (by simp [sides]))).trans
        (root _ (Branch222.endpoints_on_face ve (by simp [sides]))).symm)).elim
    exact ⟨restore _ (.inl rfl) (cut e cross).1,restore _ (.inr rfl) (cut e cross).2⟩
  have lowH := (mixed_inward_low_shore P r rep.aBands rep.bBands rep.inwardDisjoint rfl cutH).1
  refine ⟨cutH,?_⟩
  intro g far
  obtain ⟨v,vg,pure,notK⟩ := occupied_strict P cut g (occ g)
  have vx : v ≠ x := by
    intro eq
    have clash := (rootX g (eq ▸ vg)).symm.trans far
    cases co : d r <;> simp [co] at clash
  have hi : k ≤ level P r v := by
    apply le_of_not_gt
    intro lo
    have bound : (level P r v : ℚ)+1 ≤ k := by
      exact_mod_cast (show level P r v+1 ≤ k by omega)
    have fLe : f v ≤ (k : ℚ) := by
      rcases ray.range P r v with h|h <;> unfold Branch411.initial at h <;> linarith
    have different : f v ≠ (k : ℚ) := fun eq => notK (atLower lo eq)
    have clash := (lowF v (lt_of_le_of_ne fLe different) g vg).symm.trans far
    cases co : d r <;> simp [co] at clash
  have high : (k : ℚ) < H v := by
    apply lt_of_le_of_ne _ (fun e => notK ((upper vx hi).trans e.symm))
    apply le_of_not_gt
    intro lt
    have clash := (lowH v lt g vg).symm.trans far
    cases co : d r <;> simp [co] at clash
  exact ⟨v,vg,high,far ▸ pure⟩

/-- At a projected inward cut with no ordinary ears, the two
remaining lowered whites give distinct colors, excluding the short cap. -/
theorem no_mixed_inward_omission_without_ears
    {s u : Face G} {f h z : Fin n → ℚ}
    (rep : MixedRepairs P r s u f h z) (saddle : 2 ≤ arity P r s)
    (sq : r.val.length = 4) (separate : ¬Disk.AdjacentSquares G)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun v => !R v))
    {d : Face G → Bool} {k : ℕ} (pos : 0 < k)
    (cutH : MixedLevelCut (Branch222.combine (initial P r) h z) d (k : ℚ))
    (witness :
      (∀ g : Face G, d g = !d r →
        ∃ v ∈ g.val, (k : ℚ) < Branch222.combine (initial P r) h z v ∧ Strict d (!d r) v) ∨
      ∃ a b : Fin n, a ≠ b ∧
        ((k : ℚ) < Branch222.combine (initial P r) h z a ∧ Strict d (!d r) a) ∧
        ((k : ℚ) < Branch222.combine (initial P r) h z b ∧ Strict d (!d r) b))
    (yes : ∃ a, d a = true) (no : ∃ a, d a = false)
    (zero : charge P d (!d r) = 0) (ears : Branch411.ordinaryEars P r d k = ∅) : False := by
  classical
  let H := Branch222.combine (initial P r) h z
  have low := (mixed_inward_low_shore P r rep.aBands rep.bBands rep.inwardDisjoint rfl cutH).1
  have sBand : 0 < height P r (corner s)/6 := by
    have sr : s ≠ r := by
      rintro rfl
      simp [arity,lows,below,root_height] at saddle
    obtain ⟨v,_,hv⟩ := lower_incident_center P r sr
    have mod := height_mod P r (corner s)
    simp [phase] at mod
    omega
  have fixedZero (v : Fin n) (lv : level P r v = 0) : H v = 0 := by
    simp [H,Branch222.combine,rep.aLow v (by omega),rep.bLow v (by omega),initial,lv]
  obtain ⟨p,cast,bound,div,width,inventory⟩ := mixed_inward_width P r
    rep.aBands rep.bBands rep.inwardDisjoint rfl rep.twoInward fixedZero cutH zero
  change ∀ v, (p v : ℚ) = H v at cast
  let R := highPart p d (!d r) k
  rw [ears,Finset.card_empty] at width
  have root (v : Fin n) (vr : v ∈ r.val) (white : P.part v = true) : Strict d (d r) v := by
    have rad := height_of_radius P r vr
    simp [phase,white,root_height] at rad
    have lv : level P r v = 0 := by unfold level; omega
    exact low v (by change H v < (k : ℚ); rw [fixedZero v lv]; exact_mod_cast pos)
  have ge (v : Fin n) (pure : Strict d (!d r) v) : k ≤ p v := by
    apply le_of_not_gt
    intro lt
    obtain ⟨L⟩ := link_exists (G := G) v
    have h : H v < (k : ℚ) := by rw [←cast]; exact_mod_cast lt
    have clash := (low v h _ (L.incident 0)).symm.trans (pure _ (L.incident 0))
    cases c : d r <;> simp [c] at clash
  have large :
      largeShore R ∧ largeShore (fun v => !R v) ∧ 3 ≤ boundaryLength (G := G) R := by
    have inR {v : Fin n} (hi : (k : ℚ) < H v) (pure : Strict d (!d r) v) : R v = true := by
      rw [←cast] at hi
      exact decide_eq_true ⟨by exact_mod_cast hi,pure⟩
    rcases witness with cover|⟨a,b,ne,ha,hb⟩
    · have faces (g : Face G) : d g = !d r ↔ ∃ v ∈ g.val, R v = true := by
        constructor
        · intro far
          obtain ⟨v,vg,hi,pure⟩ := cover g far
          exact ⟨v,vg,inR hi pure⟩
        · rintro ⟨v,vg,high⟩
          exact (of_decide_eq_true high).2 g vg
      exact Branch222.high_shores P r sq yes no zero faces
    · exact high_shores_of_strict_pair r sq ⟨a,b,inR ha.1 ha.2,inR hb.1 hb.2,ne⟩
  obtain ⟨inside,outside,minimum⟩ := large
  have notThree : boundaryLength (G := G) R ≠ 3 :=
    fun three => noThree ⟨R,three,inside,outside⟩
  obtain ⟨number,multiple⟩ := div
  have six : boundaryLength (G := G) R = 6 := by
    change 3 ≤ boundaryLength (G := G) R at minimum
    change boundaryLength (G := G) R ≤ 3*(0+2) at width
    change boundaryLength (G := G) R = 3*number at multiple
    omega
  obtain ⟨a,a',b,b',v1,w1,v2,w2,am,bm,wne,lv1,lv2,pv1,pw1,pv2,pw2,hv1,hw1,zv2,zw2,plateau⟩ :=
    inventory ears six
  obtain ⟨c,ca,cb,proper,ne,usesA,usesB⟩ := rep.armColors
  have ca' : c a = ca := Branch222.color_exclusive P r c proper
    ⟨a,a',v1,w1,am,rfl,.inl rfl⟩ (usesA _ (by linarith))
  have cb' : c b = cb := Branch222.color_exclusive P r c proper
    ⟨b,b',v2,w2,bm,rfl,.inl rfl⟩ (usesB _ (by linarith))
  have same (v : Fin n) (lv : level P r v = k+1) (a1 : v ≠ v1) (a2 : v ≠ w1)
      (b1 : v ≠ v2) (b2 : v ≠ w2) : p v = k+1 := by
    have A := unchanged_outside_pair P r rep.aBands (unequal G (dartOf G am.across))
      lv1 (am.flat.symm.trans lv1) hv1 hw1 lv a1 a2
    have B := unchanged_outside_pair P r rep.bBands (unequal G (dartOf G bm.across))
      lv2 (bm.flat.symm.trans lv2) zv2 zw2 lv b1 b2
    have value := cast v
    simp [H,Branch222.combine,A,B,initial,lv] at value
    exact_mod_cast value
  exact no_six_two_inward_of_separation P r bound six sq ge root am bm wne lv1 lv2 pv1 pw1 pv2 pw2
    plateau same c proper (by simpa [ca',cb'] using ne) separate noThree


/-- An anchor-band omission in either close order of the saddles
forces the saturated anchor onto the far strict shore. -/
theorem mixed_close_anchor_forces_far
    {s u : Face G} {w x : Fin n} {f h z F : Fin n → ℚ}
    (rep : MixedRepairs P r s u f h z)
    (saddle : 2 ≤ arity P r s) (frac : Critical P r (center w))
    (anchor : level P r x = height P r (corner u)/6) (xu : x ∈ u.val)
    (wBand : level P r w = level P r x) (ended : EndedRay P r (level P r x))
    (join : F = anchorPotential P (Branch222.combine (initial P r) f
      (Branch222.combine (initial P r) h z)) x)
    (full : ∀ e, atVertex x e → load P F e = 1)
    (occ : ∀ q, 0 < occupancyQ P F q) (unit : occupancyQ P F s = 1)
    (sq : r.val.length = 4) (separate : ¬Disk.AdjacentSquares G)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun v => !R v))
    {d : Face G → Bool} (pos : 0 < level P r x)
    (near : height P r (corner s)/6 ≤ level P r x+1)
    (cut : MixedLevelCut F d (level P r x : ℚ))
    (yes : ∃ a, d a = true) (no : ∃ a, d a = false)
    (zero : charge P d (!d r) = 0) :
    Strict d (!d r) x := by
  classical
  let k := level P r x
  have noX {e : Edge G} (diff : BondEdge d e) : ¬atVertex x e := by
    intro near
    have one := full e near
    obtain ⟨a,b⟩ := cut e diff
    simp [load,a,b] at one
  let mark (v : Fin n) := if v = x then 1 else 0
  have bd : BoundaryAt d mark 0 := fun e diff => by
    have l : src G e ≠ x := fun eq => noX diff (.inl eq)
    have r : dst G e ≠ x := fun eq => noX diff (.inr eq)
    simp [mark,l,r]
  obtain ⟨L⟩ := link_exists (G := G) x
  have pure := strict_off_level bd (show mark x ≠ 0 by simp [mark]) (L.incident 0)
  by_cases far : d (L.face 0) = !d r
  · exact far ▸ pure
  have same : d (L.face 0) = d r := by
    cases hr : d r <;> cases hf : d (L.face 0) <;> simp [hr,hf] at far ⊢
  exfalso
  have rootX : Strict d (d r) x := same ▸ pure
  obtain ⟨proj,witness⟩ := rep.anchor_root_projected_cut P r anchor pos xu join full occ cut rootX
  by_cases ears : Branch411.ordinaryEars P r d k = ∅
  · exact no_mixed_inward_omission_without_ears P r rep saddle sq separate noThree
      pos proj (.inl witness) yes no zero ears
  have rim : k+1 = height P r (corner s)/6 := by
    apply le_antisymm _ near
    apply le_of_not_gt
    intro hi
    exact ears (mixed_ordinary_ears_empty P r sq saddle frac d (by omega) (by omega))
  obtain ⟨v,vE⟩ := Finset.nonempty_iff_ne_empty.mpr ears
  obtain ⟨vs,vFar⟩ := mixed_integer_rim_ear P r sq saddle frac rim (by omega) vE
  have xs : x ∉ s.val := by
    intro mem
    have clash := (rootX s mem).symm.trans (vFar s vs)
    cases hr : d r <;> simp [hr] at clash
  exact no_mixed_inward_rim_omission_of_cover P r rep saddle frac sq separate noThree pos
    (Nat.le_refl k) (by omega) ended rim proj (.inl witness) yes no zero vE
    (rep.rim_has_saddle_move_of_anchor_off P r anchor join saddle unit (Nat.le_refl k) xs rim)

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.MixedRepairs.anchor_root_projected_cut
#print axioms HeZhang.FacialMap.Sphere.Branch330.no_mixed_inward_omission_without_ears
#print axioms HeZhang.FacialMap.Sphere.Branch330.mixed_close_anchor_forces_far
