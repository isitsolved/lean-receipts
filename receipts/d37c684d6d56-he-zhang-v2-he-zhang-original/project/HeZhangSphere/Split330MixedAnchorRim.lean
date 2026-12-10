import HeZhangSphere.Split330MixedAnchor
import HeZhangSphere.Parallel330MixedUpper

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600 Seam
open private unchanged_outside_pair from HeZhangSphere.Parallel330MixedUpper

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- In the band immediately before the integer stop, an ordinary far
ear is its actual arrival vertex. -/
theorem mixed_integer_rim_ear {t : Face G} {w : Fin n}
    (sq : r.val.length = 4) (saddle : 2 ≤ arity P r t)
    (frac : Critical P r (center w)) {s : Face G → Bool} {k : ℕ}
    (rim : k+1 = height P r (corner t)/6) (above : level P r w ≤ k)
    {z : Fin n} (hit : z ∈ Branch411.ordinaryEars P r s k) :
    z ∈ t.val ∧ Strict s (!s r) z := by
  classical
  obtain ⟨d,dr,db,ds,_⟩ := integer_ray_stop P r saddle
  obtain ⟨e,er,eb,es,low⟩ := fractional_ray_stop P r frac
  have de : d ≠ e := by rintro rfl; cases single_stop P r ds es
  obtain ⟨p,b,fan,ph,bz,zp⟩ := Branch411.ordinary_ear_fan P r hit
  obtain ⟨a,j,arm,ah⟩ := every_fan_on_arm P r fan
  have jk : j = k := by omega
  subst j
  have ae : a ≠ e := by
    rintro rfl
    obtain ⟨g,zg,gh⟩ := low k above p b arm z bz zp
    exact (not_lt_of_ge gh) ((Finset.mem_filter.mp hit).2 g zg)
  have ad : a = d := by
    by_contra ne
    let roots := r.val.filter (fun v => !P.part v)
    have len : roots.length = 2 := by
      have total := (List.filter_append_perm P.part r.val).length_eq
      have white := face_whites P r
      simp only [List.length_append] at total
      unfold roots
      omega
    have member {v} (vr : v ∈ r.val) (vb : P.part v = false) : v ∈ roots := by
      simp [roots,vr,vb]
    have base := arm.base_fan P r
    have cap := packing_length [a,d,e] roots (by simp [ne,ae,de])
      (by simp [member base.2.1 base.1,member dr db,member er eb])
    simp [len] at cap
  subst a
  obtain ⟨i,q,u,path,stop⟩ := ds
  cases stop with
  | integer arr _ =>
    have rise := arr.unitRise
    have hq := arm_height P r path
    have ik : i = k := by omega
    subst i
    obtain ⟨rfl,rfl⟩ := arm.deterministic P r path
    obtain rfl := next_white_unique fan.2.1 bz arr.across zp arr.leftOld
    exact ⟨arr.wedge.1, (Finset.mem_filter.mp (Finset.mem_filter.mp hit).1).2.1⟩

private theorem no_mixed_bond_above_anchor_without_ears {s u : Face G} {x : Fin n} {f h z F : Fin n → ℚ}
    (sq : r.val.length = 4) (saddle : 2 ≤ arity P r s)
    (rep : MixedRepairs P r s u f h z)
    (junction : level P r x = height P r (corner u)/6)
    (eq : F = anchorPotential P (Branch222.combine (initial P r) f
      (Branch222.combine (initial P r) h z)) x)
    (full : ∀ e, atVertex x e → load P F e = 1)
    (covered : ∀ g, 0 < occupancyQ P F g)
    {d : Face G → Bool} {k : ℕ}
    (yes : ∃ g, d g = true) (no : ∃ g, d g = false)
    (cut : MixedLevelCut F d (k : ℚ)) (zero : charge P d (!d r) = 0)
    (aboveFrac : level P r x < k) (ears : Branch411.ordinaryEars P r d k = ∅)
    (separate : ¬Disk.AdjacentSquares G)
    (noThree : ¬∃ S : Fin n → Bool, boundaryLength (G := G) S = 3 ∧ largeShore S ∧
      largeShore (fun v => !S v)) : False := by
  classical
  let H := Branch222.combine (initial P r) h z
  have above : ((height P r (corner u)/6 : ℕ) : ℚ) < (k : ℚ) := by
    rw [←junction]
    exact_mod_cast aboveFrac
  have cutH : MixedLevelCut H d (k : ℚ) :=
    (rep.boundary_reductions (eq ▸ full) (eq ▸ cut)).2.1 above
  have low : ∀ v, H v < (k : ℚ) → Strict d (d r) v :=
    (mixed_inward_low_shore P r rep.aBands rep.bBands rep.inwardDisjoint rfl cutH).1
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
    exact low v (by rw [fixedZero v lv]; exact_mod_cast (show 0 < k by omega))
  have ge (v : Fin n) (pure : Strict d (!d r) v) : k ≤ p v := by
    apply Classical.byContradiction
    intro notGe
    have lt := Nat.lt_of_not_ge notGe
    obtain ⟨L⟩ := link_exists (G := G) v
    have l : H v < (k : ℚ) := by rw [←cast]; exact_mod_cast lt
    have opposite := (low v l (L.face 0) (L.incident 0)).symm.trans (pure _ (L.incident 0))
    cases val : d r <;> simp [val] at opposite
  have leH (v : Fin n) : H v ≤ (level P r v : ℚ) := by
    rcases rep.aBands.range P r v with a|a <;> rcases rep.bBands.range P r v with b|b <;>
      simp only [H,Branch222.combine,a,b,initial] <;> linarith
  have faces (g : Face G) : d g = !d r ↔ ∃ v ∈ g.val, R v = true := by
    constructor
    · intro far
      obtain ⟨v,vg,pure,neq⟩ := occupied_strict P cut g (covered g)
      have pure' : Strict d (!d r) v := far ▸ pure
      have lv : k ≤ level P r v := by
        have bound : (k : ℚ) ≤ H v := by rw [←cast]; exact_mod_cast ge v pure'
        exact_mod_cast bound.trans (leH v)
      have vx : v ≠ x := by rintro rfl; omega
      obtain ⟨_,ray⟩ := rep.source
      have unchanged := (ray.invariants P r).2.1 v (by omega)
      have value : F v = H v := by
        simp [eq,anchorPotential,vx,H,Branch222.combine,unchanged,Branch411.initial,initial]
      have high : k < p v := by
        refine lt_of_le_of_ne (ge v pure') ?_
        intro equal
        exact neq (value.trans ((cast v).symm.trans (by rw [←equal])))
      exact ⟨v,vg,decide_eq_true ⟨high,pure'⟩⟩
    · rintro ⟨v,vg,rv⟩
      exact (of_decide_eq_true rv).2 g vg
  obtain ⟨inside,outside,minimum⟩ := Branch222.high_shores P r sq yes no zero faces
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


/-- An omitted cut strictly above the anchor in the integer arrival
band must place the actual integer saddle on the far shore. -/
theorem mixed_integer_rim_forces_far_saddle {t u : Face G} {v x : Fin n} {f g p F : Fin n → ℚ}
    (sq : r.val.length = 4) (integer : 2 ≤ arity P r t) (fractional : Critical P r (center v))
    (rep : MixedRepairs P r t u f g p)
    (anchor : level P r x = height P r (corner u)/6)
    (vb : level P r v = level P r x)
    (join : F = anchorPotential P (Branch222.combine (initial P r) f
      (Branch222.combine (initial P r) g p)) x)
    (full : ∀ e, atVertex x e → load P F e = 1)
    (occ : ∀ a, 0 < occupancyQ P F a)
    {s : Face G → Bool} {k : ℕ}
    (yes : ∃ a, s a = true) (no : ∃ a, s a = false)
    (cut : MixedLevelCut F s (k : ℚ)) (zero : charge P s (!s r) = 0)
    (above : level P r x < k) (rim : k+1 = height P r (corner t)/6)
    (sep : ¬Disk.AdjacentSquares G)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun v => !R v)) :
    ∃ z ∈ t.val, z ∈ Branch411.ordinaryEars P r s k ∧ Strict s (!s r) z := by
  have ears : (Branch411.ordinaryEars P r s k).Nonempty := by
    by_contra! empty
    exact no_mixed_bond_above_anchor_without_ears P r sq integer rep anchor join full occ yes no
      cut zero above (Finset.not_nonempty_iff_eq_empty.mp empty) sep noThree
  obtain ⟨z,hz⟩ := ears
  obtain ⟨zt,pure⟩ := mixed_integer_rim_ear P r sq integer fractional rim (by omega) hz
  exact ⟨z,zt,hz,pure⟩

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.mixed_integer_rim_ear

#print axioms HeZhang.FacialMap.Sphere.Branch330.mixed_integer_rim_forces_far_saddle
