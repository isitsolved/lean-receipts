import HeZhangSphere.Parallel330MixedCut
import HeZhangSphere.Parallel330MixedEars
import HeZhangSphere.Parallel330MixedHigh
import HeZhangSphere.Parallel330MixedUpperCap

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600 Seam

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem unchanged_outside_pair {h : Fin n → ℚ} (bands : InwardBands P r h)
    {j : ℕ} {b w : Fin n} (bw : b ≠ w) (lb : level P r b = j) (lw : level P r w = j)
    (hb : h b = initial P r b-1) (hw : h w = initial P r w-1)
    {v : Fin n} (lv : level P r v = j) (vb : v ≠ b) (vw : v ≠ w) : h v = initial P r v := by
  classical
  rcases bands j with fixed|⟨a,c,x,y,_,_,_,val⟩
  · have eq := fixed b lb
    linarith
  have hit {z : Fin n} (lz : level P r z = j) (hz : h z = initial P r z-1) : z = x ∨ z = y := by
    by_contra! no
    have eq := val z lz
    simp only [if_neg no.1,if_neg no.2,sub_zero] at eq
    linarith
  have covering : x = b ∧ y = w ∨ x = w ∧ y = b := by
    rcases hit lb hb with hb|hb <;> rcases hit lw hw with hw|hw
    · exact False.elim (bw (hb.trans hw.symm))
    · exact .inl ⟨hb.symm,hw.symm⟩
    · exact .inr ⟨hw.symm,hb.symm⟩
    · exact False.elim (bw (hb.trans hw.symm))
  rcases covering with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simpa [vb,vw] using val v lv

/-- On a separated map, a mixed repair cannot omit a balanced bond
strictly above the fractional splice once the integer saddle has stopped.
This includes an integer saddle one band above the fractional splice. -/
theorem mixed_bond_not_above_both {s u : Face G} {w x : Fin n} {f h z F : Fin n → ℚ}
    (sq : r.val.length = 4) (saddle : 2 ≤ arity P r s) (frac : Critical P r (center w))
    (rep : MixedRepairs P r s u f h z)
    (junction : level P r x = height P r (corner u)/6) (band : level P r w = level P r x)
    (eq : F = anchorPotential P (Branch222.combine (initial P r) f
      (Branch222.combine (initial P r) h z)) x)
    (full : ∀ e, atVertex x e → load P F e = 1)
    (covered : ∀ g, 0 < occupancyQ P F g)
    {d : Face G → Bool} {k : ℕ}
    (yes : ∃ g, d g = true) (no : ∃ g, d g = false)
    (cut : MixedLevelCut F d (k : ℚ)) (zero : charge P d (!d r) = 0)
    (aboveFrac : level P r x < k) (aboveInt : height P r (corner s)/6 ≤ k)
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
  have ears := mixed_ordinary_ears_empty P r sq saddle frac d aboveInt (by omega)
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

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.mixed_bond_not_above_both
