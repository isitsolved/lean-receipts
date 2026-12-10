import HeZhangSphere.Branch411FaceCutCharge

namespace HeZhang.FacialMap.Sphere.Branch330
open Site TriangleRoot Branch411
variable {n : ℕ} {G : Map n} (P : Bipartition G) (o : Fin n)
variable {f : Fin n → ℚ} {s : Face G → Bool} {k : ℕ} {c : Bool}

/-- Above the terminal fan band, an inward-repaired white plateau cannot
contain a white vertex fixed at its original level. -/
theorem adjacent_high_plateau_white_moved
    (white : P.part o = true) {i j : Face G}
    (oi : o ∈ i.val) (oj : o ∈ j.val) (ij : i ≠ j)
    (si : i.val.length = 4) (sj : j.val.length = 4)
    {p q : Face G} {u z : Fin n} (stop : LastFaceBand P o p q u z)
    (above : dist P o (corner p) < 6*k)
    (cut : BoundaryAt s (faceCutLevel P o f) (k+1)) (root : Strict s c o)
    {v : Fin n} (hv : v ∈ plateauWhites P (faceCutLevel P o f) s (!c) (k+1)) :
    f v ≠ (triangleLevel P o v : ℚ) := by
  classical
  obtain ⟨col,level,pure⟩ := (Finset.mem_filter.mp hv).2
  intro fixed
  have vo : v ≠ o := by
    intro e
    subst v
    rw [faceCutLevel_root P o] at level
    omega
  have bandEq : band P o v = k := by
    rw [faceCutLevel,if_pos fixed,triangleLevel,if_neg vo] at level
    change band P o v + 1 = k + 1 at level
    exact Nat.add_right_cancel level
  obtain ⟨a,b,fan,ah,_,_⟩ := faceCut_ordinary_fan P o cut root col bandEq pure
  have le := last_face_band_height P o white oi oj ij si sj stop fan
  omega

/-- At the terminal fan band the only ordinary white ear is the
terminal white vertex. A change at that vertex removes this exception. -/
theorem adjacent_high_plateau_white_moved_at_stop
    (white : P.part o = true) {i j : Face G}
    (oi : o ∈ i.val) (oj : o ∈ j.val) (ij : i ≠ j)
    (si : i.val.length = 4) (sj : j.val.length = 4)
    {p q : Face G} {u z : Fin n} (stop : LastFaceBand P o p q u z)
    (above : dist P o (corner p) ≤ 6*k)
    (changed : f z ≠ (triangleLevel P o z : ℚ))
    (cut : BoundaryAt s (faceCutLevel P o f) (k+1)) (root : Strict s c o)
    {v : Fin n} (hv : v ∈ plateauWhites P (faceCutLevel P o f) s (!c) (k+1)) :
    f v ≠ (triangleLevel P o v : ℚ) := by
  classical
  obtain ⟨col,level,pure⟩ := (Finset.mem_filter.mp hv).2
  intro fixed
  have vo : v ≠ o := by
    intro eq
    subst v
    rw [faceCutLevel_root P o] at level
    omega
  have bandEq : band P o v = k := by
    rw [faceCutLevel,if_pos fixed,triangleLevel,if_neg vo] at level
    change band P o v + 1 = k + 1 at level
    exact Nat.add_right_cancel level
  obtain ⟨a,b,fan,ah,bv,vn⟩ := faceCut_ordinary_fan P o cut root col bandEq pure
  have le := last_face_band_height P o white oi oj ij si sj stop fan
  obtain ⟨rfl,rfl⟩ := one_fan_at_height P o white oi oj ij si sj fan stop.fan (by omega)
  have eq := Fold.next_white_unique fan.2.1 bv stop.across vn stop.leftOld
  exact changed (eq ▸ fixed)

/-- A newly lowered centroid is on the root side when it touches an
old corner at or below its original integer band. -/
theorem adjacent_high_low_shore
    (cut : BoundaryAt s (faceCutLevel P o f) (k+1)) (root : Strict s c o)
    (port : ∀ v, f v ≠ (triangleLevel P o v : ℚ) →
      ∃ g : Face G, v ∈ g.val ∧ dist P o (corner g) ≤ 6 * band P o v)
    {x : Fin n} (low : faceCutLevel P o f x < k+1) : Strict s c x := by
  by_cases xo : x = o
  · exact xo ▸ root
  by_cases old : band P o x < k
  · exact faceCut_old_low P o cut root old
  have diff : f x ≠ (triangleLevel P o x : ℚ) := by
    intro eq
    have original : f x = (triangleLevel P o x : ℚ) := eq
    simp [faceCutLevel,original,triangleLevel,xo] at low
    unfold band at old
    omega
  have atK : band P o x = k := by
    have original : f x ≠ (triangleLevel P o x : ℚ) := diff
    rw [faceCutLevel,if_neg original,triangleLevel,if_neg xo,Nat.add_sub_cancel] at low
    change band P o x < k+1 at low
    omega
  obtain ⟨g,xg,gh⟩ := port x diff
  rw [atK] at gh
  exact (faceCut_small_corner P o cut root gh) ▸ strict_off_level cut low.ne xg

/-- When every high white plateau vertex comes from one of two actual
inward repairs, there is at most one candidate from each repair. A high
boundary larger than three consequently has one from each. -/
theorem adjacent_high_width_two_strands {q₁ q₂ : Face G} {f₁ f₂ : Fin n → ℚ}
    (rep₁ : FaceCutRepair P o q₁ f₁) (rep₂ : FaceCutRepair P o q₂ f₂)
    (mono : ∀ x y, y ∈ G.neighbors x → P.part x = false →
      faceCutLevel P o f y ≤ faceCutLevel P o f x)
    (cut : BoundaryAt s (faceCutLevel P o f) (k+1))
    (ge : ∀ x, Strict s (!c) x → k+1 ≤ faceCutLevel P o f x)
    (zero : charge P s (!c) = 0)
    (moved : ∀ v ∈ plateauWhites P (faceCutLevel P o f) s (!c) (k+1),
      f v ≠ (triangleLevel P o v : ℚ))
    (source : ∀ v ∈ plateauWhites P (faceCutLevel P o f) s (!c) (k+1),
      (f v = f₁ v) ∨ (f v = f₂ v)) :
    boundaryLength (G := G) (highPart (faceCutLevel P o f) s (!c) (k+1)) ≤ 6 ∧
    (3 < boundaryLength (G := G) (highPart (faceCutLevel P o f) s (!c) (k+1)) →
      ∃ v w, v ≠ w ∧
        v ∈ plateauWhites P (faceCutLevel P o f) s (!c) (k+1) ∧ f v = f₁ v ∧
        w ∈ plateauWhites P (faceCutLevel P o f) s (!c) (k+1) ∧ f w = f₂ w) := by
  classical
  let W := plateauWhites P (faceCutLevel P o f) s (!c) (k+1)
  let W₁ := W.filter (fun v => f v = f₁ v)
  let W₂ := W \ W₁
  have w1 {v : Fin n} (hv : v ∈ W₁) : v ∈ W ∧ f v = f₁ v := (Finset.mem_filter.mp hv)
  have w2 {v : Fin n} (hv : v ∈ W₂) : v ∈ W ∧ f v = f₂ v := by
    obtain ⟨hw,none⟩ := Finset.mem_sdiff.mp hv
    exact ⟨hw,(source v hw).resolve_left (fun e => none (Finset.mem_filter.mpr ⟨hw,e⟩))⟩
  have bandEq {v : Fin n} (hv : v ∈ W) : band P o v = k+1 := by
    have lev := (Finset.mem_filter.mp hv).2.2.1
    have vo : v ≠ o := by
      intro e
      subst v
      rw [faceCutLevel_root P o] at lev
      omega
    rw [faceCutLevel,if_neg (moved v hv),triangleLevel,if_neg vo,Nat.add_sub_cancel] at lev
    exact lev
  have one {q : Face G} {F : Fin n → ℚ} (rep : FaceCutRepair P o q F) {S : Finset (Fin n)}
      (restrict : ∀ v ∈ S, v ∈ W ∧ f v = F v) : S.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro v hv w hw
    obtain ⟨vW,vF⟩ := restrict v hv
    obtain ⟨wW,wF⟩ := restrict w hw
    apply rep.one_white v w (Finset.mem_filter.mp vW).2.1 (Finset.mem_filter.mp wW).2.1
      ((bandEq vW).trans (bandEq wW).symm)
    · exact fun e => moved v vW (vF.trans e)
    · exact fun e => moved w wW (wF.trans e)
  have first := one rep₁ (S := W₁) (fun _ => w1)
  have second := one rep₂ (S := W₂) (fun _ => w2)
  have total := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun v => f v = f₁ v) W)
  change W₂.card + W₁.card = W.card at total
  have mass := plateau_charge_bound P (faceCutLevel P o f) mono cut ge
  rw [zero] at mass
  change (boundaryLength (G := G) (highPart (faceCutLevel P o f) s (!c) (k+1)) : ℤ) ≤
    -3 * 0 + 3 * (W.card : ℤ) at mass
  refine ⟨by omega,fun wide => ?_⟩
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < W₁.card by omega)
  obtain ⟨w,hw⟩ := Finset.card_pos.mp (show 0 < W₂.card by omega)
  have ne : v ≠ w := fun eq => (Finset.mem_sdiff.mp hw).2 (eq ▸ hv)
  exact ⟨v,w,ne,(w1 hv).1,(w1 hv).2,(w2 hw).1,(w2 hw).2⟩

#print axioms adjacent_high_plateau_white_moved
#print axioms adjacent_high_plateau_white_moved_at_stop
#print axioms adjacent_high_low_shore
#print axioms adjacent_high_width_two_strands
end HeZhang.FacialMap.Sphere.Branch330
