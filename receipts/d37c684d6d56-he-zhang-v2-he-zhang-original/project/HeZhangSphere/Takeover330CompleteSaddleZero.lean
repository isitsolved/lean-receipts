import HeZhangSphere.Takeover330CompleteSaddleC

namespace HeZhang.FacialMap.Sphere.Branch330

open Site Fold Branch600
open scoped BigOperators
open private repaired_natural from HeZhangSphere.Split330IntegerHighComponent
open private oriented_ports_of_regular end_color_C from HeZhangSphere.Split330IntegerHighExclude
open private crosses_iff from HeZhangSphere.Split330IntegerHighPorts
open private height_level_high_iff from HeZhangSphere.Branch330IntegerLowCharge

variable {n : ℕ} {G : Map n} {P : Bipartition G} {r t : Face G}
variable {A B C : List (List (Fin n))}

/-- If no strict full ear is matched into B, matching balances the original B
component separately, and every one of its C contributions vanishes. -/
theorem PureIntegerCapped.saddle_B_C_zero_of_no_B_ear
    {d : PureIntegerRoute P r t A B} (p : PureIntegerCapped d)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (saddle : 2 ≤ arity P r t)
    (none : ∀ v, ¬Critical P r (center v))
    {s : Face G → Bool} (closed : p.path.Closed s)
    (ct : ConnectedSide (fun g => s g = true)) (cf : ConnectedSide (fun g => s g = false))
    {i : Fin (d.top+1)} (atSaddle : 6*(i.val+1) = height P r (corner t))
    (outT : s (tail d.orientation (p.path.removed i)) = true)
    (outH : s (head d.orientation (p.path.removed i)) = false)
    (M : Perfect G) (paired : ∀ v, Strict s true v → Strict s true (M.mate v))
    (noEar : ∀ v, FullEar P r (i.val+1) v → Strict s true v →
      ¬Via (fun z => height P r (corner t) < height P r z)
        (center (M.mate v)) (corner d.peaks.bPeak)) :
    ∀ l ∈ C, faceSaddleBCharge P r t d.peaks.bPeak s l = 0 := by
  classical
  let h := i.val+1
  let R := saddleStrictComponent P r s h d.peaks.bPeak
  have below (g : Face G) (gh : height P r (corner g) < 6*h) : s g = false :=
    (p.saddle_missed_shores part ac bc cc qa qb qc ra sq saddle none
      closed ct cf atSaddle outT outH).1 g (atSaddle ▸ gh)
  have mass := saddle_strict_component_mass d.peaks.bPeak below M paired
  dsimp only at mass
  have empty : Finset.univ.filter (fun v : Fin n =>
      FullEar P r h v ∧ Strict s true v ∧ R (M.mate v) = true) = ∅ := by
    apply Finset.eq_empty_iff_forall_not_mem.mpr
    intro v hv
    obtain ⟨_,ear,pure,hit⟩ := Finset.mem_filter.mp hv
    have path := (of_decide_eq_true hit).2
    exact noEar v ear pure (atSaddle ▸ path)
  change (∑ v : Fin n, if R v then spin P v else 0) =
      ((Finset.univ.filter (fun v : Fin n =>
        FullEar P r h v ∧ Strict s true v ∧ R (M.mate v) = true)).card : ℤ) at mass
  simp only [empty,Finset.card_empty,Nat.cast_zero] at mass
  have sum := saddle_B_charge_sum P r t d.peaks.bPeak s h cc atSaddle
  change (C.map (faceSaddleBCharge P r t d.peaks.bPeak s)).sum =
    -(∑ v : Fin n, if R v then spin P v else 0) at sum
  rw [mass,neg_zero] at sum
  have nd : C.Nodup := (List.nodup_append.mp (part.nodup_iff.mpr (faces_nodup G))).2.1
  have nn (l : List (Fin n)) (lc : l ∈ C.toFinset) : 0 ≤ -faceSaddleBCharge P r t d.peaks.bPeak s l := by
    have cl := List.mem_toFinset.mp lc
    let g : Face G := ⟨l,List.mem_toFinset.mpr (part.mem_iff.mp (by simp [cl]))⟩
    obtain ⟨rim⟩ := integer_C_rim P r part ac bc cc qa qb qc ra sq none (show g.val ∈ C from cl)
    obtain ⟨F⟩ := rim.frame part ac bc cc cl
    exact neg_nonneg.mpr (p.saddle_B_C_charge_nonpositive part ac bc cc qa qb qc ra sq saddle none
      closed ct cf atSaddle outT outH F cl).1
  have total : (∑ l ∈ C.toFinset, -faceSaddleBCharge P r t d.peaks.bPeak s l) = 0 := by
    rw [Finset.sum_neg_distrib,List.sum_toFinset _ nd,sum,neg_zero]
  intro l cl
  exact neg_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg nn).mp total l (List.mem_toFinset.mpr cl))

/-- When all B-component C charges are zero, every retained A corner
on the B cutoff is the original saddle. -/
theorem PureIntegerCapped.saddle_kept_A_eq_of_B_zero
    {d : PureIntegerRoute P r t A B} (p : PureIntegerCapped d)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (saddle : 2 ≤ arity P r t)
    (none : ∀ v, ¬Critical P r (center v))
    {s : Face G → Bool} (closed : p.path.Closed s)
    (ct : ConnectedSide (fun g => s g = true)) (cf : ConnectedSide (fun g => s g = false))
    {i : Fin (d.top+1)} (atSaddle : 6*(i.val+1) = height P r (corner t))
    (tailSaddle : tail d.orientation (p.path.removed i) = t)
    (outT : s (tail d.orientation (p.path.removed i)) = true)
    (outH : s (head d.orientation (p.path.removed i)) = false)
    (zero : ∀ l ∈ C, faceSaddleBCharge P r t d.peaks.bPeak s l = 0)
    {a : Face G} (aA : a.val ∈ A) (ah : height P r (corner a) = height P r (corner t))
    (as : s a = true) {v : Fin n} (va : v ∈ a.val)
    (vB : Via (fun z => height P r (corner t) < height P r z) (center v) (corner d.peaks.bPeak)) :
    a = t := by
  classical
  by_contra ne
  let Q := d.orientation
  let h := i.val+1
  let D (z : Site G) := height P r (corner t) < height P r z
  obtain ⟨_,_,_,_,_,unique⟩ := no_fractional_integer_kind P r part ac bc cc qa qb qc ra sq none saddle
  have regular : arity P r a = 1 := by
    have nz : arity P r a ≠ 0 := by
      intro eq
      rcases (d.peaks.vacancies a).mp eq with eq|eq|eq
      · have atRoot := vB.1
        have tr : 0 < height P r (corner t) := by omega
        rw [eq,root_height] at ah
        omega
      · rw [eq] at ah
        have := d.peaks.aAbove
        omega
      · rw [eq] at ah
        have := d.peaks.bAbove
        omega
    have lt : ¬2 ≤ arity P r a := fun two => ne (unique a two)
    omega
  have lev : height P r (corner a) = 6*h := ah.trans atSaddle.symm
  obtain ⟨e,⟨ep,et⟩⟩ := (oriented_ports_of_regular d.compatible regular lev).1.exists
  let b := head Q e
  have col := d.cyclic e
  rw [et,main_class_A_iff.mpr aA] at col
  have bB : b.val ∈ B := by
    have col' : classColor A B b = 1 := by simpa using col
    rcases (show b.val ∈ A ∨ b.val ∈ B ∨ b.val ∈ C by
      simpa [or_assoc] using part.mem_iff.mpr (List.mem_toFinset.mp b.property)) with ac'|bc'|cc'
    · rw [main_class_A_iff.mpr ac'] at col'
      exact (by decide : (0 : ZMod 3) ≠ 1) col' |>.elim
    · exact bc'
    · rw [(main_class_C_iff part).mpr cc'] at col'
      exact (by decide : (2 : ZMod 3) ≠ 1) col' |>.elim
  have aSide : a ∈ sides e := et ▸ main_tail_side Q e
  have bSide : b ∈ sides e := by rw [main_sides Q]; simp [b]
  have bh := (positive_arc_layer P r h ep b bSide).trans atSaddle
  have fixed (x : Fin n) (xa : x ∈ a.val) : d.f x = initial P r x := by
    by_cases low : level P r x < h
    · exact d.fixed x (by unfold h at low; omega)
    have hi : D (center x) := by
      change height P r (corner t) < _
      rw [←atSaddle]
      exact (height_level_high_iff P r h x).mpr (Nat.le_of_not_gt low)
    have path := (d.peaks.cover _ hi).resolve_left
      (fun xA => d.peaks.high_rim_not_split P r ne xa va xA vB)
    exact d.peaks.inward_fixed_on_B_component P r part ac bc cc qa qb qc ra sq saddle none
      d.uses d.fixed path
  have bs : s b = false := by
    cases bs : s b
    · rfl
    have someHi : ∃ x, atVertex x e ∧ h ≤ level P r x := by
      by_contra! no
      have a := no _ (.inl rfl)
      have b := no _ (.inr rfl)
      simp [layer_load,Nat.not_le_of_lt a,Nat.not_le_of_lt b] at ep
    obtain ⟨x,xe,hix⟩ := someHi
    have xa := xe.elim (fun eq => eq ▸ (side_contains aSide).1) (fun eq => eq ▸ (side_contains aSide).2)
    have xb := xe.elim (fun eq => eq ▸ (side_contains bSide).1) (fun eq => eq ▸ (side_contains bSide).2)
    have xi : D (center x) := by
      change height P r (corner t) < _
      rw [←atSaddle]
      exact (height_level_high_iff P r h x).mpr hix
    have xB := (d.peaks.cover _ xi).resolve_left
      (fun xA => d.peaks.high_rim_not_split P r ne xa va xA vB)
    obtain ⟨c,cC,_,_,neg⟩ := p.saddle_kept_B_yields_negative_C part ac bc cc qa qb qc ra sq saddle none
      closed ct cf atSaddle outT outH bB bh bs xb xB
    rw [zero _ cC] at neg
    norm_num at neg
  have sections (j : Fin (d.top+1)) :
      0 < load P (integerSection d.f (j.val+1)) (p.path.removed j) := by
    rw [p.sameRemoved]
    exact (d.route.port j).2.2
  obtain ⟨back,_,bt,_,_,ports⟩ :=
    p.path.missed_ports d.compatible d.binary (repaired_natural d (by omega)) sections closed outT outH
  have hit : 0 < load P (integerSection d.f h) e := by rwa [integer_section_unchanged P r fixed aSide]
  have cross : BondEdge s e := (crosses_iff (Q := Q) e).mpr (by
    change s (tail Q e) ≠ s b
    simp [Q,et,as,bs])
  rcases (ports e).mp ⟨cross,integer_section_retains P d.binary hit⟩ with eq|eq
  · exact ne (et.symm.trans ((congrArg (tail Q) eq).trans tailSaddle))
  · exact Bool.false_ne_true (bt.symm.trans (eq ▸ (et.symm ▸ as)))

set_option maxHeartbeats 900000 in
/-- The terminal saddle cutoff is impossible when no strict old full
ear is matched into B. At zero B charge the retained cap would need two
distinct retained A corners of the cutoff. -/
theorem PureIntegerCapped.no_terminal_saddle_cut_without_B_ear
    {d : PureIntegerRoute P r t A B} (p : PureIntegerCapped d)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (saddle : 2 ≤ arity P r t)
    (none : ∀ v, ¬Critical P r (center v))
    {s : Face G → Bool} (closed : p.path.Closed s)
    (ct : ConnectedSide (fun g => s g = true)) (cf : ConnectedSide (fun g => s g = false))
    (atSaddle : 6*(d.top+1) = height P r (corner t))
    (outT : s (tail d.orientation (p.path.removed (Fin.last d.top))) = true)
    (outH : s (head d.orientation (p.path.removed (Fin.last d.top))) = false)
    (M : Perfect G) (paired : ∀ v, Strict s true v → Strict s true (M.mate v))
    (noEar : ∀ v, FullEar P r (d.top+1) v → Strict s true v →
      ¬Via (fun z => height P r (corner t) < height P r z)
        (center (M.mate v)) (corner d.peaks.bPeak)) :
    False := by
  classical
  let c := p.endC
  let D (z : Site G) := height P r (corner t) < height P r z
  let h := d.top+1
  have tLevel : 6*((Fin.last d.top).val+1) = height P r (corner t) := by simpa using atSaddle
  obtain ⟨exit,ne,_,cs,_⟩ := p.saddle_terminal_keeps_cap_and_bounds_ears
    part ac bc cc qa qb qc ra sq saddle none closed atSaddle outT outH
  have tailSaddle : tail d.orientation (p.path.removed (Fin.last d.top)) = t := by
    rw [p.sameRemoved,d.route.arrive,exit]
  have zero := p.saddle_B_C_zero_of_no_B_ear part ac bc cc qa qb qc ra sq saddle none
    closed ct cf tLevel outT outH M paired (by simpa using noEar)
  have cC := end_color_C part p
  have ch : height P r (corner c) = height P r (corner t) :=
    (p.end_cap_layer part ac bc cc qa qb qc ra sq none).2.trans atSaddle
  obtain ⟨e,_,et,eh⟩ := p.end_close
  have es : sides e = {d.peaks.bPeak,c} := by rw [main_sides d.orientation,et,eh]
  have xPeak := (side_contains (show d.peaks.bPeak ∈ sides e by rw [es]; simp)).1
  have xc := (side_contains (show c ∈ sides e by rw [es]; simp)).1
  have xB := d.peaks.rim_in_B_component P r
    (show Via D (corner d.peaks.bPeak) (corner d.peaks.bPeak) from ⟨d.peaks.bAbove,.refl⟩) xPeak
  obtain ⟨rim⟩ := integer_C_rim P r part ac bc cc qa qb qc ra sq none (show c.val ∈ C from cC)
  obtain ⟨F⟩ := rim.frame part ac bc cc cC
  have w_c := (high_mem P r).mp F.rim.wUp
  have y_c := (high_mem P r).mp F.rim.yUp
  have contact {v : Fin n} (vc : v ∈ c.val)
      (hi : height P r (corner c) < height P r (center v)) :
      Via D (center v) (corner d.peaks.bPeak) := by
    have hd : D (center v) := by unfold D; omega
    exact (d.peaks.cover _ hd).resolve_left (fun a => d.peaks.high_rim_not_split P r ne.symm vc xc a xB)
  have wB := contact w_c.1 w_c.2.2
  have yB := contact y_c.1 y_c.2.2
  have core : faceSaddleBCharge P r t d.peaks.bPeak s c.val =
      faceLayerCoreCharge P r s h c.val := by
    unfold faceSaddleBCharge faceLayerCoreCharge
    congr 1
    apply List.map_congr_left
    intro v vc
    have iff : Via D (center v) (corner d.peaks.bPeak) ↔ h ≤ level P r v := by
      have high : h ≤ level P r v ↔ D (center v) := by
        unfold D
        rw [←atSaddle,height_level_high_iff]
      refine ⟨fun p => high.mpr p.1,fun hi => ?_⟩
      have level : height P r (corner c) < height P r (center v) := by
        rw [ch]
        exact high.mp hi
      exact contact vc level
    simp [D] at iff
    simp [iff]
  obtain ⟨out,_,formula⟩ := p.saddle_B_cutoff_core_charge part ac bc cc qa qb qc ra sq saddle none
    closed ct cf tLevel outT outH F cC ch cs wB
  change faceLayerCoreCharge P r s h c.val =
    shoreMark s F.aRise.other * (1 - shoreMark s F.bIn.other) - 1 at formula
  have cz := zero c.val cC
  have exactFormula : 0 = shoreMark s F.aRise.other * (1 - shoreMark s F.bIn.other) - 1 := by
    rw [core,formula] at cz
    exact cz.symm
  have rise : s F.aRise.other = true := by
    cases a : s F.aRise.other <;> simp [shoreMark,a] at exactFormula ⊢
  have H := F.integer_heights part ac bc cc qa qb qc ra sq none
  have arH : height P r (corner F.aRise.other) = height P r (corner t) := by
    rcases H.aRise with same|higher
    · exact same.trans ch
    · have arHigh : D (corner F.aRise.other) := by unfold D; omega
      have path : Via D (corner F.aRise.other) (corner d.peaks.bPeak) :=
        ⟨arHigh,(Relation.ReflTransGen.single ⟨Spoke.out F.aRise.xOther,arHigh,wB.1⟩).trans wB.2⟩
      have peak := d.peaks.bPeak_strict_bound P r
        (no_fractional_center_peak P r part ac bc cc qa qb qc ra sq none) path
      rcases peak with eq|lt
      · exact (main_A_not_B part F.aRiseA ((Site.corner.inj eq).symm ▸ d.peaks.bColor)).elim
      · have ph := d.peak_height
        unfold h at *
        omega
  have unique {a : Face G} (aA : a.val ∈ A) (atH : height P r (corner a) = height P r (corner t))
      (kept : s a = true) {v : Fin n} (va : v ∈ a.val) (path : Via D (center v) (corner d.peaks.bPeak)) :
      a = t := p.saddle_kept_A_eq_of_B_zero part ac bc cc qa qb qc ra sq saddle none
        closed ct cf tLevel tailSaddle outT outH zero aA atH kept va path
  have ar := unique F.aRiseA arH rise F.aRise.xOther wB
  have ao := unique F.aOutA (H.aOut.trans ch) out F.aOut.yOther yB
  exact F.rise_out_distinct (ar.trans ao.symm)

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.PureIntegerCapped.saddle_B_C_zero_of_no_B_ear
#print axioms HeZhang.FacialMap.Sphere.Branch330.PureIntegerCapped.saddle_kept_A_eq_of_B_zero

#print axioms HeZhang.FacialMap.Sphere.Branch330.PureIntegerCapped.no_terminal_saddle_cut_without_B_ear
