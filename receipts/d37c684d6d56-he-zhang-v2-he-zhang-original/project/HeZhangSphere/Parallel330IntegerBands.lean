import HeZhangSphere.Branch330Mixed
import HeZhangSphere.Branch330MainPathFullLevel
import HeZhangSphere.ShortCovered
import HeZhangSphere.Branch330InwardCut
import HeZhangSphere.Branch411DoubleCutPrefixes

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600 Seam
open private mixed_slots from HeZhangSphere.Branch330Mixed
open private no_three_of_330 from HeZhangSphere.Branch330MainPathFullLevel
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)
variable {A B C : List (List (Fin n))}

theorem strand_band_repair_with_start {q p : Face G} (a : Strand P r q (corner p)) :
    ∃ f : Fin n → ℚ, Binary P f ∧ (supp P f).card = (supp P (initial P r)).card ∧
      (∀ x, level P r x < height P r (corner q)/6 → f x = initial P r x) ∧
      (∀ g, occupancyQ P f g = arity P r g + (if g = p then 1 else 0) - (if g = q then 1 else 0)) ∧
      InwardBands P r f ∧ InwardUses P r q f ∧
      (q = p ∨ ∃ d b w, Inward P r q d b w ∧
        ∀ v, level P r v = height P r (corner q)/6 →
          f v = initial P r v - (if v = b then 1 else 0) - (if v = w then 1 else 0)) := by
  classical
  generalize eq : corner p = dst at a
  induction a with
  | peak z =>
    cases eq
    refine ⟨initial P r,fun e => ?_,rfl,fun _ _ => rfl,fun g => ?_,
      (fun _ => .inl (fun _ _ => rfl)),fun _ _ _ ne => False.elim (ne rfl),.inl rfl⟩
    · unfold initial; rw [height_load]; split_ifs <;> simp
    · rw [initial_occ]; ring
  | blackEnd | whiteEnd => cases eq
  | @extend q t b w s mv path ih =>
    obtain ⟨f,bin,size,low,occ,bands,uses,_⟩ := ih eq
    obtain ⟨newBin,newSize⟩ := mv.splice P r f bin low
    obtain ⟨lb,lw,rise⟩ := mv.band P r
    refine ⟨inwardPotential f b w,newBin,newSize.trans size,?_,?_,?_,?_,?_⟩
    · intro x hx
      have xb : x ≠ b := by rintro rfl; omega
      have xw : x ≠ w := by rintro rfl; omega
      simp [inwardPotential,xb,xw,low x (by omega)]
    · intro g; rw [mv.transfers P r,occ]; ring
    · intro j
      by_cases hj : j = level P r b
      · subst j
        exact .inr ⟨q,t,b,w,mv,rfl,lw.trans lb.symm,fun x hx => by
          simp only [inwardPotential,low x (by omega)]⟩
      have unchanged {x} (hx : level P r x = j) : inwardPotential f b w x = f x := by
        have xb : x ≠ b := fun eq => hj (eq ▸ hx).symm
        have xw : x ≠ w := by rintro rfl; omega
        simp [inwardPotential,xb,xw]
      rcases bands j with fixed|⟨q',p',b',w',mv',lb',lw',value⟩
      · exact .inl (fun x hx => (unchanged hx).trans (fixed x hx))
      · exact .inr ⟨q',p',b',w',mv',lb',lw',fun x hx => (unchanged hx).trans (value x hx)⟩

    · intro c proper v ne
      by_cases hit : v = b ∨ v = w
      · exact ⟨q,t,b,w,mv,rfl,hit⟩
      · have keep : inwardPotential f b w v = f v := by simp [inwardPotential,(not_or.mp hit).1,(not_or.mp hit).2]
        have path := uses c proper v (fun e => ne (keep.trans e))
        rwa [←mv.same_color P r c proper] at path

    · refine Or.inr ⟨t,b,w,mv,fun v hv => ?_⟩
      simp only [inwardPotential,low v (by omega)]

/-- The integer-only repair keeps the individual inward moves as well as
the exact occupancy and support budget. -/
theorem integer_only_banded_occupancy
    (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) {t : Face G}
    (saddle : 2 ≤ arity P r t) (none : ∀ v : Fin n, ¬Critical P r (center v)) :
    ∃ (p a : Face G) (f : Fin n → ℚ), p.val ∈ B ∧ p ≠ r ∧ arity P r p = 0 ∧
      a.val ∈ A ∧ height P r (corner t) < height P r (corner a) ∧
      Binary P f ∧ (supp P f).card + 3 = 2*A.length+B.length ∧
      (∀ v, level P r v < height P r (corner t)/6 → f v = initial P r v) ∧
      InwardBands P r f ∧ InwardUses P r t f ∧ Strand P r t (corner a) ∧
      (∃ d b w, Inward P r t d b w ∧
        ∀ v, level P r v = height P r (corner t)/6 →
          f v = initial P r v - (if v = b then 1 else 0) - (if v = w then 1 else 0)) ∧
      ∀ g, occupancyQ P f g = if g = r ∨ g = p then 0 else 1 := by
  classical
  obtain ⟨_,_,_,_,_,unique⟩ := no_fractional_integer_kind P r part ac bc cc qa qb qc ra sq none saddle
  obtain ⟨p,_,pb,pr,p0,_,_,_,_⟩ := integer_only_occupancy P r part ac bc cc qa qb qc ra sq saddle none
  obtain ⟨_,a,_,land⟩ := integer_port P r part ac bc cc qa qb qc ra sq saddle
  let col := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  obtain ⟨ar,a0,ca⟩ := land.integer_data P r col proper
  have aA : a.val ∈ A := by
    have ca' : col a = 0 := ca.trans (by simp [col,classColor,ra])
    by_contra h
    by_cases b : a.val ∈ B <;> simp [col,classColor,h,b] at ca'
    all_goals revert ca'; decide
  have ap : a ≠ p := fun eq => main_A_not_B part aA (eq.symm ▸ pb)
  have path := land.integer_strand P r
  have rise (g : Face G) (z : Site G) (walk : Strand P r g z) (eq : z = corner a) :
      g = a ∨ height P r (corner g) < height P r (corner a) := by
    induction walk with
    | peak z => exact Or.inl (Site.corner.inj eq)
    | blackEnd | whiteEnd => cases eq
    | extend step _ ih =>
      have h := step.rise
      rcases ih eq with e|e
      · subst_vars; right; omega
      · right; omega
  obtain ⟨f,bin,size,low,formula,bands,uses,beginning⟩ := strand_band_repair_with_start P r path
  have ta : t ≠ a := by intro e; rw [e,a0] at saddle; omega
  have slots := mixed_slots P r part ac bc cc qa qb qc ra sq unique pr ar ap.symm p0 a0
  refine ⟨p,a,f,pb,pr,p0,aA,(rise t _ path rfl).resolve_left ta,bin,?_,low,bands,uses,path,beginning.resolve_left ta,?_⟩
  · rw [size]
    change (Branch222.support P (initial P r)).card + 3 = _
    rw [Branch222.initial_support]
    exact (exact_profile P r part ac bc cc qa qb qc ra sq).2.2.2
  · intro g
    rw [formula]
    have eq := slots g
    by_cases gr : g = r
    · subst g; simp [pr.symm] at eq ⊢; linarith
    by_cases gp : g = p
    · subst g; simp [pr] at eq ⊢; linarith
    simp [gr,gp] at eq ⊢
    linarith

/-- Levels at least two bands below the first inward move retain their
original cut boundary. -/
theorem integer_inward_boundary_below {f : Fin n → ℚ} (bands : InwardBands P r f)
    {h : ℕ} (fixed : ∀ v, level P r v < h → f v = initial P r v)
    {s : Face G → Bool} {k : ℕ} (before : k+1 < h)
    (cut : ∀ e : Edge G, s (left G e) ≠ s (right G e) →
      f (src G e) = (k : ℚ) ∧ f (dst G e) = (k : ℚ)) :
    BoundaryAt s (level P r) k := by
  have same {v} (eq : f v = (k : ℚ)) : level P r v = k := by
    have bound : level P r v ≤ k+1 := by
      have h : (level P r v : ℚ) ≤ (k : ℚ)+1 := by
        rcases bands.range P r v with h|h <;> unfold initial at h <;> linarith
      exact_mod_cast h
    rw [fixed v (bound.trans_lt before),initial] at eq
    exact_mod_cast eq
  exact fun e ecut =>
    ⟨same (cut e ecut).1,same (cut e ecut).2⟩

/-- Below the last pre-saddle band, every boundary edge of the repaired
potential is an original level edge. Two vertices of the saddle face
certify a large high shore and the saddle is too tall to be its square cap. -/
theorem integer_inward_no_low_cut
    (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (sq : r.val.length = 4) (separate : ¬Disk.AdjacentSquares G)
    {t : Face G} (saddle : 2 ≤ arity P r t) {f : Fin n → ℚ}
    (bands : InwardBands P r f)
    (fixed : ∀ v, level P r v < height P r (corner t)/6 → f v = initial P r v)
    {s : Face G → Bool} {k : ℕ} (before : k+1 < height P r (corner t)/6) (pos : 0 < k)
    (cut : ∀ e : Edge G, s (left G e) ≠ s (right G e) → f (src G e) = (k : ℚ) ∧ f (dst G e) = (k : ℚ))
    (zero : charge P s (!s r) = 0) (side : s t = !s r) : False := by
  classical
  have old := integer_inward_boundary_below P r bands fixed before cut
  have high {v} (vt : v ∈ t.val) : k < level P r v := by
    have rad := height_of_radius P r vt
    cases c : P.part v <;> simp [phase,c] at rad <;> unfold level <;> omega
  have on {v} (vt : v ∈ t.val) : highShore P r s k v = true :=
    decide_eq_true ⟨high vt,side ▸ strict_off_level old (high vt).ne' vt⟩
  obtain ⟨v,vt⟩ := List.exists_mem_of_length_pos
    (l := t.val) (by have len := (G.facial _ (List.mem_toFinset.mp t.property)).2; omega)
  obtain ⟨x,y,xy,tx,ty⟩ := two_neighbors (List.mem_toFinset.mp t.property) vt
  let col := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  exact Disk.no_balanced_original_level_of_tall_face P r sq old zero pos separate
    (no_three_of_330 part ac bc cc qa qb qc)
    ⟨x,y,on (touch_ends tx).2,on (touch_ends ty).2,xy⟩ col proper
    (saddle_root_color P r col proper saddle) (by omega) ⟨v,vt,on vt⟩
/-- A nonempty old high region of a balanced low-layer cut must be on
the saddle side. Each pure white ear traces to one of the two terminal
rays by its actual adjacent fan. -/
theorem double_integer_saddle_on_old_high_shore
    (sq : r.val.length = 4) {t : Face G} (saddle : 2 ≤ arity P r t)
    {x y : Fin n} (xy : x ≠ y) (wx : LowWedge P r t x) (wy : LowWedge P r t y)
    {s : Face G → Bool} {k : ℕ} (before : 6*k < height P r (corner t))
    (cut : BoundaryAt s (level P r) k) (zero : charge P s (!s r) = 0)
    (hit : ∃ v, highShore P r s k v = true) : s t = !s r := by
  classical
  obtain ⟨v,vh⟩ := hit
  obtain ⟨u,ur⟩ := List.exists_mem_of_length_pos (l := r.val) (by omega)
  have off : highShore P r s k u = false := by
    cases e : highShore P r s k u
    · rfl
    · have bad := (of_decide_eq_true e).2 r ur
      cases h : s r <;> simp [h] at bad
  have crosses := at_least_three_crossings (G := G) (highShore P r s k) ⟨v,vh⟩ ⟨u,off⟩
  have bound := opposite_charge_bound P r cut
  rw [zero] at bound
  have ears : 0 < (lowWhites P r s k).card := by omega
  obtain ⟨w,wm⟩ := Finset.card_pos.mp ears
  obtain ⟨white,lev,pure⟩ := (Finset.mem_filter.mp wm).2
  obtain ⟨q,b,fan,qh,bw,wq⟩ := strict_white_has_fan P r cut white lev pure
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,arr,_,side,_⟩ :=
    Branch411.doubleCut_fan_terminal_pair P r cut sq saddle wx wy xy before fan qh
  have same := next_white_unique fan.2.1 bw arr.across wq arr.leftOld
  exact side.symm.trans (pure _ (same ▸ arr.wedge.1))

/-- A positive far-side face rules out all positive repaired cut levels
at least two bands below the integer double saddle. -/
theorem integer_inward_no_occupied_low_cut
    (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (separate : ¬Disk.AdjacentSquares G)
    {t : Face G} (saddle : 2 ≤ arity P r t) (none : ∀ v : Fin n, ¬Critical P r (center v))
    {f : Fin n → ℚ} (bands : InwardBands P r f)
    (fixed : ∀ v, level P r v < height P r (corner t)/6 → f v = initial P r v)
    {s : Face G → Bool} {k : ℕ} (before : k+1 < height P r (corner t)/6) (pos : 0 < k)
    (cut : ∀ e : Edge G, s (left G e) ≠ s (right G e) → f (src G e) = (k : ℚ) ∧ f (dst G e) = (k : ℚ))
    (zero : charge P s (!s r) = 0) {g : Face G} (far : s g = !s r)
    (occupied : 0 < occupancyQ P f g) : False := by
  classical
  obtain ⟨x,y,xy,wx,wy,_⟩ := no_fractional_integer_kind P r part ac bc cc qa qb qc ra sq none saddle
  obtain ⟨v,vg,pure,ne⟩ := occupied_strict P cut g occupied
  have high : (k : ℚ) < f v := by
    rcases lt_or_gt_of_ne ne with lt|gt
    · have bad := (bands.low_shore P r cut v lt g vg).symm.trans far
      cases h : s r <;> simp [h] at bad
    · exact gt
  have oldHigh : k < level P r v := by
    have bound : f v ≤ (level P r v : ℚ) := by
      rcases bands.range P r v with e|e <;> unfold initial at e <;> linarith
    exact_mod_cast high.trans_le bound
  have side := double_integer_saddle_on_old_high_shore P r sq saddle xy wx wy
    (by omega) (integer_inward_boundary_below P r bands fixed before cut) zero
    ⟨v,decide_eq_true ⟨oldHigh,far ▸ pure⟩⟩
  exact integer_inward_no_low_cut P r part ac bc cc qa qb qc sq separate saddle bands fixed before pos cut zero side

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.integer_only_banded_occupancy
#print axioms HeZhang.FacialMap.Sphere.Branch330.integer_inward_no_low_cut

#print axioms HeZhang.FacialMap.Sphere.Branch330.integer_inward_boundary_below
#print axioms HeZhang.FacialMap.Sphere.Branch330.double_integer_saddle_on_old_high_shore
#print axioms HeZhang.FacialMap.Sphere.Branch330.integer_inward_no_occupied_low_cut

#print axioms HeZhang.FacialMap.Sphere.Branch330.strand_band_repair_with_start
