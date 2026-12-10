import HeZhangSphere.Sprint330CStarLayerOrder
import HeZhangSphere.Branch330MainPathCLinks

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
variable {n : ℕ} {G : Map n}
variable {A B C : List (List (Fin n))}

private theorem c_frame_exists {P : Bipartition G} {r g : Face G}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B)
    (cc : CoversOnce C) (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (free : ∀ z : Site G, ¬Critical P r z)
    (gC : g.val ∈ C) : Nonempty (CStarFrame P r g A B) := by
  obtain ⟨R⟩ := saddle_free_C_rim P r part ac bc cc qa qb qc ra sq free gC
  exact R.frame part ac bc cc gC

/-- On the cutoff layer, the positive sector can contribute only at rank
`t`. If its A neighbor is level, it can contribute only across the
removed A-to-B arc. The negative sector from a high C face occurs
when its B neighbor drops, or across that same removed arc. -/
theorem CStarFrame.suffix_charge_at_level {P Q : Bipartition G} {r p g : Face G} {k : ℕ}
    (d : LayerLinks P Q r p k) (path : EndPath Q (d.faces.length-1))
    (orient : Q = P ∨ Q = reverseMainOrientation P)
    (rank : ∀ i (hi : i < d.faces.length), (path.rank d.faces[i]).val = i)
    (j : Fin k) (t : ℕ)
    (reg : ∀ f ∈ (d.opened j).faces, arity P r f = 1)
    (portA : (tail Q (d.removed j)).val ∈ A) (portB : (head Q (d.removed j)).val ∈ B)
    (rem : 0 < load P (layerPotential P r (j.val+1)) (d.removed j))
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B)
    (cc : CoversOnce C) (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (free : ∀ z : Site G, ¬Critical P r z)
    (F : CStarFrame P r g A B) (gC : g.val ∈ C)
    (above : ∀ f, 6*(j.val+1) < height P r (corner f) → path.suffix t f = true)
    (below : ∀ f, height P r (corner f) < 6*(j.val+1) → path.suffix t f = false)
    (lev : height P r (corner g) = 6*(j.val+1)) :
    faceHighCharge P (path.suffix t) g.val =
      (if (path.rank g).val = t ∧
        (height P r (corner F.aRise.other) = 6*(j.val+1)+6 ∨
          head Q (d.removed j) = F.bIn.other) then 1 else 0) -
      (if t ≤ (path.rank g).val ∧
        (height P r (corner F.bDrop.other) < 6*(j.val+1) ∨
          (tail Q (d.removed j) = F.aOut.other ∧ head Q (d.removed j) = F.bDrop.other)) ∧
        (path.rank F.bDrop.other).val < t then 1 else 0) := by
  classical
  let s := path.suffix t
  have step (e : Edge G) : classColor A B (head Q e) = classColor A B (tail Q e)+1 := by
    have eq := main_color_step Q (classColor A B) (classColor_proper part ac bc cc) e (d.removed j)
    rw [main_class_B part portB, (main_class_A_iff (B := B)).mpr portA] at eq
    exact (sub_eq_iff_eq_add.mp (by simpa only [sub_zero] using eq)).trans (add_comm _ _)
  have H := F.heights part ac bc cc qa qb qc ra sq free
  have ports := F.oriented_ports part gC step
  have flat := F.flat_links H part ac bc cc qa qb qc ra sq free step lev
  have insertArc : MainLayerArc P Q r (j.val+1) F.bIn.other g :=
    ⟨F.bIn.edge,main_layer_of_selected P r H.bInSelected (by rw [F.bIn.sidesEq]; simp) lev,
      ports.1.1,ports.1.2⟩
  have exitArc : MainLayerArc P Q r (j.val+1) g F.aOut.other :=
    ⟨F.aOut.edge,main_layer_of_selected P r H.aOutSelected (by rw [F.aOut.sidesEq]; simp) lev,
      ports.2.1,ports.2.2⟩
  have enterOrder : (path.rank g).val = (path.rank F.bIn.other).val+1 :=
    (d.cstar_layer_arc_order path orient rank j reg rem insertArc).resolve_right
      (fun e => (main_C_not_AB part gC).2 (e.2 ▸ portB))
  have exitOrder : (path.rank F.aOut.other).val = (path.rank g).val+1 :=
    (d.cstar_layer_arc_order path orient rank j reg rem exitArc).resolve_right
      (fun e => (main_C_not_AB part gC).1 (e.1 ▸ portA))
  have pos :
      (t ≤ (path.rank g).val ∧ t ≤ (path.rank F.aRise.other).val ∧
        (path.rank F.bIn.other).val < t) ↔
      ((path.rank g).val = t ∧
        (height P r (corner F.aRise.other) = 6*(j.val+1)+6 ∨
          head Q (d.removed j) = F.bIn.other)) := by
    rcases H.aRise with same|higher
    · have same' := same.trans lev
      have rule := d.cstar_layer_arc_order path orient rank j reg rem (flat.1 same')
      have impossible : height P r (corner F.aRise.other) ≠ 6*(j.val+1)+6 := by omega
      simp only [impossible,false_or]
      constructor
      · rintro ⟨gHigh,aHigh,bLow⟩
        exact ⟨by omega,(rule.resolve_left (by omega)).2⟩
      · rintro ⟨atCut,bFirst⟩
        have aLast : tail Q (d.removed j) = F.aRise.other := by
          rcases rule with next|wrap
          · have earlier := d.cstar_layer_head_rank path rank j ((d.opened j).complete _ |>.mpr same')
            rw [bFirst] at earlier
            omega
          · exact wrap.1
        have last := d.cstar_layer_tail_rank path rank j ((d.opened j).complete _ |>.mpr lev)
        rw [aLast] at last
        exact ⟨by omega,by omega,by omega⟩
    · have eq : height P r (corner F.aRise.other) = 6*(j.val+1)+6 := by omega
      have ready : t ≤ (path.rank F.aRise.other).val :=
        decide_eq_true_eq.mp (above _ (by omega))
      simp only [eq,true_or,and_true]
      omega
  have neg :
      (t ≤ (path.rank g).val ∧ t ≤ (path.rank F.aOut.other).val ∧
        (path.rank F.bDrop.other).val < t) ↔
      (t ≤ (path.rank g).val ∧
        (height P r (corner F.bDrop.other) < 6*(j.val+1) ∨
          (tail Q (d.removed j) = F.aOut.other ∧ head Q (d.removed j) = F.bDrop.other)) ∧
        (path.rank F.bDrop.other).val < t) := by
    constructor
    · rintro ⟨gHigh,aHigh,bLow⟩
      refine ⟨gHigh,?_,bLow⟩
      rcases H.bDrop with same|lower
      · exact Or.inr ((d.cstar_layer_arc_order path orient rank j reg rem (flat.2 (same.trans lev))).resolve_left
          (by omega))
      · exact Or.inl (by omega)
    · rintro ⟨gHigh,_,bLow⟩
      exact ⟨gHigh,by omega,bLow⟩
  rw [F.charge_cases H part _ _ above below,if_pos lev]
  have mark (f : Face G) : shoreMark s f = if t ≤ (path.rank f).val then 1 else 0 := by
    simp [s,shoreMark,EndPath.suffix]
  change shoreMark s g * (shoreMark s F.aRise.other * (1-shoreMark s F.bIn.other) -
    shoreMark s F.aOut.other * (1-shoreMark s F.bDrop.other)) = _
  rw [mul_sub]
  simp only [mark]
  have value (a b c : ℕ) :
      (if t ≤ a then (1 : ℤ) else 0) * ((if t ≤ b then 1 else 0) *
        (1 - if t ≤ c then 1 else 0)) = if t ≤ a ∧ t ≤ b ∧ c < t then 1 else 0 := by
    by_cases ha : t ≤ a <;> by_cases hb : t ≤ b <;> by_cases hc : t ≤ c <;>
      simp [ha,hb,hc,← not_le]
  simp only [value,pos,neg]


/-- Both lower neighbors of a C hexagon immediately above the cutoff
being outside the suffix produces exactly one unit of negative charge. -/
theorem CStarFrame.charge_above_cutoff_of_two_low
    {P : Bipartition G} {r g : Face G}
    (F : CStarFrame P r g A B) (H : CStarHeights F)
    (part : (A ++ B ++ C).Perm G.faces) (s : Face G → Bool) (h : ℕ)
    (above : ∀ f, 6*h < height P r (corner f) → s f = true)
    (below : ∀ f, height P r (corner f) < 6*h → s f = false)
    (lev : height P r (corner g) = 6*(h+1))
    (aLow : s F.aDrop.other = false) (bLow : s F.bDrop.other = false) :
    faceHighCharge P s g.val = -1 := by
  have ne : height P r (corner g) ≠ 6*h := by omega
  rw [F.charge_cases H part s h above below,if_neg ne,if_pos lev]
  norm_num [shoreMark,aLow,bLow]

private theorem list_sum_nonpos_of_nonpos (l : List ℤ) (h : ∀ x ∈ l, x ≤ 0) :
    l.sum ≤ 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := ih (fun x hx => h x (by simp [hx]))
    simp only [List.sum_cons]
    omega

private theorem one_layer_cut_bounds {P Q : Bipartition G} {r p : Face G} {k : ℕ}
    (d : LayerLinks P Q r p k) (path : EndPath Q (d.faces.length-1)) (j : Fin k) (t : ℕ)
    (cut : ∀ f, path.suffix t f = true ↔ 6*(j.val+1) < height P r (corner f) ∨
      (f ∈ (d.opened j).faces ∧ t ≤ (path.rank f).val)) :
    (∀ f, 6*(j.val+1) < height P r (corner f) → path.suffix t f = true) ∧
      (∀ f, height P r (corner f) < 6*(j.val+1) → path.suffix t f = false) := by
  refine ⟨fun f hi => (cut f).mpr (Or.inl hi), ?_⟩
  intro f lo
  apply Bool.eq_false_iff.mpr
  intro yes
  rcases (cut f).mp yes with hi|⟨fm,_⟩
  · omega
  · have eq := (d.opened j).complete f |>.mp fm
    omega

/-- A positive C contribution is one unit at the first rank of the suffix. -/
theorem LayerLinks.cstar_positive_at_cutoff
    {P Q : Bipartition G} {r p : Face G} {k : ℕ}
    (d : LayerLinks P Q r p k) (path : EndPath Q (d.faces.length-1))
    (orient : Q = P ∨ Q = reverseMainOrientation P)
    (rank : ∀ i (hi : i < d.faces.length), (path.rank d.faces[i]).val = i)
    (j : Fin k) (t : ℕ)
    (portA : (tail Q (d.removed j)).val ∈ A) (portB : (head Q (d.removed j)).val ∈ B)
    (rem : 0 < load P (layerPotential P r (j.val+1)) (d.removed j))
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B)
    (cc : CoversOnce C) (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (free : ∀ z : Site G, ¬Critical P r z)
    (cut : ∀ f, path.suffix t f = true ↔ 6*(j.val+1) < height P r (corner f) ∨
      (f ∈ (d.opened j).faces ∧ t ≤ (path.rank f).val))
    {f : Face G} (fC : f.val ∈ C) (pos : 0 < faceHighCharge P (path.suffix t) f.val) :
    (path.rank f).val = t ∧ height P r (corner f) = 6*(j.val+1) ∧ faceHighCharge P (path.suffix t) f.val = 1 ∧
      ∃ F : CStarFrame P r f A B, height P r (corner F.aRise.other) = 6*(j.val+1)+6 ∨
        head Q (d.removed j) = F.bIn.other := by
  classical
  obtain ⟨above,below⟩ := one_layer_cut_bounds d path j t cut
  obtain ⟨p',_,_,_,_,_,highest,slots⟩ :=
    saddle_free_top_level P r part ac bc cc qa qb qc ra sq free
  have peak : p = p' := by
    exact Classical.byContradiction (fun ne =>
      (not_lt_of_ge (d.peakLevel.symm ▸ d.belowPeak p')) (highest p ne))
  have reg (f) (fm : f ∈ (d.opened j).faces) : arity P r f = 1 := by
    have eq := (d.opened j).complete f |>.mp fm
    have nr : f ≠ r := by
      intro e
      rw [e,d.rootLevel] at eq
      omega
    have np : f ≠ p' := by
      intro e
      rw [←peak] at e
      rw [e,d.peakLevel] at eq
      have := j.isLt
      omega
    simp [slots,nr,np]
  obtain ⟨F⟩ := c_frame_exists (P := P) (r := r) (g := f) part ac bc cc qa qb qc ra sq free fC
  change 0 < faceHighCharge P (path.suffix t) f.val at pos
  have lev : height P r (corner f) = 6*(j.val+1) := by
    apply Classical.byContradiction
    intro ne
    have eq := F.charge_cases (F.heights part ac bc cc qa qb qc ra sq free)
      part _ _ above below
    rw [if_neg ne] at eq
    rw [eq] at pos
    split at pos
    · cases a : path.suffix t F.aDrop.other <;> cases b : path.suffix t F.bDrop.other <;>
        norm_num [shoreMark,a,b] at pos
    · omega
  have eq := F.suffix_charge_at_level d path orient rank j t reg portA portB rem
    part ac bc cc qa qb qc ra sq free fC above below lev
  rw [eq] at pos
  split at pos
  · rename_i yes
    refine ⟨yes.1,lev,?_,F,yes.2⟩
    rw [eq,if_pos yes]
    split at pos
    · omega
    · rename_i no
      simp [no]
  · split at pos <;> omega

/-- If a C hexagon has negative charge at a balanced one-layer suffix,
the first face of that suffix is a C hexagon with positive charge. Its
high A neighbor either rises or reaches its B neighbor across the
removed edge. -/
theorem LayerLinks.cstar_negative_forces_cutoff_positive
    {P Q : Bipartition G} {r p : Face G} {k : ℕ}
    (d : LayerLinks P Q r p k) (path : EndPath Q (d.faces.length-1))
    (orient : Q = P ∨ Q = reverseMainOrientation P)
    (rank : ∀ i (hi : i < d.faces.length), (path.rank d.faces[i]).val = i)
    (j : Fin k) (t : ℕ)
    (portA : (tail Q (d.removed j)).val ∈ A) (portB : (head Q (d.removed j)).val ∈ B)
    (rem : 0 < load P (layerPotential P r (j.val+1)) (d.removed j))
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B)
    (cc : CoversOnce C) (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (free : ∀ z : Site G, ¬Critical P r z)
    (cut : ∀ f, path.suffix t f = true ↔ 6*(j.val+1) < height P r (corner f) ∨
      (f ∈ (d.opened j).faces ∧ t ≤ (path.rank f).val))
    (zero : charge P (path.suffix t) true = 0) {g : Face G} (gC : g.val ∈ C)
    (negative : faceHighCharge P (path.suffix t) g.val < 0) :
    ∃ f : Face G, f.val ∈ C ∧ (path.rank f).val = t ∧
      height P r (corner f) = 6*(j.val+1) ∧ faceHighCharge P (path.suffix t) f.val = 1 ∧
      ∃ F : CStarFrame P r f A B, height P r (corner F.aRise.other) = 6*(j.val+1)+6 ∨
        head Q (d.removed j) = F.bIn.other := by
  classical
  have positive : ∃ f ∈ C, 0 < faceHighCharge P (path.suffix t) f := by
    apply Classical.byContradiction
    intro no
    have all (f) (fC : f ∈ C) : faceHighCharge P (path.suffix t) f ≤ 0 :=
      le_of_not_gt (fun h => no ⟨f,fC,h⟩)
    rw [high_charge_by_class _ _ cc] at zero
    obtain ⟨left,right,split⟩ := List.mem_iff_append.mp gC
    have bounds (l : List (List (Fin n))) (sub : ∀ f ∈ l, f ∈ C) :
        (l.map (faceHighCharge P (path.suffix t))).sum ≤ 0 := by
      apply list_sum_nonpos_of_nonpos
      intro x hx
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hx
      exact all f (sub f hf)
    have l := bounds left (fun f hf => by rw [split]; simp [hf])
    have u := bounds right (fun f hf => by rw [split]; simp [hf])
    rw [split,List.map_append,List.sum_append,List.map_cons,List.sum_cons] at zero
    omega
  obtain ⟨fval,fC,pos⟩ := positive
  let f : Face G := ⟨fval,List.mem_toFinset.mpr
    (part.mem_iff.mp (show fval ∈ A ++ B ++ C by simp [fC]))⟩
  exact ⟨f,fC,d.cstar_positive_at_cutoff path orient rank j t portA portB rem
    part ac bc cc qa qb qc ra sq free cut fC pos⟩

/-- A balanced suffix whose first face belongs to A or B excludes a
negative contribution from every C hexagon. -/
theorem LayerLinks.no_negative_cstar_of_balanced_nonc_cut
    {P Q : Bipartition G} {r p : Face G} {k : ℕ}
    (d : LayerLinks P Q r p k) (path : EndPath Q (d.faces.length-1))
    (orient : Q = P ∨ Q = reverseMainOrientation P)
    (rank : ∀ i (hi : i < d.faces.length), (path.rank d.faces[i]).val = i)
    (j : Fin k) (t : ℕ)
    (portA : (tail Q (d.removed j)).val ∈ A) (portB : (head Q (d.removed j)).val ∈ B)
    (rem : 0 < load P (layerPotential P r (j.val+1)) (d.removed j))
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B)
    (cc : CoversOnce C) (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (free : ∀ z : Site G, ¬Critical P r z)
    (cut : ∀ f, path.suffix t f = true ↔ 6*(j.val+1) < height P r (corner f) ∨
      (f ∈ (d.opened j).faces ∧ t ≤ (path.rank f).val))
    (zero : charge P (path.suffix t) true = 0) {first g : Face G}
    (firstRank : (path.rank first).val = t) (firstAB : first.val ∈ A ∨ first.val ∈ B)
    (gC : g.val ∈ C) :
    0 ≤ faceHighCharge P (path.suffix t) g.val := by
  apply le_of_not_gt
  intro neg
  obtain ⟨f,fC,fRank,_⟩ := d.cstar_negative_forces_cutoff_positive path orient rank j t
    portA portB rem part ac bc cc qa qb qc ra sq free cut zero gC neg
  have eq : f = first := path.rank.injective (Fin.ext (fRank.trans firstRank.symm))
  subst f
  exact firstAB.elim (main_C_not_AB part fC).1 (main_C_not_AB part fC).2


/-- A balanced cut starting at A or B cannot leave both drop neighbors
of a C hexagon immediately above its layer on the low side. -/
theorem LayerLinks.no_upper_cstar_two_low_of_balanced
    {P Q : Bipartition G} {r p : Face G} {k : ℕ}
    (d : LayerLinks P Q r p k) (path : EndPath Q (d.faces.length-1))
    (orient : Q = P ∨ Q = reverseMainOrientation P)
    (rank : ∀ i (hi : i < d.faces.length), (path.rank d.faces[i]).val = i)
    (j : Fin k) (t : ℕ)
    (portA : (tail Q (d.removed j)).val ∈ A) (portB : (head Q (d.removed j)).val ∈ B)
    (rem : 0 < load P (layerPotential P r (j.val+1)) (d.removed j))
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B)
    (cc : CoversOnce C) (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (free : ∀ z : Site G, ¬Critical P r z)
    (cut : ∀ f, path.suffix t f = true ↔ 6*(j.val+1) < height P r (corner f) ∨
      (f ∈ (d.opened j).faces ∧ t ≤ (path.rank f).val))
    (zero : charge P (path.suffix t) true = 0) {first g : Face G}
    (firstRank : (path.rank first).val = t) (firstAB : first.val ∈ A ∨ first.val ∈ B)
    (gC : g.val ∈ C) (F : CStarFrame P r g A B)
    (lev : height P r (corner g) = 6*(j.val+1+1))
    (aLow : path.suffix t F.aDrop.other = false)
    (bLow : path.suffix t F.bDrop.other = false) : False := by
  obtain ⟨above,below⟩ := one_layer_cut_bounds d path j t cut
  have H := F.heights part ac bc cc qa qb qc ra sq free
  have neg := F.charge_above_cutoff_of_two_low H part _ (j.val+1) above below lev aLow bLow
  have nonnegative := d.no_negative_cstar_of_balanced_nonc_cut path orient rank j t
    portA portB rem part ac bc cc qa qb qc ra sq free cut zero firstRank firstAB gC
  omega


/-- A balanced suffix cannot contain two distinct negatively charged C hexagons. -/
theorem LayerLinks.no_two_negative_cstars_of_balanced
    {P Q : Bipartition G} {r p : Face G} {k : ℕ}
    (d : LayerLinks P Q r p k) (path : EndPath Q (d.faces.length-1))
    (orient : Q = P ∨ Q = reverseMainOrientation P)
    (rank : ∀ i (hi : i < d.faces.length), (path.rank d.faces[i]).val = i)
    (j : Fin k) (t : ℕ)
    (portA : (tail Q (d.removed j)).val ∈ A) (portB : (head Q (d.removed j)).val ∈ B)
    (rem : 0 < load P (layerPotential P r (j.val+1)) (d.removed j))
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B)
    (cc : CoversOnce C) (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (free : ∀ z : Site G, ¬Critical P r z)
    (cut : ∀ f, path.suffix t f = true ↔ 6*(j.val+1) < height P r (corner f) ∨
      (f ∈ (d.opened j).faces ∧ t ≤ (path.rank f).val))
    (zero : charge P (path.suffix t) true = 0) {g h : Face G}
    (gC : g.val ∈ C) (hC : h.val ∈ C) (ne : g ≠ h)
    (negG : faceHighCharge P (path.suffix t) g.val < 0)
    (negH : faceHighCharge P (path.suffix t) h.val < 0) : False := by
  classical
  let q := faceHighCharge P (path.suffix t)
  obtain ⟨f,fC,fRank,_,fOne,_⟩ := d.cstar_negative_forces_cutoff_positive path orient rank j t
    portA portB rem part ac bc cc qa qb qc ra sq free cut zero gC negG
  have other (v : List (Fin n)) (vC : v ∈ C) (vf : v ≠ f.val) : q v ≤ 0 := by
    apply le_of_not_gt
    intro pos
    let a : Face G := ⟨v,List.mem_toFinset.mpr
      (part.mem_iff.mp (show v ∈ A ++ B ++ C by simp [vC]))⟩
    have aRank := (d.cstar_positive_at_cutoff path orient rank j t portA portB rem
      part ac bc cc qa qb qc ra sq free cut (f := a) vC pos).1
    have eq : a = f := path.rank.injective (Fin.ext (aRank.trans fRank.symm))
    exact vf (congrArg Subtype.val eq)
  have gf : g.val ≠ f.val := by
    intro eq
    rw [eq,fOne] at negG
    omega
  have hf : h.val ≠ f.val := by
    intro eq
    rw [eq,fOne] at negH
    omega
  have hg : h.val ≠ g.val := fun eq => ne (Subtype.ext eq.symm)
  let S := C.toFinset
  have fn : f.val ∈ S := List.mem_toFinset.mpr fC
  have gn : g.val ∈ S.erase f.val := Finset.mem_erase.mpr ⟨gf,List.mem_toFinset.mpr gC⟩
  have hn : h.val ∈ (S.erase f.val).erase g.val :=
    Finset.mem_erase.mpr ⟨hg,Finset.mem_erase.mpr ⟨hf,List.mem_toFinset.mpr hC⟩⟩
  have rest : ∑ v ∈ (((S.erase f.val).erase g.val).erase h.val), q v ≤ 0 := by
    apply Finset.sum_nonpos
    intro v vm
    have hv := (Finset.mem_erase.mp vm).2
    have gv := (Finset.mem_erase.mp hv).2
    obtain ⟨vf,vS⟩ := Finset.mem_erase.mp gv
    exact other v (List.mem_toFinset.mp vS) vf
  have nd := (List.nodup_append.mp (part.nodup_iff.mpr (faces_nodup G))).2.1
  rw [high_charge_by_class _ _ cc,← List.sum_toFinset _ nd] at zero
  change (∑ v ∈ S, q v) = 0 at zero
  rw [← S.sum_erase_add q fn,← (S.erase f.val).sum_erase_add q gn,
    ← ((S.erase f.val).erase g.val).sum_erase_add q hn] at zero
  change q f.val = 1 at fOne
  change q g.val < 0 at negG
  change q h.val < 0 at negH
  omega

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.CStarFrame.suffix_charge_at_level
#print axioms HeZhang.FacialMap.Sphere.Branch330.LayerLinks.cstar_negative_forces_cutoff_positive
#print axioms HeZhang.FacialMap.Sphere.Branch330.LayerLinks.no_negative_cstar_of_balanced_nonc_cut
#print axioms HeZhang.FacialMap.Sphere.Branch330.CStarFrame.charge_above_cutoff_of_two_low
#print axioms HeZhang.FacialMap.Sphere.Branch330.LayerLinks.no_upper_cstar_two_low_of_balanced
#print axioms HeZhang.FacialMap.Sphere.Branch330.LayerLinks.cstar_positive_at_cutoff
#print axioms HeZhang.FacialMap.Sphere.Branch330.LayerLinks.no_two_negative_cstars_of_balanced
