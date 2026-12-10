import HeZhangSphere.Branch330MainPathChargeOrder
import HeZhangSphere.Branch330MainPathCCompensation
import HeZhangSphere.Branch330MainPathLayerInterior
import HeZhangSphere.Sprint330CStarInterior

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
variable {n : ℕ} {G : Map n}
variable {A B C : List (List (Fin n))}

/-- A proper layer suffix that keeps a C face can be balanced only
when precisely the first B face of the layer remains outside. -/
theorem LayerLinks.balanced_keep_C_omits_first_B {P Q : Bipartition G} {r p : Face G} {k : ℕ}
    (d : LayerLinks P Q r p k) (path : EndPath Q (d.faces.length-1))
    (orient : Q = P ∨ Q = reverseMainOrientation P)
    (rank : ∀ (i : ℕ) (hi : i < d.faces.length), (path.rank d.faces[i]).val = i)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (free : ∀ z : Site G, ¬Critical P r z)
    (j : Fin k) (reg : ∀ f ∈ (d.opened j).faces, arity P r f = 1)
    (portA : (tail Q (d.removed j)).val ∈ A) (portB : (head Q (d.removed j)).val ∈ B)
    (rem : 0 < load P (layerPotential P r (j.val+1)) (d.removed j))
    (t : ℕ) (cut : ∀ g : Face G, path.suffix t g = true ↔
      6*(j.val+1) < height P r (corner g) ∨
        (g ∈ (d.opened j).faces ∧ t ≤ (path.rank g).val))
    (miss : ∃ g ∈ (d.opened j).faces, (path.rank g).val < t)
    (keep : ∃ g : Face G, g.val ∈ C ∧ g ∈ (d.opened j).faces ∧ t ≤ (path.rank g).val)
    (zero : charge P (path.suffix t) true = 0) :
    t = (path.rank (head Q (d.removed j))).val+1 := by
  classical
  let s := path.suffix t
  let h := j.val+1
  let b := head Q (d.removed j)
  have step (e : Edge G) : classColor A B (head Q e) = classColor A B (tail Q e)+1 := by
    have eq := main_color_step Q (classColor A B) (classColor_proper part ac bc cc) e (d.removed j)
    rw [main_class_B part portB, (main_class_A_iff (B := B)).mpr portA] at eq
    exact (sub_eq_iff_eq_add.mp (by simpa only [sub_zero] using eq)).trans (add_comm _ _)
  have above (g : Face G) (hi : 6*h < height P r (corner g)) : s g = true := (cut g).mpr (.inl hi)
  have below (g : Face G) (lo : height P r (corner g) < 6*h) : s g = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    rcases (cut g).mp yes with hi|⟨gm,_⟩
    · omega
    · have eq := (d.opened j).complete g |>.mp gm
      omega
  have rank_low {g : Face G} (lo : (path.rank g).val < t) : s g = false := by
    simp [s,EndPath.suffix,not_le_of_gt lo]
  have rank_high {g : Face G} (hi : t ≤ (path.rank g).val) : s g = true :=
    decide_eq_true hi
  obtain ⟨z,F,zC,zm,zt,_,zBefore,zQ⟩ := d.last_C_charge path orient rank
    part ac bc cc qa qb qc ra sq free step j reg portA portB rem t cut miss keep
  have zLev := (d.opened j).complete z |>.mp zm
  by_contra narrow
  have positive_info {g : Face G} (gC : g.val ∈ C) (neg : faceHighCharge P s g.val < 0) :=
    d.cstar_negative_forces_cutoff_positive path orient rank j t portA portB rem
      part ac bc cc qa qb qc ra sq free cut zero gC neg
  have compensate {f : Face G} (fC : f.val ∈ C) (fLev : height P r (corner f) = 6*h)
      (fRank : (path.rank f).val = t) (F : CStarFrame P r f A B)
      (rise : height P r (corner F.aRise.other) = 6*h+6 ∨ b = F.bIn.other) :
      ∃ c : Face G, c.val ∈ C ∧ height P r (corner c) = 6*(h+1) ∧ faceHighCharge P s c.val < 0 := by
    have H := F.heights part ac bc cc qa qb qc ra sq free
    have input : MainLayerArc P Q r h F.bIn.other f := by
      obtain ⟨⟨eB,ef⟩,_⟩ := F.oriented_ports part fC step
      exact ⟨F.bIn.edge,main_layer_of_selected P r H.bInSelected
        (by rw [F.bIn.sidesEq]; simp) fLev,eB,ef⟩
    have bLev := H.bIn.trans fLev
    have bm := (d.opened j).complete F.bIn.other |>.mpr bLev
    have ord := (d.layer_arc_order path orient rank j reg rem input).resolve_right
      (fun e => (main_C_not_AB part fC).2 (e.2 ▸ portB))
    have bt : (path.rank F.bIn.other).val+1 = t := ord.symm.trans fRank
    have notFirst : F.bIn.other ≠ b := by
      intro eq
      rw [eq] at bt
      exact narrow bt.symm
    have up : height P r (corner f) < height P r (corner F.aRise.other) := by
      rcases rise with r|eq
      · omega
      · exact (notFirst eq.symm).elim
    obtain ⟨a,_,arcRank,arc⟩ := d.layer_before_nonhead path rank j bm notFirst
    have aA : a.val ∈ A := by
      obtain ⟨e,_,ea,eb⟩ := arc
      have col := step e
      rw [ea,eb,main_class_B part F.bInB] at col
      exact main_class_A_iff.mp ((by decide : ∀ c : ZMod 3, 1 = c+1 → c = 0) _ col)
    obtain ⟨c,cC,cLev,J,K,dropA,dropB⟩ := F.upper_compensation H orient
      part ac bc cc qa qb qc ra sq free fC step aA fLev (reg _ bm) up arc
    have aLow : s J.aDrop.other = false := by rw [dropA]; exact rank_low (by omega)
    have bLow : s J.bDrop.other = false := by rw [dropB]; exact rank_low (by omega)
    have neg := J.charge_above_cutoff_of_two_low K part s h above below cLev aLow bLow
    exact ⟨c,cC,cLev,by omega⟩
  by_cases later : t < (path.rank z).val
  · have bHigh : s F.bIn.other = true := rank_high (by omega)
    have mark : shoreMark s F.bIn.other = 1 := by simp [shoreMark,bHigh]
    have neg : faceHighCharge P s z.val < 0 := by
      change faceHighCharge P s z.val =
        shoreMark s F.aRise.other * (1-shoreMark s F.bIn.other)-1 at zQ
      norm_num [zQ,mark]
    obtain ⟨f,fC,fRank,fLev,_,K,rise⟩ := positive_info zC neg
    obtain ⟨c,cC,cLev,cNeg⟩ := compensate fC fLev fRank K rise
    have cz : z ≠ c := by intro eq; rw [eq] at zLev; omega
    exact d.no_two_negative_cstars_of_balanced path orient rank j t portA portB rem
      part ac bc cc qa qb qc ra sq free cut zero zC cC cz neg cNeg
  · have eq : (path.rank z).val = t := by omega
    have bLow : s F.bIn.other = false := rank_low (by omega)
    have zFormula : faceHighCharge P s z.val = shoreMark s F.aRise.other-1 := by
      change faceHighCharge P s z.val =
        shoreMark s F.aRise.other * (1-shoreMark s F.bIn.other)-1 at zQ
      simpa [shoreMark,bLow] using zQ
    have charge_le : faceHighCharge P s z.val ≤ 0 := by
      rw [zFormula]
      cases aS : s F.aRise.other <;> simp [shoreMark,aS]
    have charge_zero : faceHighCharge P s z.val = 0 := by
      apply le_antisymm charge_le
      apply le_of_not_gt
      intro neg
      obtain ⟨f,_,fRank,_,one,_⟩ := positive_info zC neg
      have fz := path.rank.injective (Fin.ext (fRank.trans eq.symm))
      subst f
      change faceHighCharge P s z.val = 1 at one
      omega
    have aHigh : s F.aRise.other = true := by
      cases aS : s F.aRise.other
      · have bad : faceHighCharge P s z.val = -1 := by simp [zFormula,shoreMark,aS]
        omega
      · rfl
    have H := F.heights part ac bc cc qa qb qc ra sq free
    have rise : height P r (corner F.aRise.other) = 6*h+6 ∨ b = F.bIn.other := by
      rcases H.aRise with flat|up
      · obtain ⟨arc,_⟩ := F.flat_links H part ac bc cc qa qb qc ra sq free step zLev
        have lev := flat.trans zLev
        have ord := d.layer_arc_order path orient rank j reg rem (arc lev)
        have left := (decide_eq_true_eq.mp aHigh : t ≤ (path.rank F.aRise.other).val)
        exact .inr ((ord.resolve_left (by omega)).2)
      · exact .inl (by omega)
    obtain ⟨c,cC,cLev,cNeg⟩ := compensate zC zLev eq F rise
    obtain ⟨f,_,fRank,_,one,_⟩ := positive_info cC cNeg
    have fz := path.rank.injective (Fin.ext (fRank.trans eq.symm))
    subst f
    change faceHighCharge P s z.val = 1 at one
    omega

/-- Every balanced proper layer suffix falls at one of the two single-face
truncations, retaining only the last A face or omitting only the first B face. -/
theorem LayerLinks.balanced_proper_layer_end {P Q : Bipartition G} {r p : Face G} {k : ℕ}
    (d : LayerLinks P Q r p k) (path : EndPath Q (d.faces.length-1))
    (orient : Q = P ∨ Q = reverseMainOrientation P)
    (rank : ∀ (i : ℕ) (hi : i < d.faces.length), (path.rank d.faces[i]).val = i)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (free : ∀ z : Site G, ¬Critical P r z)
    (j : Fin k) (reg : ∀ f : Face G, f ∈ (d.opened j).faces → arity P r f = 1)
    (portA : (tail Q (d.removed j)).val ∈ A) (portB : (head Q (d.removed j)).val ∈ B)
    (rem : 0 < load P (layerPotential P r (j.val+1)) (d.removed j))
    (t : ℕ) (cut : ∀ g : Face G, path.suffix t g = true ↔
      6*(j.val+1) < height P r (corner g) ∨
        (g ∈ (d.opened j).faces ∧ t ≤ (path.rank g).val))
    (miss : ∃ g ∈ (d.opened j).faces, (path.rank g).val < t)
    (keep : ∃ g ∈ (d.opened j).faces, (path.rank g).val = t)
    (zero : charge P (path.suffix t) true = 0) :
    t = (path.rank (tail Q (d.removed j))).val ∨
      t = (path.rank (head Q (d.removed j))).val+1 := by
  classical
  by_cases someC : ∃ g : Face G, g.val ∈ C ∧ g ∈ (d.opened j).faces ∧ t ≤ (path.rank g).val
  · exact .inr (d.balanced_keep_C_omits_first_B path orient rank part ac bc cc qa qb qc
      ra sq free j reg portA portB rem t cut miss someC zero)
  have ne : tail Q (d.removed j) ≠ head Q (d.removed j) :=
    fun eq => main_A_not_B part portA (eq.symm ▸ portB)
  obtain ⟨z,zm,zrank,e,_,tz,ha⟩ := d.layer_before_tail path rank j ne
  have step := main_color_step Q (classColor A B) (classColor_proper part ac bc cc) e (d.removed j)
  rw [tz,ha,main_class_A_iff.mpr portA,main_class_B part portB] at step
  have zC := (main_class_C_iff part).mp ((by decide : ∀ c : ZMod 3, 0-c = 1-0 → c = 2) _ step)
  have lt : (path.rank z).val < t := lt_of_not_ge (fun zt => someC ⟨z,zC,zm,zt⟩)
  obtain ⟨f,fm,ft⟩ := keep
  have le := d.layer_tail_rank path rank j fm
  exact .inl (by omega)

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.LayerLinks.balanced_keep_C_omits_first_B
#print axioms HeZhang.FacialMap.Sphere.Branch330.LayerLinks.balanced_proper_layer_end
