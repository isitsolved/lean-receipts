import HeZhangSphere.Branch330MainPathSingleton
import HeZhangSphere.Branch330MainPathLayerOrder

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600

variable {n : ℕ} {G : Map n}
variable {P Q : Bipartition G} {r : Face G}
variable {A B C : List (List (Fin n))}

/-- A nonempty suffix of an opened AB layer that keeps no C face
keeps exactly the last A face of that layer. -/
theorem LayerLinks.singleton_cut_of_no_kept_C {p : Face G} {k : ℕ}
    (d : LayerLinks P Q r p k) (path : EndPath Q (d.faces.length-1))
    (rank : ∀ (i : ℕ) (hi : i < d.faces.length), (path.rank d.faces[i]).val = i)
    (j : Fin k) (t : ℕ)
    (tailA : (tail Q (d.removed j)).val ∈ A)
    (headB : (head Q (d.removed j)).val ∈ B)
    (rem : 0 < load P (layerPotential P r (j.val+1)) (d.removed j))
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B)
    (cc : CoversOnce C)
    (cut : ∀ f, path.suffix t f = true ↔
      6*(j.val+1) < height P r (corner f) ∨
        (f ∈ (d.opened j).faces ∧ t ≤ (path.rank f).val))
    (tip : ∃ f ∈ (d.opened j).faces, (path.rank f).val = t)
    (none : ¬∃ f : Face G, f.val ∈ C ∧ f ∈ (d.opened j).faces ∧
      t ≤ (path.rank f).val) :
    ∀ f, path.suffix t f = true ↔
      6*(j.val+1) < height P r (corner f) ∨ f = tail Q (d.removed j) := by
  let a := tail Q (d.removed j)
  have ab : tail Q (d.removed j) ≠ head Q (d.removed j) := fun e =>
    main_A_not_B part tailA (e.symm ▸ headB)
  obtain ⟨z,zm,zr,⟨e,_,ze,ae⟩⟩ := d.layer_before_tail path rank j ab
  have zC : z.val ∈ C := by
    have eq := main_color_step Q (classColor A B) (classColor_proper part ac bc cc) e (d.removed j)
    rw [ze,ae,main_class_B part headB,(main_class_A_iff (B := B)).mpr tailA] at eq
    change 0 - classColor A B z = 1 - 0 at eq
    exact (main_class_C_iff part).mp ((by decide : ∀ c : ZMod 3, 0-c = 1-0 → c = 2) _ eq)
  have zLow : (path.rank z).val < t :=
    lt_of_not_ge (fun ge => none ⟨z,zC,zm,ge⟩)
  obtain ⟨f,fm,fr⟩ := tip
  have aHigh : t ≤ (path.rank a).val := fr ▸ d.layer_tail_rank path rank j fm
  change (path.rank a).val = (path.rank z).val+1 at zr
  have atTail : t = (path.rank a).val := by omega
  have aSide : a ∈ sides (d.removed j) := by simp [a,main_sides Q (d.removed j)]
  have am := (d.opened j).complete a |>.mpr (positive_arc_layer P r _ rem a aSide)
  have atLayer (g : Face G) (gm : g ∈ (d.opened j).faces) (hi : t ≤ (path.rank g).val) : g = a := by
    have last := d.layer_tail_rank path rank j gm
    exact path.rank.injective (Fin.ext (le_antisymm last (atTail.symm ▸ hi)))
  intro g
  rw [cut]
  exact or_congr_right ⟨fun h => atLayer g h.1 h.2,fun e => by
    subst g
    exact ⟨am,aHigh⟩⟩

/-- The proper suffix consisting of one A face on the cutoff layer
cannot be balanced. At the terminal layer it splits the final cap;
elsewhere the next full level stays strictly negative, with the high
B wedge required only when its difference is one. -/
theorem LayerLinks.singleton_cut_unbalanced {p : Face G} {k : ℕ}
    (d : LayerLinks P Q r p k) (path : EndPath Q (d.faces.length-1))
    (orient : Q = P ∨ Q = reverseMainOrientation P) (j : Fin k) (t : ℕ)
    (tailA : (tail Q (d.removed j)).val ∈ A)
    (headB : (head Q (d.removed j)).val ∈ B)
    (rem : 0 < load P (layerPotential P r (j.val+1)) (d.removed j))
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B)
    (cc : CoversOnce C) (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (free : ∀ z : Site G, ¬Critical P r z)
    (sep : ¬Disk.AdjacentSquares G)
    (protect : originalLevelDifference P r (j.val+1+1) = 1 →
      ∃ x, HighWedge P r (head Q (d.removed j)) x)
    (endBound : t+3 ≤ d.faces.length-1)
    (cut : ∀ f, path.suffix t f = true ↔
      6*(j.val+1) < height P r (corner f) ∨ f = tail Q (d.removed j)) :
    charge P (path.suffix t) true ≠ 0 := by
  classical
  let h := j.val+1
  let a := tail Q (d.removed j)
  let b := head Q (d.removed j)
  have topOnly (g : Face G) (gg : 6*(k+1) ≤ height P r (corner g)) : g = p :=
    d.topOnly g (le_antisymm (d.belowPeak g) gg)
  have below : h+1 < k+1 := by
    by_contra! equal
    have js := j.isLt
    have hk : h = k := by dsimp only [h] at *; omega
    have inside (f : Face G) (fh : path.suffix t f = true) : f ∈ ({p,a} : Finset (Face G)) := by
      rcases (cut f).mp fh with hi|isA
      · change 6*h < height P r (corner f) at hi
        rw [hk] at hi
        have hm := height_mod P r (corner f)
        simp only [phase] at hm
        have fp := topOnly f (by omega)
        simp [fp]
      · change f = a at isA
        simp [isA]
    let pick (i : Fin 3) : Fin (d.faces.length-1+1) :=
      ⟨t+i.val,by have := i.isLt; omega⟩
    let q (i : Fin 3) : ↥({p,a} : Finset (Face G)) :=
      ⟨path.rank.symm (pick i), inside _ (by simp [EndPath.suffix,pick])⟩
    have inj : Function.Injective q := by
      intro i j eq
      have data := congrArg (fun f : ↥({p,a} : Finset (Face G)) =>
        (path.rank f.val).val) eq
      simp only [q,Equiv.apply_symm_apply,pick] at data
      exact Fin.ext (by omega)
    have num := Fintype.card_le_of_injective q inj
    rw [Fintype.card_fin,Fintype.card_coe] at num
    have cap : ({p,a} : Finset (Face G)).card ≤ 2 :=
      (Finset.card_insert_le _ _).trans (by simp)
    omega
  obtain ⟨p',_,_,_,_,_,highest,slots⟩ :=
    saddle_free_top_level P r part ac bc cc qa qb qc ra sq free
  have peak : p = p' := by
    by_contra ne
    have higher := highest p ne
    rw [d.peakLevel] at higher
    exact (not_lt_of_ge (d.belowPeak p')) higher
  subst p'
  have hole : arity P r p = 0 := by simp [slots]
  have chargePos : 0 < originalLevelDifference P r (h+1) :=
    saddle_free_original_difference_pos P r part ac bc cc qa qb qc ra sq free
      d.peakNe hole d.peakLevel topOnly sep (by dsimp only [h]; omega) below
  have regular (g : Face G) (hg : height P r (corner g) = 6*h) : arity P r g = 1 := by
    have gr : g ≠ r := by intro eq; rw [eq,d.rootLevel] at hg; dsimp only [h] at hg; omega
    have gp : g ≠ p := by intro eq; rw [eq,d.peakLevel] at hg; omega
    simp [slots,gr,gp]
  have aSide : a ∈ sides (d.removed j) := by simp [a,main_sides Q (d.removed j)]
  have bSide : b ∈ sides (d.removed j) := by simp [b,main_sides Q (d.removed j)]
  have aReg := regular a (positive_arc_layer P r _ rem a aSide)
  have bReg := regular b (positive_arc_layer P r _ rem b bSide)
  obtain ⟨bd,exactWithWedge⟩ := singleton_cut_charge_bounds part ac bc cc qa qb qc ra sq free orient
    (show 0 < h by dsimp only [h]; omega) tailA headB aReg bReg rem cut
  by_cases narrow : originalLevelDifference P r (h+1) = 1
  · have q := exactWithWedge (protect narrow)
    omega
  · omega

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.LayerLinks.singleton_cut_unbalanced
#print axioms HeZhang.FacialMap.Sphere.Branch330.LayerLinks.singleton_cut_of_no_kept_C
