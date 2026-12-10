import HeZhangSphere.Branch330IntegerKind
import HeZhangSphere.Branch330IntegerABRise
import HeZhangSphere.Branch330MixedInitial

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)
variable {A B C : List (List (Fin n))}
variable (part : (A ++ B ++ C).Perm G.faces)
  (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
  (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
  (ra : r.val ∈ A) (sq : r.val.length = 4)
include part ac bc cc qa qb qc ra sq

/-- The unique double saddle has a higher white centroid. Two distinct
narrow rising wedges would instead require two nonroot A vacancies. -/
theorem pure_integer_saddle_high_white {t : Face G} (integer : 2 ≤ arity P r t)
    (none : ∀ x : Fin n, ¬Critical P r (center x)) :
    ∃ w ∈ t.val, P.part w = true ∧ height P r (corner t) < height P r (center w) := by
  classical
  obtain ⟨_,_,_,_,_,unique⟩ := no_fractional_integer_kind P r part ac bc cc
    qa qb qc ra sq none integer
  obtain ⟨p,a,pB,pr,p0,tA,aA,strand,slots⟩ :=
    initial_profile_of_unique_integer_saddle P r part ac bc cc qa qb qc ra sq integer unique
  have tr : t ≠ r := by rintro rfl; simp [arity,lows,below,root_height] at integer
  have proper := classColor_proper part ac bc cc
  have to_sole_A {b : Fin n} (wedge : HighWedge P r t b) :
      ∃ w, Lands P r t b (.integer a w) := by
    obtain ⟨dest,path⟩ := Track.lands P r (Track.start integer wedge)
    cases dest with
    | fractional v =>
      exact (no_fractional_center_peak P r part ac bc cc qa qb qc ra sq none v (path.peak P r)).elim
    | integer g w =>
      obtain ⟨gr,g0,gCol⟩ := path.integer_data P r (classColor A B) proper
      have gA : g.val ∈ A := main_class_A_iff.mp (gCol.trans ((main_class_A_iff (B := B)).mpr ra))
      have gp : g ≠ p := fun eq => main_A_not_B part gA (eq.symm ▸ pB)
      have gt : g ≠ t := by intro eq; rw [eq] at g0; omega
      have ga : g = a := by
        apply Classical.byContradiction
        intro gd
        have eq := slots g
        change occupancyQ P (Branch600.initial P r) g = _ at eq
        rw [initial_occ P r g,g0] at eq
        norm_num [gr,gp,gt,gd] at eq
      exact ⟨w,ga ▸ path⟩
  apply Classical.byContradiction
  intro noneWhite
  have whiteNil : (highs P r t true).length = 0 := by
    apply List.length_eq_zero_iff.mpr
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro w wm
    obtain ⟨wt,white,h⟩ := (high_mem P r).mp wm
    exact noneWhite ⟨w,wt,white,h⟩
  have counts := (caps P r t).1
  have many : 2 ≤ (highs P r t false).length := by
    unfold arity at integer
    omega
  obtain ⟨b,bm⟩ := List.exists_mem_of_length_pos (show 0 < (highs P r t false).length by omega)
  obtain ⟨d,dm,db⟩ : ∃ d ∈ highs P r t false, d ≠ b := by
    apply Classical.byContradiction
    intro no
    have sub : ∀ d ∈ highs P r t false, d ∈ [b] := by
      intro d dm
      have eq : d = b := Classical.byContradiction (fun eq => no ⟨d,dm,eq⟩)
      simp [eq]
    have nd : (highs P r t false).Nodup :=
      (G.facial _ (List.mem_toFinset.mp t.property)).1.filter _
    have bound := packing_length _ [b] nd sub
    simp at bound
    omega
  have wedge {b : Fin n} (mem : b ∈ highs P r t false) : HighWedge P r t b := by
    obtain ⟨bt,black,above⟩ := (high_mem P r).mp mem
    refine ⟨black,bt,above,fun w tw => ?_⟩
    have white : P.part w = true := by
      simp [P.cross _ _ (touch_adj (List.mem_toFinset.mp t.property) tw),black]
    have wt := (touch_ends tw).2
    have rad := radial_ne P r wt
    exact lt_of_le_of_ne (le_of_not_gt (fun gt => noneWhite ⟨w,wt,white,gt⟩)) rad
  obtain ⟨x,bLand⟩ := to_sole_A (wedge bm)
  obtain ⟨y,dLand⟩ := to_sole_A (wedge dm)
  exact Branch222.distinct_landings P r (wedge bm) (wedge dm) db.symm bLand dLand rfl

/-- The actual double saddle itself has a rising AB edge to a face one
level higher. The edge passes through a white centroid above the saddle. -/
theorem pure_integer_saddle_rising_AB {t : Face G} (integer : 2 ≤ arity P r t)
    (none : ∀ x : Fin n, ¬Critical P r (center x)) :
    ∃ (w : Fin n) (b : Face G) (e : Edge G), w ∈ t.val ∧ P.part w = true ∧
      height P r (corner t) < height P r (center w) ∧ b.val ∈ B ∧ w ∈ b.val ∧
      atVertex w e ∧ sides e = {t,b} ∧ height P r (corner b) = height P r (corner t)+6 := by
  have tA := main_class_A_iff.mp ((saddle_root_color P r (classColor A B)
    (classColor_proper part ac bc cc) integer).trans (main_class_A_iff.mpr ra))
  obtain ⟨w,wt,white,high⟩ := pure_integer_saddle_high_white P r part ac bc cc qa qb qc ra sq integer none
  obtain ⟨b,e,bB,wb,we,sides,lev⟩ := AB_rise_at_white_of_no_fractional P r part ac bc cc
    qa qb qc ra sq none tA wt white high
  exact ⟨w,b,e,wt,white,high,bB,wb,we,sides,lev⟩

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.pure_integer_saddle_high_white
#print axioms HeZhang.FacialMap.Sphere.Branch330.pure_integer_saddle_rising_AB
