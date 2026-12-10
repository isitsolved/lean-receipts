import HeZhangSphere.Branch330IntegerAugment
import HeZhangSphere.ParallelLevelCountsSlope

namespace HeZhang.FacialMap.Sphere.Branch330

open Site Fold Branch600
open private at_most_one_opposite_white from HeZhangSphere.WedgeProfile
open private first_low_black_le_one from HeZhangSphere.ParallelLevelCountsFirst
open private high_low from HeZhangSphere.Branch600Ascent
open private first_black from HeZhangSphere.RootAnchor
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)
variable {A B C : List (List (Fin n))}

/-- At a unit corner, a narrow high wedge excludes all high whites.
A high white would require two further high blacks, forcing two
opposite white vertices on a face of length at most six. -/
theorem regular_high_wedge_no_high_white {q : Face G} {b : Fin n}
    (reg : arity P r q = 1) (wedge : HighWedge P r q b) :
    highs P r q true = [] := by
  have empty (w : Fin n) (wm : w ∈ highs P r q true) : False := by
    obtain ⟨wq,white,hi⟩ := (high_mem P r).mp wm
    have away {x : Fin n} (xm : x ∈ highs P r q true) : ¬Touch q.val b x := by
      intro touch
      exact Nat.lt_asymm ((high_mem P r |>.mp xm).2.2) (wedge.low x touch)
    obtain ⟨x,y,xy,tx,ty⟩ := two_neighbors (List.mem_toFinset.mp q.property) wq
    have high {v : Fin n} (touch : Touch q.val w v) : v ∈ highs P r q false := by
      have vq := (touch_ends touch).2
      have adj := touch_adj (List.mem_toFinset.mp q.property) touch
      have black : P.part v = false := by simp [P.cross _ _ adj,white]
      exact (high_mem P r).mpr ⟨vq,black,white_high_black_high P r (G.symmetric _ _ adj) black hi vq wq⟩
    have other {v : Fin n} (touch : Touch q.val w v) : v ≠ b :=
      fun eq => away wm (eq ▸ touch.symm)
    have bm := (high_mem P r).mpr ⟨wedge.onFace,wedge.black,wedge.high⟩
    have many := packing_length [x,y,b] (highs P r q false)
      (by simp [xy,other tx,other ty]) (by simp [high tx,high ty,bm])
    have cap := (caps P r q).1
    unfold arity at reg
    have two : 1 < (highs P r q true).toFinset.card := by
      have noDup : (highs P r q true).Nodup := (G.facial _ (List.mem_toFinset.mp q.property)).1.filter _
      rw [List.toFinset_card_of_nodup noDup]
      simp only [List.length_cons,List.length_nil] at many
      omega
    obtain ⟨u,um,v,vm,uv⟩ := Finset.one_lt_card.mp two
    have ul := List.mem_toFinset.mp um
    have vl := List.mem_toFinset.mp vm
    obtain ⟨uq,uw,_⟩ := (high_mem P r).mp ul
    obtain ⟨vq,vw,_⟩ := (high_mem P r).mp vl
    exact uv (at_most_one_opposite_white P wedge.black wedge.onFace uq vq uw vw (away ul) (away vl))
  exact List.eq_nil_iff_forall_not_mem.mpr empty

theorem regular_first_high_wedge_adjacent {q : Face G} {b : Fin n}
    (first : height P r (corner q) = 6) (reg : arity P r q = 1)
    (wedge : HighWedge P r q b) (sq : r.val.length = 4) : Disk.AdjacentSquares G := by
  have cap := (caps P r q).1
  have lowCount := first_low_black_le_one P r first
  have noWhite := regular_high_wedge_no_high_white P r reg wedge
  have allWhite : (q.val.filter P.part).length = (lows P r q true).length := by
    have tally := (show (highs P r q true).length + (lows P r q true).length =
      (q.val.filter (fun x => P.part x == true)).length from high_low P r q true)
    simpa [noWhite] using tally.symm
  have qr : q ≠ r := by intro eq; rw [eq,root_height] at first; omega
  have whiteCount := face_whites P q
  have len := (G.facial _ (List.mem_toFinset.mp q.property)).2
  have atLeast : 0 < (lows P r q false).length := by
    unfold arity at reg
    omega
  obtain ⟨x,xm⟩ := List.exists_mem_of_length_pos atLeast
  have xData : x ∈ q.val ∧ P.part x = false ∧ height P r (center x) < height P r (corner q) := by
    simpa [lows,below,and_assoc] using xm
  have mod := height_mod P r (center x)
  simp [phase,xData.2.1] at mod
  have xr := first_black (P := P) (r := r) xData.2.1 (by have := xData.2.2; omega)
  unfold arity at reg
  exact ⟨r,q,x,qr.symm,sq,by omega,xr,xData.1⟩

/-- Every black flat centroid below the saddle has a narrow high wedge
at one of its actual incident corners. -/
theorem high_wedge_of_flat_black
    (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4)
    (none : ∀ x : Fin n, ¬Critical P r (center x))
    {x : Fin n} (black : P.part x = false) {h : ℕ}
    (flat : ∀ q : Face G, x ∈ q.val → height P r (corner q) = 6*h) :
    ∃ q : Face G, height P r (corner q) = 6*h ∧ HighWedge P r q x := by
  classical
  obtain ⟨L⟩ := link_exists (G := G) x
  have xu : height P r (center x) = 6*h+2 := by
    obtain ⟨q,qx,qLo⟩ := black_has_low_corner P r black
    have rad := height_of_radius P r qx
    simp [phase,black,flat q qx] at rad
    rw [flat q qx] at qLo
    omega
  have nearC {w : Fin n} (adj : w ∈ G.neighbors x) (wu : 6*h < height P r (center w)) :
      ∃ g : Face G, g.val ∈ C ∧ x ∈ g.val ∧ w ∈ g.val := by
    obtain ⟨a,b,ab,xa,wa,xb,wb⟩ := edge_faces adj
    have white : P.part w = true := by simp [P.cross _ _ adj,black]
    have cl (g : Face G) : g.val ∈ A ∨ g.val ∈ B ∨ g.val ∈ C := by
      simpa [or_assoc] using part.mem_iff.mpr (List.mem_toFinset.mp g.property)
    have conflict {k l : Face G} (kA : k.val ∈ A) (lB : l.val ∈ B)
        (xk : x ∈ k.val) (xl : x ∈ l.val) (wk : w ∈ k.val) (wl : w ∈ l.val) : False := by
      have neq := AB_no_equal_high_of_no_fractional P r part ac bc cc qa qb qc ra sq none
        kA lB wk wl white (by simpa [flat k xk] using wu)
      exact neq ((flat k xk).trans (flat l xl).symm)
    rcases cl a with aA|aB|aC <;> rcases cl b with bA|bB|bC
    · exact (ab (Subtype.ext (common_vertex_unique (cover_separates ac) aA bA xa xb))).elim
    · exact (conflict aA bB xa xb wa wb).elim
    · exact ⟨b,bC,xb,wb⟩
    · exact (conflict bA aB xb xa wb wa).elim
    · exact (ab (Subtype.ext (common_vertex_unique (cover_separates bc) aB bB xa xb))).elim
    · exact ⟨b,bC,xb,wb⟩
    · exact ⟨a,aC,xa,wa⟩
    · exact ⟨a,aC,xa,wa⟩
    · exact ⟨a,aC,xa,wa⟩
  have unique {w v : Fin n} (wa : w ∈ G.neighbors x) (va : v ∈ G.neighbors x)
      (wh : 6*h < height P r (center w)) (vh : 6*h < height P r (center v)) : w = v := by
    by_contra ne
    obtain ⟨g,gC,xg,wg⟩ := nearC wa wh
    obtain ⟨q,qC,xq,vq⟩ := nearC va vh
    have same : q = g := Subtype.ext (common_vertex_unique (cover_separates cc) qC gC xq xg)
    have white (u) (adj : u ∈ G.neighbors x) : P.part u = true := by simp [P.cross _ _ adj,black]
    have rootColor := two_high_color P r (classColor A B) (classColor_proper part ac bc cc)
      wg (same ▸ vq) ne (white w wa) (white v va)
      (by simpa [flat g xg] using wh) (by simpa [flat g xg] using vh)
    rw [(main_class_C_iff part).mpr gC,main_class_A_iff.mpr ra] at rootColor
    exact (by decide : (2 : ZMod 3) ≠ 0) rootColor
  have pick : ∃ i : Fin 3, ∀ j : Fin 3, 6*h < height P r (center (L.nbr j)) → j = i := by
    by_cases pos : ∃ i : Fin 3, 6*h < height P r (center (L.nbr i))
    · obtain ⟨i,hi⟩ := pos
      exact ⟨i,fun j hj => L.nbrs (unique (L.adjacent j) (L.adjacent i) hj hi)⟩
    · exact ⟨0,fun j hj => (pos ⟨j,hj⟩).elim⟩
  obtain ⟨i,hi⟩ := pick
  let q := L.face i
  have qh := flat q (L.incident i)
  refine ⟨q,qh,black,L.incident i,by omega,?_⟩
  intro w tw
  obtain ⟨j,rfl⟩ := L.neighbors _ (touch_adj (List.mem_toFinset.mp q.property) tw)
  have apart := (L.touches i j).mp tw
  exact lt_of_le_of_ne (le_of_not_gt (fun up => apart (hi j (by simpa [qh] using up)).symm))
    (radial_ne P r (touch_ends tw).2)

theorem pure_integer_no_flat_black_first
    (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (sep : ¬Disk.AdjacentSquares G)
    {t : Face G} (integer : 2 ≤ arity P r t) (none : ∀ x : Fin n, ¬Critical P r (center x)) :
    flatBlackTriangles P r 1 = ∅ := by
  classical
  obtain ⟨peaks⟩ := pure_integer_peak_components P r part ac bc cc qa qb qc ra sq integer none
  obtain ⟨_,_,_,_,_,own⟩ := no_fractional_integer_kind P r part ac bc cc qa qb qc ra sq none integer
  have after := pure_integer_saddle_after_first P r part ac bc cc qa qb qc ra sq sep none integer
  apply Finset.eq_empty_of_forall_not_mem
  intro b bm
  obtain ⟨black,flat⟩ := (mem_flatBlackTriangles P r).mp bm
  obtain ⟨q,qH,high⟩ := high_wedge_of_flat_black P r part ac bc cc qa qb qc ra sq none black flat
  have unit : arity P r q = 1 := by
    have pos : arity P r q ≠ 0 := by
      intro small
      have ha := peaks.aAbove
      have hb := peaks.bAbove
      rcases (peaks.vacancies q).mp small with eq|eq|eq
      · rw [eq,root_height] at qH; omega
      · rw [eq] at qH; omega
      · rw [eq] at qH; omega
    have lt : arity P r q < 2 := by
      apply Nat.lt_of_not_ge
      intro large
      rw [own q large] at qH
      omega
    omega
  exact sep (regular_first_high_wedge_adjacent P r (by simpa using qH) unit high sq)

theorem pure_integer_first_difference_two
    (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (sep : ¬Disk.AdjacentSquares G)
    {t : Face G} (integer : 2 ≤ arity P r t) (none : ∀ x : Fin n, ¬Critical P r (center x)) :
    originalLevelDifference P r 2 = 2 := by
  have zero := pure_integer_no_flat_black_first P r part ac bc cc qa qb qc ra sq sep integer none
  have step := full_level_mass_step P r 1 (no_fractional_center_peak P r part ac bc cc qa qb qc ra sq none)
  rw [zero,Finset.card_empty] at step
  change originalLevelDifference P r 2 - originalLevelDifference P r 1 = _ at step
  have first : originalLevelDifference P r 1 = 0 := neg_eq_zero.mpr (full_level_first_charge_zero P r)
  have ears := ParallelLevelCounts.fullEars_card_one P r sq
  omega

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.regular_high_wedge_no_high_white
#print axioms HeZhang.FacialMap.Sphere.Branch330.high_wedge_of_flat_black
#print axioms HeZhang.FacialMap.Sphere.Branch330.pure_integer_first_difference_two
