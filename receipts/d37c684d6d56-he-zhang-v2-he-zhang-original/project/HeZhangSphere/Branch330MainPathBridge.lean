import HeZhangSphere.Branch330MainPathLayer

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- In a regular face, two lower black centroids force a high wedge.
Any high white centroid would require two additional black centroids,
although a face has at most three black centroids. -/
private theorem wedge_of_two_low_black {q : Face G} {x y : Fin n}
    (reg : arity P r q = 1) (xy : x ≠ y)
    (xq : x ∈ q.val) (yq : y ∈ q.val)
    (xb : P.part x = false) (yb : P.part y = false)
    (xl : height P r (center x) < height P r (corner q))
    (yl : height P r (center y) < height P r (corner q)) :
    ∃ v, HighWedge P r q v := by
  classical
  have cap := caps P r q
  have lows : 2 ≤ (Fold.lows P r q false).length := by
    have xm : x ∈ Fold.lows P r q false := by simp [Fold.lows,below,xq,xb,xl]
    have ym : y ∈ Fold.lows P r q false := by simp [Fold.lows,below,yq,yb,yl]
    simpa using packing_length [x,y] (Fold.lows P r q false) (by simp [xy])
      (by simp [xm,ym])
  have noWhite {w : Fin n} (wq : w ∈ q.val) (ww : P.part w = true) :
      ¬ height P r (corner q) < height P r (center w) := by
    intro wHi
    obtain ⟨i,j,ij,wi,wj⟩ := two_neighbors (List.mem_toFinset.mp q.property) wq
    have black {b} (t : Touch q.val w b) : P.part b = false :=
      by simp [P.cross _ _ (touch_adj (List.mem_toFinset.mp q.property) t),ww]
    have mem {b} (t : Touch q.val w b) : b ∈ highs P r q false := by
      have bq := (touch_ends t).2
      exact (high_mem P r).mpr ⟨bq,black t,white_high_black_high P r
        (G.symmetric _ _ (touch_adj (List.mem_toFinset.mp q.property) t)) (black t) wHi bq wq⟩
    have bad : 2 ≤ (highs P r q false).length := by
      simpa using packing_length [i,j] (highs P r q false) (by simp [ij])
        (by simp [mem wi,mem wj])
    omega
  have existsHigh : 0 < (highs P r q false).length := by unfold arity at reg; omega
  obtain ⟨v,hv⟩ := List.exists_mem_of_length_pos existsHigh
  obtain ⟨vq,vb,vh⟩ := (high_mem P r).mp hv
  refine ⟨v,vb,vq,vh,?_⟩
  intro w touch
  have wq := (touch_ends touch).2
  have wh : P.part w = true := by
    simp [P.cross _ _ (touch_adj (List.mem_toFinset.mp q.property) touch),vb]
  have ne := radial_ne P r wq
  exact lt_of_le_of_ne (le_of_not_gt (noWhite wq wh)) ne

private theorem missing_corner_wedge {a b : Face G} {w : Fin n}
    (aw : w ∈ a.val) (bw : w ∈ b.val) (ab : a ≠ b)
    (white : P.part w = true) (flat : height P r (corner a) = height P r (corner b))
    (up : height P r (corner a) < height P r (center w))
    (noPeak : ¬CenterPeak P r w)
    (ordinary : ∀ q : Face G, w ∈ q.val → q ≠ a → q ≠ b →
      height P r (corner q) = height P r (corner a)+6 → arity P r q = 1) :
    ∃ q v, w ∈ q.val ∧ q ≠ a ∧ q ≠ b ∧
      height P r (corner q) = height P r (corner a)+6 ∧ HighWedge P r q v := by
  classical
  obtain ⟨L⟩ := link_exists (G := G) w
  obtain ⟨i,eqi⟩ := L.corners _ aw
  obtain ⟨j,eqj⟩ := L.corners _ bw
  have ij : i ≠ j := fun ij => ab (eqi.symm.trans (ij ▸ eqj))
  obtain ⟨k,ki,kj,all⟩ := (by decide : ∀ i j : Fin 3, i ≠ j →
    ∃ k, k ≠ i ∧ k ≠ j ∧ ∀ u : Fin 3, u = i ∨ u = j ∨ u = k) i j ij
  let q := L.face k
  have qa : q ≠ a := fun eq => ki (L.faces (eq.trans eqi.symm))
  have qb : q ≠ b := fun eq => kj (L.faces (eq.trans eqj.symm))
  let H := height P r (corner a)
  have wh : height P r (center w) = H+4 := by
    have h := height_of_radius P r aw
    simp [phase,white] at h
    change height P r (center w) = height P r (corner a)+4
    omega
  have shape : height P r (corner q) = H ∨ height P r (corner q) = H+6 := by
    have h := height_of_radius P r (L.incident k)
    simp [phase,white] at h
    change height P r (corner q) = height P r (corner a) ∨
      height P r (corner q) = height P r (corner a)+6
    change height P r (center w) = height P r (corner q) + 4 ∨
      height P r (center w) + 2 = height P r (corner q) at h
    unfold H at wh
    omega
  have lowNbr (v : Fin n) (adj : v ∈ G.neighbors w) :
      P.part v = false ∧ height P r (center v) ≤ H+2 := by
    have bl : P.part v = false := by simp [P.cross _ _ adj,white]
    obtain ⟨l,rfl⟩ := L.neighbors _ adj
    have one : L.nbr l ∈ a.val ∨ L.nbr l ∈ b.val := by
      by_cases li : l = i
      · exact Or.inr (eqj ▸ (touch_ends ((L.touches j l).mpr (by omega))).2)
      · exact Or.inl (eqi ▸ (touch_ends ((L.touches i l).mpr (Ne.symm li))).2)
    refine ⟨bl,?_⟩
    rcases one with av|bv
    · have h := height_of_radius P r av
      simp [phase,bl] at h
      unfold H
      omega
    · have h := height_of_radius P r bv
      simp [phase,bl] at h
      unfold H
      omega
  have heightQ : height P r (corner q) = H+6 := by
    rcases shape with low|high
    · exfalso
      apply noPeak
      constructor
      · intro g wg
        obtain ⟨l,e⟩ := L.corners g wg
        rcases all l with rfl|rfl|rfl
        · have eq : g = a := e.symm.trans eqi
          exact eq.symm ▸ up
        · have eq : g = b := e.symm.trans eqj
          rw [eq,←flat]
          exact up
        · have eq : g = q := e.symm
          rw [eq,low,wh]
          omega
      · intro v adj
        have val := (lowNbr v adj).2
        omega
    · exact high
  have atQ {l : Fin 3} (lk : l ≠ k) : L.nbr l ∈ q.val :=
    (touch_ends ((L.touches k l).mpr (Ne.symm lk))).2
  obtain ⟨v,hv⟩ := wedge_of_two_low_black P r (ordinary q (L.incident k) qa qb heightQ)
    (fun e => ij (L.nbrs e)) (atQ (Ne.symm ki)) (atQ (Ne.symm kj))
    (lowNbr _ (L.adjacent i)).1 (lowNbr _ (L.adjacent j)).1
    (by have := (lowNbr _ (L.adjacent i)).2; omega)
    (by have := (lowNbr _ (L.adjacent j)).2; omega)
  exact ⟨q,v,L.incident k,qa,qb,heightQ,hv⟩

variable {A B C : List (List (Fin n))}

theorem saddle_free_no_centroid_peak
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (free : ∀ z : Site G, ¬Critical P r z) (v : Fin n) :
    ¬CenterPeak P r v := by
  classical
  have ub := fractional_peaks_le P r part ac bc cc qa qb qc ra sq
  have noStop (v) : ¬Critical P r (center v) := free (center v)
  simp [noStop] at ub
  intro peak
  have m : v ∈ Finset.univ.filter (fun v => decide (CenterPeak P r v)) := by simp [peak]
  simp_all

/-- A B corner cannot share a white centroid higher than two equal-height
distinct corners. The third corner would have to be a non-B high wedge. -/
theorem saddle_free_B_no_equal_high
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (free : ∀ z : Site G, ¬Critical P r z)
    {a b : Face G} (aNe : a ≠ b) (bB : b.val ∈ B) {w : Fin n}
    (wa : w ∈ a.val) (wb : w ∈ b.val) (white : P.part w = true)
    (h : height P r (corner a) < height P r (center w)) :
    height P r (corner a) ≠ height P r (corner b) := by
  intro equal
  have nd := part.nodup_iff.mpr (faces_nodup G)
  obtain ⟨p,pB,_,slots⟩ := two_holes_of_no_integer P r part ac bc cc qa qb qc ra sq
    (fun g => Nat.lt_of_not_ge (free (corner g)))
  have separate {g : Face G} (wg : w ∈ g.val) (gb : g ≠ b) : g.val ∉ B :=
    fun gB => gb (Subtype.ext (common_vertex_unique (cover_separates bc) gB bB wg wb))
  have regular (g : Face G) (wg : w ∈ g.val) (_ga : g ≠ a) (gb : g ≠ b)
      (gh : height P r (corner g) = height P r (corner a)+6) : arity P r g = 1 := by
    have gr : g ≠ r := by intro eq; rw [eq,root_height] at gh; omega
    have gp : g ≠ p := fun e => separate wg gb (e.symm ▸ pB)
    simp [slots,gr,gp]
  obtain ⟨q,v,wq,qa',qb',heightQ,hv⟩ := missing_corner_wedge P r wa wb aNe white equal h
    (saddle_free_no_centroid_peak P r part ac bc cc qa qb qc ra sq free w) regular
  have qr : q ≠ r := by intro eq; rw [eq,root_height] at heightQ; omega
  obtain ⟨p',pB',_,route⟩ := saddle_free_destination P r part ac bc cc qa qb qc ra sq free
  let c := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  have atB : c p' = 1 := by
    have noA : p'.val ∉ A := fun h => (List.pairwise_append.mp (List.pairwise_append.mp nd).1).2.2
      p'.val h p'.val pB' rfl
    simp [c,classColor,noA,pB']
  have same := ((route q v qr hv).endpoint P r c proper).1
  have nq := separate wq qb'
  rw [atB] at same
  unfold c classColor at same
  by_cases qA : q.val ∈ A
  · simp [qA] at same
  · simp [qA,nq] at same
    exact (by decide : (1 : ZMod 3) ≠ 2) same

/-- In a saddle-free square distance, an A corner and B corner of
equal height cannot share a higher white centroid. The actual third
corner at that centroid is C and would have a high wedge. -/
theorem saddle_free_AB_no_equal_high
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (free : ∀ z : Site G, ¬Critical P r z)
    {a b : Face G} (aA : a.val ∈ A) (bB : b.val ∈ B) {w : Fin n}
    (wa : w ∈ a.val) (wb : w ∈ b.val) (white : P.part w = true)
    (h : height P r (corner a) < height P r (center w)) :
    height P r (corner a) ≠ height P r (corner b) := by
  have dis := (List.pairwise_append.mp
    (List.pairwise_append.mp (part.nodup_iff.mpr (faces_nodup G))).1).2.2
  exact saddle_free_B_no_equal_high P r part ac bc cc qa qb qc ra sq free
    (fun e => dis _ aA _ bB (congrArg Subtype.val e)) bB wa wb white h

/-- Every A face in the saddle-free point-source model has an actual B
neighbor exactly one level higher. This includes the square root. The
neighbor is across an edge incident at a higher white centroid. -/
theorem saddle_free_AB_rise
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (free : ∀ z : Site G, ¬Critical P r z)
    {a : Face G} (aA : a.val ∈ A) :
    ∃ (b : Face G) (e : Edge G), b.val ∈ B ∧ sides e = {a,b} ∧
      height P r (corner b) = height P r (corner a)+6 := by
  classical
  obtain ⟨p,pB,pr,slots⟩ := two_holes_of_no_integer P r part ac bc cc qa qb qc ra sq
    (fun g => Nat.lt_of_not_ge (free (corner g)))
  have dis (v : List (Fin n)) (vA : v ∈ A) (vB : v ∈ B) : False :=
    (List.pairwise_append.mp (List.pairwise_append.mp
      (part.nodup_iff.mpr (faces_nodup G))).1).2.2 _ vA _ vB rfl
  have whiteHigh : ∃ w ∈ a.val, P.part w = true ∧ height P r (corner a) < height P r (center w) := by
    by_cases ar : a = r
    · subst a
      have len := face_whites P r
      have enough : 0 < (r.val.filter P.part).length := by omega
      obtain ⟨w,hw⟩ := List.exists_mem_of_length_pos enough
      have both : w ∈ r.val ∧ P.part w = true := by simpa using hw
      have residue := height_mod P r (center w)
      simp [phase,both.2] at residue
      exact ⟨w,both.1,both.2,by rw [root_height]; omega⟩
    · have ap : a ≠ p := fun e => dis p.val (e ▸ aA) pB
      have reg : arity P r a = 1 := by simp [slots,ar,ap]
      apply Classical.byContradiction
      intro absent
      have cap := caps P r a
      have enough : 0 < (highs P r a false).length := by unfold arity at reg; omega
      obtain ⟨v,hv⟩ := List.exists_mem_of_length_pos enough
      obtain ⟨va,vb,vh⟩ := (high_mem P r).mp hv
      have wedge : HighWedge P r a v := by
        refine ⟨vb,va,vh,?_⟩
        intro w t
        have wm := (touch_ends t).2
        have white : P.part w = true := by simp [P.cross _ _ (touch_adj (List.mem_toFinset.mp a.property) t),vb]
        have noUpper := fun h => absent ⟨w,wm,white,h⟩
        exact lt_of_le_of_ne (le_of_not_gt noUpper) (radial_ne P r wm)
      obtain ⟨b,bB,_,paths⟩ := saddle_free_destination P r part ac bc cc qa qb qc ra sq free
      let c := classColor (G := G) A B
      have cA : c a = 0 := by simp [c,classColor,aA]
      have cB : c b = 1 := by
        have nn : b.val ∉ A := fun ba => dis _ ba bB
        simp [c,classColor,nn,bB]
      have same : c b = c a := ((paths a v ar wedge).endpoint P r c (classColor_proper part ac bc cc)).1
      rw [cA,cB] at same
      exact (by decide : (1 : ZMod 3) ≠ 0) same
  obtain ⟨w,wa,ww,wh⟩ := whiteHigh
  obtain ⟨l,lb,wl⟩ := List.mem_flatten.mp (bc.mem_iff.mpr (List.mem_finRange w))
  let b : Face G := ⟨l,List.mem_toFinset.mpr (part.mem_iff.mp (by simp [lb]))⟩
  have wb : w ∈ b.val := wl
  have ab : a ≠ b := fun e => dis b.val (e ▸ aA) lb
  obtain ⟨e,_,edges⟩ := incident_dual_edge wa wb ab
  have ne := saddle_free_AB_no_equal_high P r part ac bc cc qa qb qc ra sq free aA lb wa wb ww wh
  have ha := height_of_radius P r wa
  have hb := height_of_radius P r wb
  simp [phase,ww] at ha hb
  have rise : height P r (corner b) = height P r (corner a)+6 := by omega
  exact ⟨b,e,lb,edges,rise⟩

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.saddle_free_AB_no_equal_high

#print axioms HeZhang.FacialMap.Sphere.Branch330.saddle_free_AB_rise
#print axioms HeZhang.FacialMap.Sphere.Branch330.saddle_free_B_no_equal_high
