import HeZhangSphere.Branch411TriangleIndex

namespace HeZhang.FacialMap.Sphere.Branch411
open Site TriangleRoot
variable {n : ℕ} {G : Map n} (P : Bipartition G) (o : Fin n)

private theorem face_marked_card (white : P.part o = true) (q : Face G) :
    2*(q.val.toFinset.filter (fun v => faceMark P o q v)).card = q.val.length + faceDegree P o q := by
  classical
  let S := q.val.toFinset
  let A := S.filter (fun v => faceMark P o q v)
  let B := S.filter (fun v => P.part v = false)
  let L := faceLows P o q false
  let W := faceLows P o q true
  let R := S.filter (fun v => v = o)
  have m (v : Fin n) (hv : v ∈ S) :
      (if v ∈ A then 1 else 0) + (if v ∈ L then 1 else 0) =
      (if v ∈ B then 1 else 0) + (if v ∈ W then 1 else 0) + (if v ∈ R then 1 else 0) := by
    have inQ := List.mem_toFinset.mp hv
    by_cases vo : v = o
    · subst v
      simp [A,B,L,W,R,hv,faceMark,face_low_mem,white,inQ,at_corner P o inQ]
    have neq : dist P o (center v) ≠ dist P o (corner q) := by
      have hc := residue P o (center v)
      have hq := residue P o (corner q)
      cases b : P.part v <;> simp [phase,b] at hc hq <;> omega
    cases co : P.part v <;> by_cases low : dist P o (center v) < dist P o (corner q)
    all_goals have notEq := neq
    · have h : ¬dist P o (corner q) < dist P o (center v) := by omega
      simp [A,B,L,W,R,hv,faceMark,face_low_mem,co,inQ,vo,low,h]
    · have h : dist P o (corner q) < dist P o (center v) := by omega
      simp [A,B,L,W,R,hv,faceMark,face_low_mem,co,inQ,vo,low,h]
    · simp [A,B,L,W,R,hv,faceMark,face_low_mem,co,inQ,vo,low]
    · simp [A,B,L,W,R,hv,faceMark,face_low_mem,co,inQ,vo,low]
  have count {T : Finset (Fin n)} (sub : T ⊆ S) :
      (∑ v ∈ S, if v ∈ T then (1 : ℕ) else 0) = T.card := by
    rw [Finset.sum_boole,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr sub]
    rfl
  have qSub (b) : faceLows P o q b ⊆ S := Finset.filter_subset _ _
  have total := Finset.sum_congr rfl (fun v hv => m v hv)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
    count (Finset.filter_subset _ _ : A ⊆ S),count (qSub false),
    count (Finset.filter_subset _ _ : B ⊆ S),count (qSub true),count (Finset.filter_subset _ _ : R ⊆ S)] at total
  have whites := Fold.face_whites P q
  have split := (List.filter_append_perm P.part q.val).length_eq
  simp only [List.length_append] at split
  have bCard : B.card = (q.val.filter (fun v => !P.part v)).length := by
    have eq : B = (q.val.filter (fun v => !P.part v)).toFinset := by
      ext v
      cases h : P.part v <;> simp [B,S,h]
    rw [eq,List.toFinset_card_of_nodup ((G.facial _ (List.mem_toFinset.mp q.property)).1.filter _)]
  have bSize : 2*B.card = q.val.length := by omega
  have rc : R.card = if o ∈ q.val then 1 else 0 := by
    have eq : R = if o ∈ q.val then {o} else ∅ := by
      ext v
      by_cases h : v = o <;> by_cases m : o ∈ q.val <;> simp [R,S,h,m]
    rw [eq]; split <;> simp
  have signed := face_degree_low_difference P o white q
  change (faceDegree P o q : ℤ) = 2*((W.card : ℤ) - (L.card : ℤ) + if o ∈ q.val then 1 else 0) at signed
  change 2*A.card = _
  change A.card + L.card = B.card + W.card + R.card at total
  have signedTotal : (A.card : ℤ) + L.card = B.card + W.card + R.card := by exact_mod_cast total
  have signedSize : 2*(B.card : ℤ) = q.val.length := by exact_mod_cast bSize
  suffices hs : 2*(A.card : ℤ) = (q.val.length : ℤ) + faceDegree P o q by exact_mod_cast hs
  by_cases oq : o ∈ q.val <;> simp only [oq,if_true,if_false] at rc signed
  · have rOne : (R.card : ℤ) = 1 := by exact_mod_cast rc
    linarith
  · have rZero : (R.card : ℤ) = 0 := by exact_mod_cast rc
    linarith

theorem triangular_marked_euler (white : P.part o = true) :
    2*(∑ v : Fin n, faceMarkCount P o v) = 3*n + 2*(TriangleRoot.support P o).card := by
  classical
  have h (v : Fin n) : faceMarkCount P o v = ∑ q : Face G, if v ∈ q.val ∧ faceMark P o q v then 1 else 0 := by
    simp [faceMarkCount,Finset.sum_boole]
  have count (q : Face G) : (∑ v : Fin n, if v ∈ q.val ∧ faceMark P o q v then 1 else 0) =
      (q.val.toFinset.filter (fun v => faceMark P o q v)).card := by
    rw [Finset.sum_boole]
    have eq : Finset.univ.filter (fun v => v ∈ q.val ∧ faceMark P o q v) =
        q.val.toFinset.filter (fun v => faceMark P o q v) := by ext v; simp
    rw [eq]
    rfl
  simp_rw [h]
  rw [Finset.sum_comm]
  simp_rw [count]
  rw [Finset.mul_sum]
  simp_rw [face_marked_card P o white]
  rw [Finset.sum_add_distrib,count_degrees P o]
  congr 1
  rw [Finset.sum_coe_sort _ List.length,List.sum_toFinset _ (faces_nodup G),←dart_count G]
  simp [List.length_flatMap,Function.comp_def,darts_length]

private theorem selected_iff (white : P.part o = true) (e : Edge G) :
    e ∈ TriangleRoot.support P o ↔ faceSelected P o e := by
  simp only [TriangleRoot.support,Finset.mem_filter,Finset.mem_univ,true_and,unit_load P o white,faceSelected]
  split <;> simp_all

theorem sum_root_selected_degree (white : P.part o = true) :
    (∑ x : Fin n, faceSelectedDegree P o x) = 2*(TriangleRoot.support P o).card := by
  classical
  have expand (x : Fin n) : faceSelectedDegree P o x = ∑ e : Edge G,
      if atVertex x e ∧ faceSelected P o e then 1 else 0 := by simp [faceSelectedDegree,Finset.sum_boole]
  simp_rw [expand]
  rw [Finset.sum_comm]
  have per (e : Edge G) : (∑ x : Fin n, if atVertex x e ∧ faceSelected P o e then 1 else 0) =
      if e ∈ TriangleRoot.support P o then 2 else 0 := by
    simp only [selected_iff P o white e]
    by_cases h : faceSelected P o e
    · simp only [h,and_true,if_true,Finset.sum_boole]
      have eq : Finset.univ.filter (fun x => atVertex x e) = {src G e,dst G e} := by ext; simp [atVertex,eq_comm]
      rw [eq,Finset.card_pair (show src G e ≠ dst G e from unequal G e.val)]
      rfl
    · simp [h]
  simp_rw [per]
  simp [←Finset.sum_filter,Nat.mul_comm]

noncomputable def faceDefects : Finset (Fin n) :=
  Finset.univ.filter (fun v => faceSelectedDegree P o v + 1 < faceMarkCount P o v)

section TwoSquares
variable (white : P.part o = true) {i j : Face G}
variable (oi : o ∈ i.val) (oj : o ∈ j.val) (ij : i ≠ j) (si : i.val.length = 4) (sj : j.val.length = 4)
include white oi oj ij si sj

private theorem defect_cases {v} (mem : v ∈ faceDefects P o) :
    BlackFaceStop P o v ∨ WhiteFaceStop P o v := by
  have large := (Finset.mem_filter.mp mem).2
  cases co : P.part v
  · exact Or.inl ((face_black_index P o white oi oj ij si sj co).resolve_left (by omega)).2
  · exact Or.inr ((face_white_index P o white oi oj ij si sj co).resolve_left (by omega)).2

theorem one_face_defect : (faceDefects P o).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro v hv w hw
  have sameB {v w : Fin n} (x : BlackFaceStop P o v) (y : BlackFaceStop P o w) : v = w := by
    obtain ⟨a,b,u,z,arr,dead,vb,vz,_⟩ := x.terminal
    obtain ⟨c,d,t,l,arr',dead',wd,wl,_⟩ := y.terminal
    have ⟨_,bd,_,zl⟩ := last_face_band_unique P o white oi oj ij si sj (arr.lastBand P o dead) (arr'.lastBand P o dead')
    exact (opposite_capacity P arr.wedge.1 arr.wedge.2.1 vb (bd ▸ wd) x.black y.black vz (zl ▸ wl)).2
  have mixed {v w : Fin n} (x : BlackFaceStop P o v) (y : WhiteFaceStop P o w) : False := by
    obtain ⟨a,b,u,z,arr,dead,_,_,_⟩ := x.terminal
    obtain ⟨c,d,t,stop,h⟩ := y.terminal
    have ⟨ac,bd,_,_⟩ := last_face_band_unique P o white oi oj ij si sj (arr.lastBand P o dead) stop
    have rise := arr.rise
    rw [ac,bd] at rise
    omega
  rcases defect_cases P o white oi oj ij si sj hv with b|b <;> rcases defect_cases P o white oi oj ij si sj hw with d|d
  · exact sameB b d
  · exact False.elim (mixed b d)
  · exact False.elim (mixed d b)
  · obtain ⟨a,b,u,one,_⟩ := b.terminal
    obtain ⟨c,d,t,two,_⟩ := d.terminal
    exact (last_face_band_unique P o white oi oj ij si sj one two).2.2.2

theorem face_saddle_no_defects {q : Face G} (saddle : 2 < faceDegree P o q) :
    faceDefects P o = ∅ := by
  obtain ⟨_,⟨b,bm⟩,⟨z,wedge⟩,dead⟩ := face_saddle_geometry P o white oi oj ij si sj saddle
  obtain ⟨a,u,arr⟩ := face_wedge_predecessor P o wedge
  have one := arr.lastBand P o dead
  apply Finset.eq_empty_of_forall_not_mem
  intro v hv
  rcases defect_cases P o white oi oj ij si sj hv with black|whiteStop
  · obtain ⟨c,d,t,w,arr',dead',_,_,hi⟩ := black.terminal
    have eq := (last_face_band_unique P o white oi oj ij si sj one (arr'.lastBand P o dead')).2.1
    obtain ⟨bq,bB,lo⟩ := (face_low_mem P o).mp bm
    exact Nat.lt_asymm lo (eq ▸ hi b (eq ▸ bq) bB)
  · obtain ⟨c,d,t,stop,h⟩ := whiteStop.terminal
    have ⟨ac,bd,_,_⟩ := last_face_band_unique P o white oi oj ij si sj one stop
    have rise := arr.rise
    rw [ac,bd] at rise
    omega

theorem face_root_support_lower :
    G.faces.length ≤ (TriangleRoot.support P o).card + (faceDefects P o).card + 1 := by
  classical
  have point (v : Fin n) : faceMarkCount P o v + (if v = o then 1 else 0) ≤
      faceSelectedDegree P o v + 1 + (if v ∈ faceDefects P o then 1 else 0) := by
    by_cases vo : v = o
    · subst v
      have low := root_mark_le_degree P o white
      simp only [if_pos rfl]
      split <;> omega
    simp only [if_neg vo,add_zero]
    by_cases bad : v ∈ faceDefects P o
    · rw [if_pos bad]
      cases co : P.part v
      · rcases face_black_index P o white oi oj ij si sj co with h|h
        · omega
        · omega
      · rcases face_white_index P o white oi oj ij si sj co with h|h
        · omega
        · omega
    · rw [if_neg bad]
      have h : ¬ (faceSelectedDegree P o v + 1 < faceMarkCount P o v) := by simpa [faceDefects] using bad
      omega
  have all := Finset.sum_le_sum (s := Finset.univ) (fun v _ => point v)
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one,Finset.sum_boole,Finset.filter_mem_eq_inter,Finset.univ_inter,
    sum_root_selected_degree P o white] at all
  change (∑ v : Fin n, faceMarkCount P o v) + 1 ≤
    2*(TriangleRoot.support P o).card + n + (faceDefects P o).card at all
  have e := triangular_marked_euler P o white
  have sphere := G.sphere
  rw [dart_count G] at sphere
  omega

omit oi oj ij si sj in

/-- The root accounts for one strict local index unit. If a second
centroid is a peak and there are no defects, the original support already
has at least one edge per face. -/
theorem face_root_support_with_extra {v : Fin n} (vo : v ≠ o)
    (extra : faceMarkCount P o v ≤ faceSelectedDegree P o v)
    (none : faceDefects P o = ∅) : G.faces.length ≤ (TriangleRoot.support P o).card := by
  classical
  have point (w : Fin n) : faceMarkCount P o w + (if w = o then 1 else 0) + (if w = v then 1 else 0) ≤
      faceSelectedDegree P o w + 1 := by
    by_cases wo : w = o
    · subst w
      simpa [Ne.symm vo] using (Nat.add_le_add_right (root_mark_le_degree P o white) 1)
    by_cases wv : w = v
    · subst w
      simpa [vo] using (Nat.add_le_add_right extra 1)
    have t : w ∉ faceDefects P o := by simp [none]
    have bound : faceMarkCount P o w ≤ faceSelectedDegree P o w + 1 := by
      simpa [faceDefects] using t
    simpa [wo,wv] using bound
  have all := Finset.sum_le_sum (s := Finset.univ) (fun w _ => point w)
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one,sum_root_selected_degree P o white] at all
  have e := triangular_marked_euler P o white
  have sphere := G.sphere
  rw [dart_count G] at sphere
  omega

end TwoSquares

end HeZhang.FacialMap.Sphere.Branch411
#print axioms HeZhang.FacialMap.Sphere.Branch411.triangular_marked_euler
#print axioms HeZhang.FacialMap.Sphere.Branch411.one_face_defect
#print axioms HeZhang.FacialMap.Sphere.Branch411.face_saddle_no_defects
#print axioms HeZhang.FacialMap.Sphere.Branch411.face_root_support_lower
