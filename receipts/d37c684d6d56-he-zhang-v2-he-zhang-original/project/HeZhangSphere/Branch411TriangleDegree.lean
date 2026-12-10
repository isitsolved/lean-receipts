import HeZhangSphere.Branch411TriangleWedge

namespace HeZhang.FacialMap.Sphere.Branch411
open Site TriangleRoot
variable {n : ℕ} {G : Map n} (P : Bipartition G) (o : Fin n)

noncomputable def faceLows (q : Face G) (b : Bool) : Finset (Fin n) :=
  q.val.toFinset.filter (fun x => P.part x = b ∧ dist P o (center x) < dist P o (corner q))

theorem face_low_mem {q : Face G} {b : Bool} {x : Fin n} :
    x ∈ faceLows P o q b ↔ x ∈ q.val ∧ P.part x = b ∧ dist P o (center x) < dist P o (corner q) := by
  classical
  simp [faceLows]

theorem face_low_cap (q : Face G) (b : Bool) :
    2*(faceLows P o q b).card ≤ q.val.length := by
  classical
  have whites := Fold.face_whites P q
  have split := (List.filter_append_perm P.part q.val).length_eq
  simp only [List.length_append] at split
  have lim : faceLows P o q b ⊆ (q.val.filter (fun x => P.part x == b)).toFinset := by
    intro x hx
    obtain ⟨mem,color,_⟩ := (face_low_mem P o).mp hx
    simp [mem,color]
  have count := Finset.card_le_card lim
  rw [List.toFinset_card_of_nodup ((G.facial _ (List.mem_toFinset.mp q.property)).1.filter _)] at count
  cases b
  · have eq : (fun x => P.part x == false) = (fun x => !P.part x) := by
      funext x
      cases col : P.part x <;> simp [col]
    rw [eq] at count
    omega
  · have eq : (fun x => P.part x == true) = P.part := by
      funext x
      cases col : P.part x <;> simp [col]
    rw [eq] at count
    omega

private theorem radial_band {q : Face G} {x : Fin n} (xq : x ∈ q.val) :
    (dist P o (center x)/6 : ℤ) = (dist P o (corner q)/6 : ℤ) -
      if dist P o (center x) < dist P o (corner q) then 1 else 0 := by
  have up := triangle_inequality P o (MeshStep.radius (P := P) xq)
  have down := triangle_inequality P o (MeshStep.radiusRev (P := P) xq)
  have xc := residue P o (center x)
  have qc := residue P o (corner q)
  cases color : P.part x <;> simp [phase,color] at up down xc qc <;> split <;> omega

/-- The face-root support degree has the same low-tip difference formula
as the point distance, with one extra unit at each of the root corners. -/
theorem face_degree_low_difference (white : P.part o = true) (q : Face G) :
    (faceDegree P o q : ℤ) = 2*((faceLows P o q true).card - ((faceLows P o q false).card : ℤ) +
      if o ∈ q.val then 1 else 0) := by
  classical
  let H : ℤ := (dist P o (corner q)/6 : ℕ) + 1
  let S := q.val.toFinset
  let tint (x : Fin n) : ℤ := if P.part x then 1 else 0
  let upper (x : Fin n) : ℤ := if x ∈ faceLows P o q true then 1 else 0
  let lower (x : Fin n) : ℤ := if x ∈ faceLows P o q false then 1 else 0
  let root (x : Fin n) : ℤ := if x = o then 1 else 0
  have level (x) (xq : x ∈ q.val) : (triangleLevel P o x : ℤ) = H -
      (if dist P o (center x) < dist P o (corner q) then 1 else 0) - root x := by
    by_cases xo : x = o
    · subst x
      simp [H,root,triangleLevel,at_corner P o xq]
    · have h := radial_band P o xq
      simp [triangleLevel,xo,root,H]
      omega
  have point (x) (m : x ∈ S) :
      faceSigned P o x = H - 2*H*tint x + upper x - lower x + root x := by
    have xq := List.mem_toFinset.mp m
    have eq := level x xq
    by_cases xo : x = o
    · subst x
      simp [faceSigned,triangleLevel,tint,root,upper,lower,H,face_low_mem,white,at_corner P o xq]
    · cases color : P.part x <;>
        simp [faceSigned,color,tint,root,xo,upper,lower,face_low_mem,xq,eq] <;>
        split <;> ring
  have whites := Fold.face_whites P q
  have nd := (G.facial _ (List.mem_toFinset.mp q.property)).1
  have nWhites : (∑ x ∈ S, tint x) = ((q.val.filter P.part).length : ℤ) := by
    unfold tint
    rw [Finset.sum_boole]
    have eq : S.filter (fun x => P.part x = true) = (q.val.filter P.part).toFinset := by ext x; simp [S]
    rw [eq,List.toFinset_card_of_nodup (nd.filter _)]
  have posCount : (∑ x ∈ S, upper x) = ((faceLows P o q true).card : ℤ) := by
    unfold upper
    rw [Finset.sum_boole]
    have same : S.filter (fun x => x ∈ faceLows P o q true) = faceLows P o q true := by
      ext x
      simp only [Finset.mem_filter,and_iff_right_iff_imp]
      exact fun h => List.mem_toFinset.mpr ((face_low_mem P o).mp h).1
    rw [same]
  have negCount : (∑ x ∈ S, lower x) = ((faceLows P o q false).card : ℤ) := by
    unfold lower
    rw [Finset.sum_boole]
    have same : S.filter (fun x => x ∈ faceLows P o q false) = faceLows P o q false := by
      ext x
      simp only [Finset.mem_filter,and_iff_right_iff_imp]
      exact fun h => List.mem_toFinset.mpr ((face_low_mem P o).mp h).1
    rw [same]
  have rootSum : (∑ x ∈ S, root x) = if o ∈ q.val then 1 else 0 := by
    simp [root,S]
  have sum := degree_signed P o white q
  rw [←List.sum_toFinset _ nd,show q.val.toFinset = S from rfl,Finset.sum_congr rfl point] at sum
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,
    nWhites,posCount,negCount,rootSum] at sum
  have length : ((S.card : ℕ) : ℤ) = 2*((q.val.filter P.part).length : ℤ) := by
    rw [show S = q.val.toFinset from rfl,List.toFinset_card_of_nodup nd]
    exact_mod_cast whites.symm
  rw [length] at sum
  linear_combination sum

theorem root_corner_degree (white : P.part o = true) {q : Face G} (oq : o ∈ q.val) :
    faceDegree P o q = 2 := by
  have no (b) : faceLows P o q b = ∅ := by
    ext x
    simp [face_low_mem,at_corner P o oq]
  have h := face_degree_low_difference P o white q
  simp [no,oq] at h
  omega

theorem wedge_of_no_low_neighbor {q : Face G} {z : Fin n}
    (mem : z ∈ faceLows P o q true)
    (none : ∀ b, Touch q.val z b → b ∉ faceLows P o q false) :
    faceLowWedge P o q z := by
  obtain ⟨zq,wz,lo⟩ := (face_low_mem P o).mp mem
  refine ⟨zq,wz,lo,?_⟩
  intro b zb
  have bb : P.part b = false := by simp [P.cross _ _ (touch_adj (List.mem_toFinset.mp q.property) zb),wz]
  have notLow := none b zb
  have bq := (Fold.touch_ends zb).2
  simp [face_low_mem,bq,bb] at notLow
  have qmod := residue P o (corner q)
  have bmod := residue P o (center b)
  simp [phase,bb] at qmod bmod
  omega

theorem face_degree_at_most_four (white : P.part o = true) {i j : Face G}
    (oi : o ∈ i.val) (oj : o ∈ j.val) (ij : i ≠ j) (si : i.val.length = 4) (sj : j.val.length = 4)
    (q : Face G) : faceDegree P o q ≤ 4 := by
  classical
  by_cases oq : o ∈ q.val
  · simp [root_corner_degree P o white oq]
  have e := face_degree_low_difference P o white q
  simp only [if_neg oq,add_zero] at e
  have cap := face_low_cap P o q true
  have len := (G.facial _ (List.mem_toFinset.mp q.property)).2
  apply Classical.byContradiction
  intro large
  have two : 1 < (faceLows P o q true).card := by omega
  have empty : faceLows P o q false = ∅ := Finset.card_eq_zero.mp (by omega)
  obtain ⟨z,m,w,n,zw⟩ := Finset.one_lt_card.mp two
  have one {x} (h : x ∈ faceLows P o q true) : faceLowWedge P o q x := by
    exact wedge_of_no_low_neighbor P o h (fun _ _ => by simp [empty])
  exact zw (one_face_wedge_at_height P o white oi oj ij si sj (one m) (one n) rfl).2

end HeZhang.FacialMap.Sphere.Branch411
#print axioms HeZhang.FacialMap.Sphere.Branch411.face_degree_low_difference
#print axioms HeZhang.FacialMap.Sphere.Branch411.face_degree_at_most_four
