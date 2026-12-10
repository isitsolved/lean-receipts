import HeZhangSphere.Branch411AdjacentBudget
import HeZhangSphere.Branch330Split

namespace HeZhang.FacialMap.Sphere.Branch411
open TriangleRoot Classical
variable {n : ℕ} {G : Map n} (P : Bipartition G) (o : Fin n)

noncomputable def faceSigned (v : Fin n) : ℤ :=
  if P.part v then -(triangleLevel P o v : ℤ) else triangleLevel P o v

/-- Face-root conservation for actual darts, with the correction at the
root centroid included. No assumption on the number of folds or peaks. -/
theorem degree_signed (white : P.part o = true) (q : Face G) :
    (faceDegree P o q : ℤ) = 2*(q.val.map (faceSigned P o)).sum := by
  classical
  let L := triangleLevel P o
  let mark (d : Fin n × Fin n) : ℤ := if L d.1 = L d.2 then 0 else 1
  let F := fun x => (L x : ℚ)
  let term (d : Dart G) : ℤ := if faceOf G d = q then mark d.val else 0
  have localSum : (∑ d : Dart G, term d) = ((darts q.val).map mark).sum := by
    have eq (d : Dart G) : term d = if d.val ∈ darts q.val then mark d.val else 0 := by simp [term,faceOf_eq]
    simp_rw [eq]
    rw [Finset.sum_coe_sort _ (fun d => if d ∈ darts q.val then mark d else 0), ←Finset.sum_filter]
    have same : ((G.faces.flatMap darts).toFinset.filter (· ∈ darts q.val)) = (darts q.val).toFinset := by
      ext d
      simp only [Finset.mem_filter,List.mem_toFinset,List.mem_flatMap,and_iff_right_iff_imp]
      exact fun hd => ⟨q.val,List.mem_toFinset.mp q.property,hd⟩
    rw [same,List.sum_toFinset _ ((List.pairwise_flatMap.mp (darts_nodup G)).1 _ (List.mem_toFinset.mp q.property))]
  have two (e : Edge G) : term e.val + term (reverseDart G e.val) =
      if e ∈ (TriangleRoot.support P o).filter (fun e => q ∈ sides e) then 1 else 0 := by
    obtain ⟨c,hc⟩ := face_three_color G
    have neq : left G e ≠ right G e := fun h => hc e (congrArg c h)
    change (if left G e = q then (if L (src G e) = L (dst G e) then 0 else 1) else 0) +
      (if right G e = q then (if L (dst G e) = L (src G e) then 0 else 1) else 0) = _
    have test : e ∈ TriangleRoot.support P o ↔ L (src G e) ≠ L (dst G e) := by
      simp only [TriangleRoot.support,Finset.mem_filter,Finset.mem_univ,true_and,unit_load P o white]
      change 0 < (if L (src G e) = L (dst G e) then (0 : ℚ) else 1) ↔ _
      split <;> simp_all
    simp only [Finset.mem_filter,test,sides,Finset.mem_insert,Finset.mem_singleton]
    by_cases a : left G e = q <;> by_cases b : right G e = q <;> by_cases eq : L (src G e) = L (dst G e) <;>
      first | exact False.elim (neq (a.trans b.symm)) |
        simp [a,b,eq,Ne.symm,eq_comm (a := q),eq_comm (a := L (dst G e))]
  rw [←(orientations G).sum_comp term,Fintype.sum_sum_type,←Finset.sum_add_distrib] at localSum
  change (∑ e : Edge G, (term e.val + term (reverseDart G e.val))) = _ at localSum
  simp_rw [two] at localSum
  simp only [Finset.sum_boole,Finset.filter_mem_eq_inter,Finset.univ_inter] at localSum
  change (faceDegree P o q : ℤ) = _ at localSum
  rw [localSum]
  have boundary := boundaryLoad_eq P F q
  rw [List.sum_toFinset _ (G.facial _ (List.mem_toFinset.mp q.property)).1] at boundary
  have m (d : Fin n × Fin n) (hd : d ∈ darts q.val) :
      (if P.part d.1 then F d.2 - F d.1 else F d.1 - F d.2) = (mark d : ℚ) := by
    let dart : Dart G := ⟨d,List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨_,List.mem_toFinset.mp q.property,hd⟩)⟩
    let e := undirected dart
    have l := unit_load P o white e
    change load P F e = _ at l
    have cr := P.cross _ _ (adjacent G dart)
    change P.part d.2 = !P.part d.1 at cr
    have ep : e.val.val = edge d.1 d.2 := edge_pair _
    unfold load src dst at l
    rw [ep] at l
    unfold edge at l
    split at l <;> cases col : P.part d.1 <;> by_cases same : L d.1 = L d.2 <;>
      simpa [mark,col,cr,same,Ne.symm,eq_comm,L] using l
  unfold boundaryLoad at boundary
  rw [List.map_congr_left m] at boundary
  have termEq (v) : signedAt P F v = (faceSigned P o v : ℚ) := by
    cases co : P.part v <;> simp [F,L,faceSigned,signedAt,co]
  simp_rw [termEq] at boundary
  have sums {T : Type} (xs : List T) (v : T → ℤ) :
      (xs.map (fun x => (v x : ℚ))).sum = ((xs.map v).sum : ℤ) := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp [ih]
  rw [sums,sums] at boundary
  exact_mod_cast boundary

theorem degree_zero_iff (white : P.part o = true) (q : Face G) :
    faceDegree P o q = 0 ↔ flatFace P o q := by
  constructor
  · intro zero x xq y yq
    apply Branch330.rim_value (triangleLevel P o) q.val _ xq yq
    intro d hd
    let a : Dart G := ⟨d,List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨_,List.mem_toFinset.mp q.property,hd⟩)⟩
    let e := undirected a
    have aq : faceOf G a = q := (faceOf_eq G).mpr hd
    have side : q ∈ sides e := by simp [e,dart_sides,aq]
    by_contra diff
    have neq : triangleLevel P o (src G e) ≠ triangleLevel P o (dst G e) := by
      unfold src dst; rw [show e.val.val = edge d.1 d.2 from edge_pair _]
      unfold edge; split <;> first | exact diff | exact Ne.symm diff
    have hit : e ∈ (TriangleRoot.support P o).filter (fun e => q ∈ sides e) := by
      simp [side,TriangleRoot.support,unit_load P o white,neq]
    have pos : 0 < faceDegree P o q := Finset.card_pos.mpr ⟨e,hit⟩
    omega
  · intro flat
    unfold faceDegree
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_of_forall_not_mem
    intro e hit
    obtain ⟨yes,side⟩ := Finset.mem_filter.mp hit
    have pos := (Finset.mem_filter.mp yes).2
    obtain ⟨a,b⟩ := side_contains side
    simp [unit_load P o white,flat _ a _ b] at pos

end HeZhang.FacialMap.Sphere.Branch411
#print axioms HeZhang.FacialMap.Sphere.Branch411.degree_signed
#print axioms HeZhang.FacialMap.Sphere.Branch411.degree_zero_iff
