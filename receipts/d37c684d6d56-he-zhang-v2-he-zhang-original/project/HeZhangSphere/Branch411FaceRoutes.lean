import HeZhangSphere.Branch411TriangleSplit

namespace HeZhang.FacialMap.Sphere.Branch411
open Site TriangleRoot Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (o : Fin n)
variable (white : P.part o = true) {i j : Face G}
variable (oi : o ∈ i.val) (oj : o ∈ j.val) (ij : i ≠ j) (si : i.val.length = 4) (sj : j.val.length = 4)
include white oi oj ij si sj
variable {A B C : List (List (Fin n))}
variable (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
variable (qa : squares A = 4) (qb : squares B = 1) (qc : squares C = 1)
include part ac bc cc qa qb qc

/-- Both strict upper arms of the only face-root saddle lead to the
two actual holes. Their common color is the large class. -/
theorem adjacent_saddle_routes {q : Face G} (saddle : 2 < faceDegree P o q) :
    q.val ∈ A ∧ ∃ (p t : Face G), p ≠ t ∧ p.val ∈ A ∧ t.val ∈ A ∧
      FaceStrand P o q p ∧ FaceStrand P o q t ∧
      flatFace P o p ∧ flatFace P o t ∧ (∀ g, flatFace P o g → g = p ∨ g = t) := by
  classical
  obtain ⟨budget,holes⟩ := adjacent_saddle_budget P o white oi oj ij si sj part ac bc cc qa qb qc saddle
  have none := face_saddle_no_defects P o white oi oj ij si sj saddle
  have rootOnly (v : Fin n) (h : FaceCenterPeak P o v) : v = o := by
    apply Classical.byContradiction
    intro vo
    have index := triangle_peak_index P o white vo h.1 h.2
    have more := face_root_support_with_extra P o white vo index none
    omega
  obtain ⟨p,t,pt,path,other⟩ := triangular_saddle_paths P o white oi oj ij si sj saddle rootOnly
  let c : Face G → ZMod 3 := classColor A B
  have proper := classColor_proper part ac bc cc
  obtain ⟨fp,cp⟩ := path.endpoint P o c proper
  obtain ⟨ft,ct⟩ := other.endpoint P o c proper
  let Z := G.faces.filter (fun l => faceValue P o l == 0)
  have size : Z.length = 2 := by simpa [Z,faceHoles,List.countP_eq_length_filter] using holes
  have got {g : Face G} (h : flatFace P o g) : g.val ∈ Z := by
    have z := (flat_value P o white g).mp h
    simp [Z,z,List.mem_toFinset.mp g.property]
  have all (g : Face G) (fg : flatFace P o g) : g = p ∨ g = t := by
    apply Classical.byContradiction
    intro notBoth
    have gp : g.val ≠ p.val := fun h => notBoth (Or.inl (Subtype.ext h))
    have gt : g.val ≠ t.val := fun h => notBoth (Or.inr (Subtype.ext h))
    have pv : p.val ≠ t.val := fun h => pt (Subtype.ext h)
    have limit := packing_length [g.val,p.val,t.val] Z (by simp [gp,gt,pv])
      (by simp [got fg,got fp,got ft])
    change 3 ≤ Z.length at limit
    omega
  have mass := face_root_support_sum P o white
  rw [←(part.map (faceValue P o)).sum_eq,List.map_append,List.map_append,List.sum_append,List.sum_append,
    conservation P o A ac,conservation P o B bc,conservation P o C cc] at mass
  have quota := quota_lengths G A B C part ac bc cc qa qb qc
  have lengths := part.length_eq
  simp only [List.length_append] at lengths
  have as : (A.map (faceValue P o)).sum = B.length := by
    rw [conservation P o A ac]
    omega
  have inside (f : List (Fin n)) (fa : f ∈ A) : f ∈ G.faces := part.mem_iff.mp (by simp [fa])
  have eqA := holes_excess P o A white inside
  have exNonnegative (X : List (List (Fin n))) : 0 ≤ faceExcess P o X := by
    unfold faceExcess
    induction X with
    | nil => simp
    | cons f l ih => simp only [List.map_cons,List.sum_cons]; exact add_nonneg (le_max_left _ _) ih
  rw [as] at eqA
  have existsA : 0 < faceHoles P o A := by have nonneg := exNonnegative A; omega
  obtain ⟨l,la,l0⟩ := List.countP_pos_iff.mp existsA
  let a : Face G := ⟨l,List.mem_toFinset.mpr (inside l la)⟩
  have fa : flatFace P o a := (flat_value P o white a).mpr (by simpa [a] using l0)
  have zero (g : Face G) : c g = 0 ↔ g.val ∈ A := by
    by_cases m : g.val ∈ A
    · simp [c,classColor,m]
    · by_cases b : g.val ∈ B <;> simp [c,classColor,m,b,show (2 : ZMod 3) ≠ 0 by decide]
  have ca : c a = 0 := (zero a).mpr la
  have cq : c q = 0 := by
    rcases all a fa with eq|eq
    · exact cp.trans (eq ▸ ca)
    · exact ct.trans (eq ▸ ca)
  exact ⟨(zero q).mp cq,p,t,pt,(zero p).mp (cp.symm.trans cq),(zero t).mp (ct.symm.trans cq),
    path,other,fp,ft,all⟩

end HeZhang.FacialMap.Sphere.Branch411
#print axioms HeZhang.FacialMap.Sphere.Branch411.adjacent_saddle_routes
