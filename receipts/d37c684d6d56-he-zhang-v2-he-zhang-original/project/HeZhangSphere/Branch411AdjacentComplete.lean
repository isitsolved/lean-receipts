import HeZhangSphere.Branch411FaceRepair
import HeZhangSphere.Branch411FaceCutAnchor
import HeZhangSphere.Branch411Separated

namespace HeZhang.FacialMap.Sphere.Branch411
open Site TriangleRoot Branch600
variable {n : ℕ} {G : Map n}
variable {A B C : List (List (Fin n))}
variable (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
variable (qa : squares A = 4) (qb : squares B = 1) (qc : squares C = 1)
include part ac bc cc qa qb qc

theorem adjacent_with_saddle (P : Bipartition G) (o : Fin n) (white : P.part o = true)
    {i j : Face G} (oi : o ∈ i.val) (oj : o ∈ j.val) (ij : i ≠ j)
    (si : i.val.length = 4) (sj : j.val.length = 4)
    {q : Face G} (saddle : 2 < faceDegree P o q) : cfSize G (2*A.length+B.length) := by
  classical
  obtain ⟨qA,p,t,pt,_,tA,path,_,fp,ft,all⟩ :=
    adjacent_saddle_routes P o white oi oj ij si sj part ac bc cc qa qb qc saddle
  have no : o ∉ q.val := fun oq => by rw [root_corner_degree P o white oq] at saddle; omega
  have high : 0 < dist P o (corner q) := Nat.pos_of_ne_zero (fun z => no ((triangle_corner_zero P o q).mp z))
  obtain ⟨f,repaired⟩ := path.repair P o white high
  have p0 : faceValue P o p.val = 0 := (flat_value P o white p).mp fp
  have pQ : p ≠ q := fun eq => by
    have h := (degree_zero_iff P o white p).mpr fp
    rw [eq] at h
    omega
  have full (g : Face G) (gt : g ≠ t) : occupancyQ P f g ≠ 0 := by
    rw [repaired.occupancy]
    by_cases gq : g = q
    · subst g
      have cap := face_degree_at_most_four P o white oi oj ij si sj q
      have eq := degree_signed P o white q
      change (faceDegree P o q : ℤ) = 2*faceValue P o q.val at eq
      have val : faceValue P o q.val = 2 := by omega
      norm_num [val,Ne.symm pQ]
    by_cases gp : g = p
    · simp [gp,p0,pQ]
    · have reg : faceDegree P o g ≤ 2 :=
        le_of_not_gt (fun hi => gq (only_one_face_saddle P o white oi oj ij si sj hi saddle))
      have pos : faceDegree P o g ≠ 0 := fun z => (all g ((degree_zero_iff P o white g).mp z)).elim gp gt
      have eq := degree_signed P o white g
      change (faceDegree P o g : ℤ) = 2*faceValue P o g.val at eq
      have val : faceValue P o g.val = 1 := by omega
      norm_num [val,gp,gq]
  have keep := repaired.spare (classColor A B) (classColor_proper part ac bc cc)
    t pt.symm ft (by simp [classColor,tA,qA])
  obtain ⟨x,xt,black,addTwo,forced⟩ := repaired.cuts.forcing_peak_of_preserved P o
    part ac bc cc qa qb qc white oi oj ij si sj saddle ft keep full
  let U := supp P (anchorPotential P f x)
  have budget := (adjacent_saddle_budget P o white oi oj ij si sj part ac bc cc qa qb qc saddle).1
  have target := (quota_lengths G A B C part ac bc cc qa qb qc).2.2
  have number : U.card = 2*A.length+B.length := by
    change U.card = (supp P f).card + 2 at addTwo
    rw [addTwo,repaired.card]
    omega
  exact ⟨primalEdges G U,U.nodup_toList.map (fun _ _ eq => Subtype.ext (Subtype.ext eq)),
    by simpa [primalEdges] using number,fun e he => by
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp he
      exact ⟨v.property,adjacent G v.val⟩,forced⟩

/-- Any pair of incident square faces supplies the face-root construction
at the exact (4,1,1) budget. -/
theorem adjacent_complete (near : Disk.AdjacentSquares G) : cfSize G (2*A.length+B.length) := by
  classical
  obtain ⟨i,j,o,ij,si,sj,oi,oj⟩ := near
  obtain ⟨P⟩ := bipartition G
  have chosen : ∃ P : Bipartition G, P.part o = true := by
    cases co : P.part o
    · let Q : Bipartition G := ⟨fun x => !P.part x,fun u v adj => by simp [P.cross _ _ adj]⟩
      exact ⟨Q,by simp [Q,co]⟩
    · exact ⟨P,co⟩
  obtain ⟨P,white⟩ := chosen
  by_cases reg : ∀ q : Face G, faceDegree P o q ≤ 2
  · exact adjacent_without_saddle P o white oi oj ij si sj part ac bc cc qa qb qc reg
  · push_neg at reg
    obtain ⟨q,saddle⟩ := reg
    exact adjacent_with_saddle part ac bc cc qa qb qc P o white oi oj ij si sj saddle

end HeZhang.FacialMap.Sphere.Branch411
#print axioms HeZhang.FacialMap.Sphere.Branch411.adjacent_with_saddle
#print axioms HeZhang.FacialMap.Sphere.Branch411.adjacent_complete
