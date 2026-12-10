import HeZhangSphere.Branch330AdjacentTouch
import HeZhangSphere.Branch411TriangleSplit

namespace HeZhang.FacialMap.Sphere.Branch330
open Site TriangleRoot Branch411 Branch600

variable {n : ℕ} {G : Map n} {A B C : List (List (Fin n))}
variable (part : (A ++ B ++ C).Perm G.faces)
variable (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
variable (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
variable (P : Bipartition G) (o : Fin n) (white : P.part o = true)
variable {i j : Face G} (oi : o ∈ i.val) (oj : o ∈ j.val) (ij : i ≠ j)
variable (si : i.val.length = 4) (sj : j.val.length = 4)

include part in
theorem of_class_two (g : Face G) (col : classColor A B g = 2) : g.val ∈ C := by
  have mem := part.mem_iff.mpr (List.mem_toFinset.mp g.property)
  by_cases a : g.val ∈ A
  · have ne : (0 : ZMod 3) ≠ 2 := by decide
    exact False.elim (ne (by simpa [classColor,a] using col))
  by_cases b : g.val ∈ B
  · have ne : (1 : ZMod 3) ≠ 2 := by decide
    exact False.elim (ne (by simpa [classColor,a,b] using col))
  simpa [a,b] using mem

include part in
theorem class_two_of_mem (g : Face G) (gc : g.val ∈ C) : classColor A B g = 2 := by
  have nd := List.pairwise_append.mp (part.nodup_iff.mpr (faces_nodup G))
  have na : g.val ∉ A := fun ga => nd.2.2 _ (List.mem_append_left _ ga) _ gc rfl
  have nb : g.val ∉ B := fun gb => nd.2.2 _ (List.mem_append_right _ gb) _ gc rfl
  simp [classColor,na,nb]

include part ac bc cc qc white oi oj ij si sj in
/-- Every original fan of the adjacent triangle root has the class of
the third root corner. -/
theorem adjacent_fan_in_small_class {p : Face G} {u : Fin n} (head : Fan P o p u) :
    p.val ∈ C := by
  obtain ⟨a,b,_,oa,fan,arm,_⟩ := traces_to_root P o head
  have ia : i ≠ a := fun eq => no_square_origin P o white oi si b (eq ▸ fan)
  have ja : j ≠ a := fun eq => no_square_origin P o white oj sj b (eq ▸ fan)
  have noCSquare (g : Face G) (sq : g.val.length = 4) : g.val ∉ C := by
    intro gc
    have pos : 0 < squares C := List.countP_pos_iff.mpr ⟨g.val,gc,by simp [sq]⟩
    omega
  have memAB (g : Face G) (ng : g.val ∉ C) : g.val ∈ A ∨ g.val ∈ B := by
    have h := part.mem_iff.mpr (List.mem_toFinset.mp g.property)
    simpa [ng] using h
  have separate (X : List (List (Fin n))) (cv : CoversOnce X)
      {f g : Face G} (of' : o ∈ f.val) (og : o ∈ g.val) (fg : f ≠ g)
      (fm : f.val ∈ X) (gm : g.val ∈ X) : False :=
    fg (Subtype.ext (common_vertex_unique (cover_separates cv) fm gm of' og))
  have ca : a.val ∈ C := by
    by_contra na
    rcases memAB i (noCSquare i si) with im|im <;>
      rcases memAB j (noCSquare j sj) with jm|jm <;>
      rcases memAB a na with am|am
    all_goals first
      | exact separate A ac oi oj ij im jm
      | exact separate B bc oi oj ij im jm
      | exact separate A ac oi oa ia im am
      | exact separate B bc oi oa ia im am
      | exact separate A ac oj oa ja jm am
      | exact separate B bc oj oa ja jm am
  let c := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  have pc : c p = c a := Fold.fan_root_color P a c proper (arm.fan P a)
  exact of_class_two part p (pc.trans (class_two_of_mem part a ca))

include part ac bc cc qc white oi oj ij si sj in
/-- The only possible integer saddle of a (3,3,0) triangle source has
the color of the third source corner. -/
theorem adjacent_saddle_in_small_class {q : Face G} (saddle : 2 < faceDegree P o q) :
    q.val ∈ C := by
  obtain ⟨_,_,⟨z,wedge⟩,_⟩ := face_saddle_geometry P o white oi oj ij si sj saddle
  obtain ⟨p,u,arrival⟩ := face_wedge_predecessor P o wedge
  have pc := adjacent_fan_in_small_class part ac bc cc qc P o white oi oj ij si sj arrival.fan
  exact of_class_two part q ((arrival.color _ (classColor_proper part ac bc cc)).trans (class_two_of_mem part p pc))

private theorem excess_of_unique {q : Face G} (two : faceValue P o q.val = 2)
    (rest : ∀ g : Face G, g ≠ q → faceValue P o g.val ≤ 1)
    (X : List (List (Fin n))) (nd : X.Nodup) (inside : ∀ l ∈ X, l ∈ G.faces) :
    faceExcess P o X = if q.val ∈ X then 1 else 0 := by
  classical
  have term (l) (lm : l ∈ X) :
      max 0 (faceValue P o l - 1) = if l = q.val then 1 else 0 := by
    split
    · next eq => simp [eq,two]
    · next ne =>
      let g : Face G := ⟨l,List.mem_toFinset.mpr (inside _ lm)⟩
      have cap := rest g (fun e => ne (congrArg Subtype.val e))
      change faceValue P o l ≤ 1 at cap
      exact max_eq_left (by omega)
  unfold faceExcess
  rw [List.map_congr_left (g := fun l => if l = q.val then (1 : ℤ) else 0) term]
  clear term inside
  induction X with
  | nil => simp
  | cons l ls ih =>
    have h := List.nodup_cons.mp nd
    by_cases eq : l = q.val
    · subst l
      simp [ih h.2,h.1]
    · simp [eq,Ne.symm eq,ih h.2]

include part ac bc cc qa qb qc white oi oj ij si sj in
/-- An integer saddle exhausts the adjacent-root forcing budget exactly.
The original selected support meets every face. -/
theorem adjacent_integer_saddle {q : Face G} (saddle : 2 < faceDegree P o q) :
    cfSize G (2*A.length+B.length) := by
  classical
  have inC := adjacent_saddle_in_small_class part ac bc cc qc P o white oi oj ij si sj saddle
  have insideA (l) (h : l ∈ A) := part.mem_iff.mp (show l ∈ A ++ B ++ C by simp [h])
  have insideB (l) (h : l ∈ B) := part.mem_iff.mp (show l ∈ A ++ B ++ C by simp [h])
  have insideC (l) (h : l ∈ C) := part.mem_iff.mp (show l ∈ A ++ B ++ C by simp [h])
  have nd := List.pairwise_append.mp (part.nodup_iff.mpr (faces_nodup G))
  have ab := List.pairwise_append.mp nd.1
  have outA : q.val ∉ A := fun h => nd.2.2 _ (List.mem_append_left _ h) _ inC rfl
  have outB : q.val ∉ B := fun h => nd.2.2 _ (List.mem_append_right _ h) _ inC rfl
  have eq (g : Face G) : (faceDegree P o g : ℤ) = 2*faceValue P o g.val := degree_signed P o white g
  have two : faceValue P o q.val = 2 := by
    have cap := face_degree_at_most_four P o white oi oj ij si sj q
    have e := eq q
    omega
  have rest (g : Face G) (ne : g ≠ q) : faceValue P o g.val ≤ 1 := by
    have d : faceDegree P o g ≤ 2 :=
      le_of_not_gt (fun hi => ne (only_one_face_saddle P o white oi oj ij si sj hi saddle))
    have e := eq g
    omega
  have exA : faceExcess P o A = 0 := by
    simpa [outA] using excess_of_unique P o two rest A ab.1 insideA
  have exB : faceExcess P o B = 0 := by
    simpa [outB] using excess_of_unique P o two rest B ab.2.1 insideB
  have exC : faceExcess P o C = 1 := by
    simpa [inC] using excess_of_unique P o two rest C nd.2.1 insideC
  have a := triangle_mass P o white A ac insideA
  have b := triangle_mass P o white B bc insideB
  have c := triangle_mass P o white C cc insideC
  rw [exA] at a
  rw [exB] at b
  rw [exC] at c
  have ai := color_incidence G A insideA ac
  have bi := color_incidence G B insideB bc
  have ci := color_incidence G C insideC cc
  have len := part.length_eq
  simp only [List.length_append] at len
  have none := face_saddle_no_defects P o white oi oj ij si sj saddle
  have low := face_root_support_lower P o white oi oj ij si sj
  rw [none,Finset.card_empty] at low
  have noHoles : faceHoles P o C = 0 := by
    by_contra nz
    have one : faceHoles P o C = 1 := by omega
    have small : (TriangleRoot.support P o).card < G.faces.length := by omega
    have rootOnly (v : Fin n) (peak : FaceCenterPeak P o v) : v = o := by
      by_contra ne
      exact (not_le_of_gt small) (face_root_support_with_extra P o white ne
        (triangle_peak_index P o white ne peak.1 peak.2) none)
    obtain ⟨p,t,pt,path,other⟩ := triangular_saddle_paths P o white oi oj ij si sj saddle rootOnly
    let col := classColor (G := G) A B
    have proper := classColor_proper part ac bc cc
    obtain ⟨fp,cp⟩ := path.endpoint P o col proper
    obtain ⟨ft,ct⟩ := other.endpoint P o col proper
    have cq : col q = 2 := class_two_of_mem part q inC
    have pm := of_class_two part p (cp.symm.trans cq)
    have tm := of_class_two part t (ct.symm.trans cq)
    let holes := C.filter (fun l => faceValue P o l == 0)
    have hlen : holes.length = 1 := by simpa [holes,faceHoles,List.countP_eq_length_filter] using one
    obtain ⟨l,hl⟩ := List.length_eq_one_iff.mp hlen
    have ph : p.val ∈ holes := by simp [holes,pm,(flat_value P o white p).mp fp]
    have th : t.val ∈ holes := by simp [holes,tm,(flat_value P o white t).mp ft]
    have pl : p.val = l := by simpa [hl] using ph
    have tl : t.val = l := by simpa [hl] using th
    exact pt (Subtype.ext (pl.trans tl.symm))
  have ha : faceHoles P o A = 0 := by omega
  have hb : faceHoles P o B = 0 := by omega
  have hz {X : List (List (Fin n))} {g : Face G} (mem : g.val ∈ X) (z : faceHoles P o X = 0)
      (flat : flatFace P o g) : False := by
    have hit : 0 < faceHoles P o X :=
      List.countP_pos_iff.mpr ⟨g.val,mem,by simp [(flat_value P o white g).mp flat]⟩
    omega
  have covered (g : Face G) : ∃ e ∈ TriangleRoot.support P o, g ∈ sides e := by
    have d : faceDegree P o g ≠ 0 := by
      intro zero
      have flat := (degree_zero_iff P o white g).mp zero
      have mem := part.mem_iff.mpr (List.mem_toFinset.mp g.property)
      rcases List.mem_append.mp mem with ab'|gc
      · rcases List.mem_append.mp ab' with ga|gb
        · exact hz ga ha flat
        · exact hz gb hb flat
      · exact hz gc noHoles flat
    obtain ⟨e,m⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero d)
    exact ⟨e,(Finset.mem_filter.mp m).1,(Finset.mem_filter.mp m).2⟩
  have target : (TriangleRoot.support P o).card = 2*A.length+B.length := by omega
  rcases feasible_of_covered_triangle P o white oi oj ij si sj covered with done|seam
  · exact target ▸ done
  · have lb := forcing_budget_lower part ac bc cc seam
    omega

#print axioms adjacent_fan_in_small_class
#print axioms adjacent_saddle_in_small_class
#print axioms adjacent_integer_saddle
end HeZhang.FacialMap.Sphere.Branch330
