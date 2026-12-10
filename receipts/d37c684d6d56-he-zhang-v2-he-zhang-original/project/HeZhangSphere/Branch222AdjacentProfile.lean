import HeZhangSphere.Branch222Adjacent
import HeZhangSphere.Branch411TriangleBudget

namespace HeZhang.FacialMap.Sphere.Branch222
open TriangleRoot Branch411 Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (o : Fin n)

private theorem face_values {i j : Face G} (white : P.part o = true)
    (oi : o ∈ i.val) (oj : o ∈ j.val) (ij : i ≠ j) (si : i.val.length = 4) (sj : j.val.length = 4)
    (g : Face G) : 0 ≤ faceValue P o g.val ∧ faceValue P o g.val ≤ 2 := by
  have e := degree_signed P o white g
  change (faceDegree P o g : ℤ) = 2*faceValue P o g.val at e
  have b := face_degree_at_most_four P o white oi oj ij si sj g
  omega

private theorem value_tally
    (lim : ∀ g : Face G, 0 ≤ faceValue P o g.val ∧ faceValue P o g.val ≤ 2)
    (X : List (List (Fin n))) (cov : CoversOnce X) (inside : ∀ l ∈ X, l ∈ G.faces) :
    ((List.finRange n).map (faceSigned P o)).sum + faceHoles P o X =
      X.length + (X.countP (fun l => faceValue P o l == 2) : ℤ) := by
  have distribute (ls : List (List (Fin n))) :
      (ls.map (faceValue P o)).sum = (ls.flatten.map (faceSigned P o)).sum := by
    induction ls with
    | nil => rfl
    | cons f ls ih => simp [faceValue] at ih ⊢; exact ih
  have mass := (distribute X).trans ((cov.map _).sum_eq)
  rw [←mass]
  clear cov mass
  induction X with
  | nil => simp [faceHoles]
  | cons l rest ih =>
    let g : Face G := ⟨l,List.mem_toFinset.mpr (inside l (by simp))⟩
    have h := lim g
    have tail := ih (fun x m => inside x (by simp [m]))
    change 0 ≤ faceValue P o l ∧ faceValue P o l ≤ 2 at h
    have cases' : faceValue P o l = 0 ∨ faceValue P o l = 1 ∨ faceValue P o l = 2 := by omega
    rcases cases' with e|e|e <;> simp [faceHoles,List.countP_cons,e] at tail ⊢ <;> omega

variable {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
variable (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
variable (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
include part ac bc cc qa qb qc

/-- The triangular-root budget closes the regular adjacent-square case.
The remaining case has a unique overfull hexagon and one vacancy of the
same color, with the target edge count before any shift. -/
theorem adjacent_exact_profile (white : P.part o = true) {i j : Face G}
    (oi : o ∈ i.val) (oj : o ∈ j.val) (ij : i ≠ j) (si : i.val.length = 4) (sj : j.val.length = 4) :
    cfSize G (2*A.length+B.length) ∨
    ∃ q p : Face G, q ≠ p ∧ q.val.length = 6 ∧
      classColor A B q = classColor A B p ∧
      (TriangleRoot.support P o).card = 2*A.length+B.length ∧
      ∀ g : Face G, faceValue P o g.val = 1 + (if g = q then 1 else 0) - (if g = p then 1 else 0) := by
  classical
  have sizes := balanced_sizes part ac bc cc qa qb qc
  let mass := ((List.finRange n).map (faceSigned P o)).sum
  let over (X : List (List (Fin n))) := X.countP (fun l => faceValue P o l == 2)
  let holes (X : List (List (Fin n))) := faceHoles P o X
  have lim := face_values P o white oi oj ij si sj
  have tally (X : List (List (Fin n))) (cv : CoversOnce X) (inside : ∀ g ∈ X, g ∈ G.faces) :
      mass + (holes X : ℤ) = (X.length : ℤ) + (over X : ℤ) := value_tally P o lim X cv inside
  have actualA (l) (h : l ∈ A) := part.mem_iff.mp (show l ∈ A ++ B ++ C by simp [h])
  have actualB (l) (h : l ∈ B) := part.mem_iff.mp (show l ∈ A ++ B ++ C by simp [h])
  have actualC (l) (h : l ∈ C) := part.mem_iff.mp (show l ∈ A ++ B ++ C by simp [h])
  have ta := tally A ac actualA
  have tb := tally B bc actualB
  have tc := tally C cc actualC
  have supports : ((TriangleRoot.support P o).card : ℤ) = 3*mass := by
    have e (g : Face G) := degree_signed P o white g
    have total := congrArg (fun F : Face G → ℤ => ∑ g, F g) (funext e)
    dsimp only at total
    have degrees : (∑ g : Face G, (faceDegree P o g : ℤ)) = 2*(TriangleRoot.support P o).card := by
      exact_mod_cast count_degrees P o
    change (∑ g : Face G, (faceDegree P o g : ℤ)) = ∑ g : Face G, 2*faceValue P o g.val at total
    rw [degrees,←Finset.mul_sum] at total
    have asFaces : (∑ g : Face G, faceValue P o g.val) = (G.faces.map (faceValue P o)).sum := by
      rw [Finset.sum_coe_sort _ (faceValue P o),List.sum_toFinset _ (faces_nodup G)]
    have sum (X : List (List (Fin n))) (cv : CoversOnce X) :
        (X.map (faceValue P o)).sum = mass := by
      have flatten (ls : List (List (Fin n))) :
          (ls.map (faceValue P o)).sum = (ls.flatten.map (faceSigned P o)).sum := by
        induction ls with
        | nil => rfl
        | cons l ls ih => simp [faceValue] at ih ⊢; exact ih
      exact (flatten X).trans ((cv.map _).sum_eq)
    rw [asFaces,←(part.map (faceValue P o)).sum_eq,List.map_append,List.map_append,List.sum_append,List.sum_append,
      sum A ac,sum B bc,sum C cc] at total
    omega
  have lb := face_root_support_lower P o white oi oj ij si sj
  have defects := one_face_defect P o white oi oj ij si sj
  have holeSum : holes G.faces = holes A + holes B + holes C := by
    unfold holes faceHoles
    rw [←List.Perm.countP_eq _ part,List.countP_append,List.countP_append]
  have overSum : over G.faces = over A + over B + over C := by
    unfold over
    rw [←List.Perm.countP_eq _ part,List.countP_append,List.countP_append]
  have qDegree {g : Face G} : faceValue P o g.val = 2 ↔ 2 < faceDegree P o g := by
    have e := degree_signed P o white g
    change (faceDegree P o g : ℤ) = 2*faceValue P o g.val at e
    obtain ⟨_,cap⟩ := lim g
    omega
  have overCount : over G.faces ≤ 1 := by
    let L := G.faces.filter (fun l => faceValue P o l == 2)
    have only (a b : List (Fin n)) (la : a ∈ L) (lb : b ∈ L) : a = b := by
      obtain ⟨ma,da⟩ := List.mem_filter.mp la
      obtain ⟨mb,db⟩ := List.mem_filter.mp lb
      let u : Face G := ⟨a,List.mem_toFinset.mpr ma⟩
      let v : Face G := ⟨b,List.mem_toFinset.mpr mb⟩
      have u' : 2 < faceDegree P o u := qDegree.mp (by simpa [u] using da)
      have v' : 2 < faceDegree P o v := qDegree.mp (by simpa [v] using db)
      exact congrArg Subtype.val (only_one_face_saddle P o white oi oj ij si sj u' v')
    have nd := (faces_nodup G).filter (fun l => faceValue P o l == 2)
    have small : L.toFinset.card ≤ 1 := Finset.card_le_one.mpr (fun a ha b hb =>
      only a b (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb))
    rw [List.toFinset_card_of_nodup nd] at small
    simpa [over,List.countP_eq_length_filter,L] using small
  have bal : mass = (A.length : ℤ) := by omega
  have target : (TriangleRoot.support P o).card = 2*A.length+B.length := by omega
  by_cases existsSaddle : ∃ q : Face G, 2 < faceDegree P o q
  · obtain ⟨q,qd⟩ := existsSaddle
    have qp : over G.faces = 1 := by
      have pos : 0 < over G.faces := List.countP_pos_iff.mpr
        ⟨q.val,List.mem_toFinset.mp q.property,by simp [qDegree.mpr qd]⟩
      omega
    have totalOne : holes G.faces = 1 := by omega
    have findHole (X : List (List (Fin n))) (inside : ∀ l ∈ X, l ∈ G.faces)
        (qIn : q.val ∈ X) (massX : mass + (holes X : ℤ) = (X.length : ℤ) + (over X : ℤ))
        (lenX : X.length = A.length) :
        ∃ p : Face G, p.val ∈ X ∧ faceValue P o p.val = 0 := by
      have pos : 0 < over X := List.countP_pos_iff.mpr ⟨q.val,qIn,by simp [qDegree.mpr qd]⟩
      obtain ⟨l,mem,val⟩ := List.countP_pos_iff.mp (show 0 < holes X by omega)
      exact ⟨⟨l,List.mem_toFinset.mpr (inside l mem)⟩,mem,by simpa using val⟩
    let c := Branch600.classColor (G := G) A B
    have witness : ∃ p : Face G, faceValue P o p.val = 0 ∧ c q = c p := by
      obtain ⟨abnd,_,sep⟩ := List.pairwise_append.mp (part.nodup_iff.mpr (faces_nodup G))
      have exclusive {l} (ha : l ∈ A) (hb : l ∈ B) := (List.pairwise_append.mp abnd).2.2 l ha l hb rfl
      rcases (show q.val ∈ A ∨ q.val ∈ B ∨ q.val ∈ C by
        simpa [or_assoc] using part.mem_iff.mpr (List.mem_toFinset.mp q.property)) with ha|hb|hc
      · obtain ⟨p,pa,ph⟩ := findHole A actualA ha ta rfl
        exact ⟨p,ph,by simp [c,Branch600.classColor,ha,pa]⟩
      · obtain ⟨p,pb,ph⟩ := findHole B actualB hb tb sizes.1.symm
        exact ⟨p,ph,by simp [c,Branch600.classColor,hb,pb,show q.val ∉ A from fun a => exclusive a hb,
          show p.val ∉ A from fun a => exclusive a pb]⟩
      · obtain ⟨p,pc,ph⟩ := findHole C actualC hc tc (sizes.1.trans sizes.2.1).symm
        have naf {a : Face G} (h : a.val ∈ C) : a.val ∉ A := fun m => sep _ (List.mem_append_left _ m) _ h rfl
        have nbf {a : Face G} (h : a.val ∈ C) : a.val ∉ B := fun m => sep _ (List.mem_append_right _ m) _ h rfl
        exact ⟨p,ph,by simp [c,Branch600.classColor,naf hc,naf pc,nbf hc,nbf pc]⟩
    obtain ⟨p,p0,col⟩ := witness
    have qValue := qDegree.mpr qd
    have tooth : q ≠ p := fun eq => (by omega : faceValue P o q.val ≠ 0) (eq.symm ▸ p0)
    have hex := (face_saddle_geometry P o white oi oj ij si sj qd).1
    have uniqueVacancy {g : Face G} (z : faceValue P o g.val = 0) : g = p := by
      have size : (G.faces.filter (fun l => faceValue P o l == 0)).length = 1 := by
        simpa [holes,faceHoles,List.countP_eq_length_filter] using totalOne
      obtain ⟨l,eq⟩ := List.length_eq_one_iff.mp size
      have vals {u : Face G} (uv : faceValue P o u.val = 0) : u.val = l := by
        have mem : u.val ∈ G.faces.filter (fun l => faceValue P o l == 0) := by
          simp [List.mem_toFinset.mp u.property,uv]
        simpa [eq] using mem
      exact Subtype.ext ((vals z).trans (vals p0).symm)
    right
    refine ⟨q,p,tooth,hex,col,target,?_⟩
    intro g
    by_cases gq : g = q
    · subst g; simp [qDegree.mpr qd,tooth]
    by_cases gp : g = p
    · subst g; simp [p0,tooth.symm]
    have above : faceValue P o g.val ≠ 0 := fun z => gp (uniqueVacancy z)
    have below : faceValue P o g.val ≠ 2 := fun h =>
      gq (only_one_face_saddle P o white oi oj ij si sj (qDegree.mp h) qd)
    obtain ⟨lo,hi⟩ := lim g
    simp only [if_neg gq,if_neg gp]
    omega
  · rcases adjacent_alternative P o part ac bc cc qa qb qc white oi oj ij si sj with done|over'|⟨⟨a,aa,flatA⟩,_,_⟩
    · exact Or.inl done
    · obtain ⟨g,hit⟩ := over'
      exact False.elim (existsSaddle ⟨g,by omega⟩)
    have zero : over G.faces = 0 := List.countP_eq_zero.mpr (by
      intro l ml val
      let q : Face G := ⟨l,List.mem_toFinset.mpr ml⟩
      exact existsSaddle ⟨q,qDegree.mp (by simpa [q] using val)⟩)
    have actual := (flat_value P o white a).mp flatA
    have pos : 0 < holes A := List.countP_pos_iff.mpr ⟨a.val,aa,by simp [actual]⟩
    omega

#print axioms adjacent_exact_profile
end HeZhang.FacialMap.Sphere.Branch222
