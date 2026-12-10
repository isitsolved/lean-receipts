import HeZhangSphere.SeamPeel

namespace HeZhang.FacialMap.Sphere.Seam
variable {n : Nat} {G : Map n} {R : Fin n → Bool}

def vertices (R : Fin n → Bool) := Finset.univ.filter (fun v : Fin n => R v = true)

theorem peel_card (P : Bipartition G) (three : boundaryLength (G := G) R = 3)
    (big : largeShore R) (t : ∀ d : Gate G R, Strip d) :
    (vertices R).card = (vertices (deepShore t)).card + 6 := by
  classical
  let X := Finset.univ.image (x (G := G) (R := R))
  let Z := Finset.univ.image (fun d : Gate G R => (t d).inner)
  have xc : X.card = 3 := by
    rw [show X.card = Fintype.card (Gate G R) from (Finset.card_image_of_injective _
      (x_injective P three big)).trans Finset.card_univ]
    exact (Fintype.card_coe _).trans three
  have zc : Z.card = 3 := by
    rw [show Z.card = Fintype.card (Gate G R) from (Finset.card_image_of_injective _
      (strip_inner_injective three t)).trans Finset.card_univ]
    exact (Fintype.card_coe _).trans three
  have sep : Disjoint X Z := by
    apply Finset.disjoint_left.mpr
    rintro v a b
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp a
    obtain ⟨j,_,e⟩ := Finset.mem_image.mp b
    obtain ⟨c,pc⟩ := three_crossings_part P R three
    have eq : P.part (x i) = !P.part (x j) := e ▸ P.cross _ _ (t j).adjacent_inner.1
    have ci : P.part (x i) = c := pc i.val i.property
    have cj : P.part (x j) = c := pc j.val j.property
    rw [ci,cj] at eq; cases c <;> contradiction
  have outer {v} (hv : v ∈ X ∪ Z) : R v = true ∧ deepShore t v = false := by
    rcases Finset.mem_union.mp hv with p|p <;> obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp p
    · exact ⟨x_in d,decide_eq_false (fun h => h.2.1 d rfl)⟩
    · exact ⟨(t d).inside,decide_eq_false (fun h => h.2.2 d rfl)⟩
  have apart : Disjoint (vertices (deepShore t)) (X ∪ Z) := Finset.disjoint_left.mpr (fun _ h j =>
    Bool.noConfusion ((Finset.mem_filter.mp h).2.symm.trans (outer j).2))
  have eq : vertices R = vertices (deepShore t) ∪ (X ∪ Z) := by
    ext v
    simp only [vertices,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union]
    constructor
    · intro h
      by_cases xp : v ∈ X
      · exact Or.inr (Or.inl xp)
      by_cases zp : v ∈ Z
      · exact Or.inr (Or.inr zp)
      exact Or.inl (decide_eq_true ⟨h,fun d e => xp (Finset.mem_image.mpr ⟨d,Finset.mem_univ _,e.symm⟩),
        fun d e => zp (Finset.mem_image.mpr ⟨d,Finset.mem_univ _,e.symm⟩)⟩)
    · rintro (h|h)
      · exact (of_decide_eq_true h).1
      · exact (outer (Finset.mem_union.mpr h)).1
  rw [eq,Finset.card_union_of_disjoint apart,Finset.card_union_of_disjoint sep,xc,zc]

theorem unordered_eq {a b c d : Fin n} (eq : edge a b = edge c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  unfold edge at eq
  split at eq <;> split at eq <;> obtain ⟨h,j⟩ := Prod.mk.inj eq <;> tauto

noncomputable def gateEdges (G : Map n) (R : Fin n → Bool) : Finset (Edge G) :=
  Finset.univ.image (fun d : Gate G R => undirected d.val)

theorem gateEdges_card_eq (R : Fin n → Bool) : (gateEdges G R).card = boundaryLength (G := G) R := by
  classical
  have inj : Function.Injective (fun d : Gate G R => undirected d.val) := by
    intro a b eq
    have p := congrArg (fun e : Edge G => e.val.val) eq
    simp only [edge_pair] at p
    change edge (x a) (y a) = edge (x b) (y b) at p
    rcases unordered_eq p with h|⟨e,_⟩
    · exact Subtype.ext (Subtype.ext (Prod.ext h.1 h.2))
    · have z := x_in a
      rw [e,y_out b] at z; contradiction
  rw [gateEdges,Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_coe]
  rfl

theorem gateEdges_card (three : boundaryLength (G := G) R = 3) : (gateEdges G R).card = 3 :=
  (gateEdges_card_eq R).trans three

theorem gateEdges_iff (e : Edge G) : e ∈ gateEdges G R ↔ R (src G e) ≠ R (dst G e) := by
  constructor
  · intro he
    obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp he
    change R (undirected d.val).val.val.1 ≠ R (undirected d.val).val.val.2
    rw [edge_pair]
    change R (edge (x d) (y d)).1 ≠ R (edge (x d) (y d)).2
    unfold edge; split <;> simp [x_in,y_out]
  · intro diff
    cases a : R (src G e) <;> cases b : R (dst G e) <;> try exact False.elim (diff (a.trans b.symm))
    · let d : Gate G R := ⟨reverseDart G e.val,mem_crossings.mpr ⟨b,a⟩⟩
      exact Finset.mem_image.mpr ⟨d,Finset.mem_univ _,by
        apply Subtype.ext; apply Subtype.ext; rw [edge_pair]
        change edge (dst G e) (src G e) = (src G e,dst G e)
        exact if_neg (not_le_of_gt e.property)⟩
    · let d : Gate G R := ⟨e.val,mem_crossings.mpr ⟨a,b⟩⟩
      exact Finset.mem_image.mpr ⟨d,Finset.mem_univ _,by
        apply Subtype.ext; apply Subtype.ext; rw [edge_pair]
        change edge (src G e) (dst G e) = (src G e,dst G e)
        exact if_pos (le_of_lt e.property)⟩

end HeZhang.FacialMap.Sphere.Seam
#print axioms HeZhang.FacialMap.Sphere.Seam.peel_card
#print axioms HeZhang.FacialMap.Sphere.Seam.gateEdges_card
