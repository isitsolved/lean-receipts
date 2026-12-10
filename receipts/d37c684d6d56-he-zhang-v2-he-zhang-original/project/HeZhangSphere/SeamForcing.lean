import HeZhangSphere.SeamCap
import HeZhangSphere.SeamPropagation

namespace HeZhang.FacialMap.Sphere.Seam
variable {n : Nat} {G : Map n} {R : Fin n → Bool}

def respects (U : Finset (Edge G)) (M N : Perfect G) :=
  ∀ v, undirected (dartOf G (M.adjacent v)) ∈ U → M.mate v = N.mate v

private theorem respects_mono {U V : Finset (Edge G)} {M N} (h : respects V M N) (sub : U ⊆ V) :
    respects U M N := fun v he => h v (sub he)

private theorem respects_gates {M N : Perfect G} (h : respects (gateEdges G R) M N) (d : Gate G R)
    (used : M.mate (x d) = y d) : N.mate (x d) = y d := by
  have eq : dartOf G (M.adjacent (x d)) = d.val := Subtype.ext (Prod.ext rfl used)
  exact (h _ (eq ▸ Finset.mem_image.mpr ⟨d,Finset.mem_univ _,rfl⟩)).symm.trans used

private theorem gate_touches {e : Edge G} (h : e ∈ gateEdges G R) :
    R (src G e) = true ∨ R (dst G e) = true := by
  have ne := (gateEdges_iff e).mp h
  cases a : R (src G e) <;> cases b : R (dst G e) <;> simp_all

private theorem gate_avoids_deep (t : ∀ d : Gate G R, Strip d) {e : Edge G} (h : e ∈ gateEdges G R) :
    deepShore t (src G e) = false ∧ deepShore t (dst G e) = false := by
  obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp h
  have nx : deepShore t (x d) = false := decide_eq_false (fun h => h.2.1 d rfl)
  have ny : deepShore t (y d) = false := decide_eq_false (fun h => Bool.noConfusion (h.1.symm.trans (y_out d)))
  unfold src dst
  rw [edge_pair]
  change deepShore t (edge (x d) (y d)).1 = false ∧ deepShore t (edge (x d) (y d)).2 = false
  unfold edge; split <;> simp [nx,ny]

/-- Starting at a three-edge cut with a nonsingleton exterior, recursively
choose its three edges and one copy of every deeper three-edge cut. -/
theorem shore_from_collar (P : Bipartition G) (R : Fin n → Bool)
    (three : boundaryLength (G := G) R = 3) (outside : largeShore (fun x => !R x) ∨ squareCap G R) :
    ∃ U : Finset (Edge G), gateEdges G R ⊆ U ∧
      (∀ e ∈ U, R (src G e) = true ∨ R (dst G e) = true) ∧
      2*U.card = (vertices R).card+5 ∧
      ∀ M N : Perfect G, respects U M N → ∀ v, R v = true → M.mate v = N.mate v := by
  classical
  by_cases big : largeShore R
  · let t : ∀ d : Gate G R, Strip d := fun d => if h : largeShore (fun x => !R x) then
        strip P three big h d else capStrip (outside.resolve_left h) d
    let D := deepShore t
    obtain ⟨three',_,lt⟩ := peel_three P three big t
    have outside' : largeShore (fun x => !D x) := by
      obtain ⟨u,hu⟩ : (crossings (G := G) R).Nonempty := Finset.card_pos.mp (by change 0 < boundaryLength (G := G) R; omega)
      let d : Gate G R := ⟨u,hu⟩
      have nx : D (x d) = false := decide_eq_false (fun h => h.2.1 d rfl)
      have ny : D (y d) = false := decide_eq_false (fun h => Bool.noConfusion (h.1.symm.trans (y_out d)))
      exact ⟨x d,y d,by simp [nx],by simp [ny],unequal G u⟩
    obtain ⟨V,_,touch,size,force⟩ := shore_from_collar P D three' (Or.inl outside')
    have dis : Disjoint (gateEdges G R) V := Finset.disjoint_left.mpr (fun e hg hv => by
      obtain ⟨a,b⟩ := gate_avoids_deep t hg
      rcases touch e hv with h|h <;> simp [D,a,b] at h)
    refine ⟨gateEdges G R ∪ V,Finset.subset_union_left,?_,?_,?_⟩
    · intro e he
      rcases Finset.mem_union.mp he with hg|hv
      · exact gate_touches hg
      · exact (touch e hv).imp (fun h => (of_decide_eq_true h).1) (fun h => (of_decide_eq_true h).1)
    · rw [Finset.card_union_of_disjoint dis,gateEdges_card three,peel_card P three big t]
      change 2*V.card = (vertices (deepShore t)).card+5 at size
      omega
    · intro M N agree
      exact extend_agreement P three big t (respects_gates (respects_mono agree Finset.subset_union_left))
        (force M N (respects_mono agree Finset.subset_union_right))
  · have pos : (crossings (G := G) R).Nonempty := Finset.card_pos.mp (by change 0 < boundaryLength (G := G) R; omega)
    obtain ⟨d,hd⟩ := pos
    have rx := (mem_crossings.mp hd).1
    have one {v} (h : R v = true) : v = d.val.1 := by_contra (fun ne => big ⟨v,_,h,rx,ne⟩)
    have vs : vertices R = {d.val.1} := by
      ext v
      simp only [vertices,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
      exact ⟨one,fun h => h ▸ rx⟩
    refine ⟨gateEdges G R,Finset.Subset.rfl,fun _ => gate_touches,by rw [gateEdges_card three,vs]; simp,?_⟩
    intro M N agree v hv
    have out : R (M.mate v) = false := by
      cases h : R (M.mate v) with
      | false => rfl
      | true =>
        have eq := (one h).trans (one hv).symm
        exact False.elim ((G.simple v).2 (by simpa [eq] using M.adjacent v))
    let g : Gate G R := ⟨dartOf G (M.adjacent v),mem_crossings.mpr ⟨hv,out⟩⟩
    exact agree v (Finset.mem_image.mpr ⟨g,Finset.mem_univ _,rfl⟩)
termination_by (vertices R).card
decreasing_by exact lt

theorem shore_construction (P : Bipartition G) (R : Fin n → Bool)
    (three : boundaryLength (G := G) R = 3) (outside : largeShore (fun x => !R x)) :
    ∃ U : Finset (Edge G), gateEdges G R ⊆ U ∧
      (∀ e ∈ U, R (src G e) = true ∨ R (dst G e) = true) ∧
      2*U.card = (vertices R).card+5 ∧
      ∀ M N : Perfect G, respects U M N → ∀ v, R v = true → M.mate v = N.mate v :=
  shore_from_collar P R three (Or.inl outside)

/-- Every map with a nontrivial three-edge cut has an original complete
forcing set of size equal to its number of faces. The cap sizes and
matching propagation are computed from the cut, not supplied as fields. -/
theorem complete_of_three_cut (P : Bipartition G) (R : Fin n → Bool)
    (three : boundaryLength (G := G) R = 3) (inside : largeShore R) (outside : largeShore (fun x => !R x)) :
    cfSize G G.faces.length := by
  classical
  let Q (x : Fin n) := !R x
  have opp : largeShore (fun x => !Q x) := by simpa [Q] using inside
  obtain ⟨U,gu,tu,su,fu⟩ := shore_construction P R three outside
  obtain ⟨V,gv,tv,sv,fv⟩ := shore_construction P Q ((reverse_boundary R).trans three) opp
  have gates : gateEdges G Q = gateEdges G R := by ext e; simp [gateEdges_iff,Q]
  have inter : U ∩ V = gateEdges G R := by
    ext e
    constructor
    · intro h
      obtain ⟨a,b⟩ := Finset.mem_inter.mp h
      have t := tu e a
      have q := tv e b
      apply (gateEdges_iff e).mpr
      unfold Q at q
      cases ha : R (src G e) <;> cases hb : R (dst G e) <;> simp_all
    · intro h; exact Finset.mem_inter.mpr ⟨gu h,gv (gates ▸ h)⟩
  have count : (vertices R).card + (vertices Q).card = n := by
    have eq := Finset.filter_card_add_filter_neg_card_eq_card (s := (Finset.univ : Finset (Fin n))) (fun z => R z = true)
    simpa [vertices,Q] using eq
  have eq := Finset.card_union_add_card_inter U V
  rw [inter,gateEdges_card three] at eq
  have sphere := G.sphere
  have darts := dart_count G
  have budget : (U ∪ V).card = G.faces.length := by omega
  let W := U ∪ V
  refine ⟨primalEdges G W,W.nodup_toList.map (fun _ _ h => Subtype.ext (Subtype.ext h)),
    by simpa [primalEdges,W] using budget,?_,?_⟩
  · intro e he
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp he
    exact ⟨a.property,adjacent G a.val⟩
  · intro M N agree v
    have both : respects W M N := by
      intro u mem
      let e := undirected (dartOf G (M.adjacent u))
      have ok : edge u (M.mate u) ∈ primalEdges G W := by
        apply List.mem_map.mpr
        exact ⟨e,by simpa using mem,edge_pair _⟩
      exact (agree u ok).symm
    cases h : R v with
    | true => exact (fu M N (respects_mono both Finset.subset_union_left) v h).symm
    | false => exact (fv M N (respects_mono both Finset.subset_union_right) v (by simp [Q,h])).symm

theorem original_extrema_of_face_budget (feasible : cfSize G G.faces.length) :
    ∃ cf clar fries, leastSize (cfSize G) cf ∧ greatestSize (faceSize G true) clar ∧
      greatestSize (faceSize G false) fries ∧ cf = clar + fries := by
  obtain ⟨a,b,c,part,ac,bc,cc,ab,cb⟩ := ordered_classes G
  have lower := forcing_budget_lower part ac bc cc feasible
  have size := part.length_eq
  simp only [List.length_append] at size
  exact original_extrema_of_construction part ac bc cc ab cb
    ((show G.faces.length = 2*a.length+b.length by omega) ▸ feasible)

theorem original_extrema_of_three_cut (R : Fin n → Bool) (three : boundaryLength (G := G) R = 3)
    (inside : largeShore R) (outside : largeShore (fun x => !R x)) :
    ∃ cf clar fries, leastSize (cfSize G) cf ∧ greatestSize (faceSize G true) clar ∧
      greatestSize (faceSize G false) fries ∧ cf = clar + fries :=
  let ⟨P⟩ := bipartition G
  original_extrema_of_face_budget (complete_of_three_cut P R three inside outside)

end HeZhang.FacialMap.Sphere.Seam
#print axioms HeZhang.FacialMap.Sphere.Seam.shore_construction
#print axioms HeZhang.FacialMap.Sphere.Seam.original_extrema_of_three_cut
