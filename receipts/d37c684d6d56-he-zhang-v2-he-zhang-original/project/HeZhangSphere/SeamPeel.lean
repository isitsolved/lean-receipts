import HeZhangSphere.SeamCollar

namespace HeZhang.FacialMap.Sphere.Seam
variable {n : Nat} {G : Map n} {R : Fin n → Bool}

private theorem next_inj (t : ∀ d : Gate G R, Strip d) : Function.Injective (fun d => (t d).next) := by
  have face (d : Gate G R) : faceOf G (reverseDart G (t d).next.val) = f d := by
    apply (faceOf_eq G).mpr
    exact (t d).back
  intro d e eq
  change (t d).next = (t e).next at eq
  have fe := (face d).symm.trans ((congrArg (fun u : Gate G R => faceOf G (reverseDart G u.val)) eq).trans (face e))
  exact (t e).sole_exit d (fe ▸ (faceOf_eq G (d := d.val)).mp rfl)

noncomputable def rotation (t : ∀ d : Gate G R, Strip d) : Gate G R ≃ Gate G R :=
  Equiv.ofBijective (fun d => (t d).next) ⟨next_inj t,Finite.surjective_of_injective (next_inj t)⟩

private theorem exhaust {u i j k : Fin n} (hi : i ∈ G.neighbors u) (hj : j ∈ G.neighbors u)
    (hk : k ∈ G.neighbors u) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    {z} (hz : z ∈ G.neighbors u) : z = i ∨ z = j ∨ z = k := by
  by_contra! no
  have nd : [z,i,j,k].Nodup := by simp [List.nodup_cons,no,ij,ik,jk]
  have le := packing_length _ (G.neighbors u) nd (by simpa using And.intro hz (And.intro hi (And.intro hj hk)))
  simp [G.cubic] at le

private theorem third {u i j : Fin n} (hi : i ∈ G.neighbors u) (hj : j ∈ G.neighbors u) :
    ∃ w ∈ G.neighbors u, w ≠ i ∧ w ≠ j := by
  by_contra! no
  have le := packing_length (G.neighbors u) [i,j] (G.simple u).1 (fun z hz => by
    by_cases h : z = i
    · simp [h]
    · simp [no z hz h])
  simp [G.cubic] at le

variable (P : Bipartition G) (three : boundaryLength (G := G) R = 3) (big : largeShore R)
variable (t : ∀ d : Gate G R, Strip d)
private theorem next_prev (d : Gate G R) : (t ((rotation t).symm d)).next = d :=
  (rotation t).apply_symm_apply d

include three in
theorem port_neighbors (d : Gate G R) {z : Fin n} (h : z ∈ G.neighbors (x d)) :
    z = y d ∨ z = (t d).inner ∨ z = (t ((rotation t).symm d)).inner := by
  let p := (rotation t).symm d
  have ne := (t p).moved
  have pd : (t p).next = d := next_prev t d
  have old : (t p).inner ∈ G.neighbors (x d) := pd ▸ (t p).adjacent_inner.2
  apply exhaust (adjacent G d.val) (t d).adjacent_inner.1 old _ _ _ h
  · intro e; change y d = _ at e; have a := y_out d; rw [e,(t d).inside] at a; contradiction
  · intro e; change y d = _ at e; have a := y_out d; rw [e,(t p).inside] at a; contradiction
  · intro e; exact ne (pd.trans (strip_inner_injective three t e))

noncomputable def deepNeighbor (d : Gate G R) : Fin n :=
  (third (G.symmetric _ _ (t d).adjacent_inner.1) (G.symmetric _ _ (t d).adjacent_inner.2)).choose

theorem deep_data (d : Gate G R) :
    deepNeighbor t d ∈ G.neighbors (t d).inner ∧ deepNeighbor t d ≠ x d ∧
      deepNeighbor t d ≠ x (t d).next :=
  (third (G.symmetric _ _ (t d).adjacent_inner.1) (G.symmetric _ _ (t d).adjacent_inner.2)).choose_spec

include P three big in
theorem inner_neighbors (d : Gate G R) {z : Fin n} (h : z ∈ G.neighbors (t d).inner) :
    z = x d ∨ z = x (t d).next ∨ z = deepNeighbor t d := by
  have a := (t d).adjacent_inner
  have b := deep_data t d
  exact exhaust (G.symmetric _ _ a.1) (G.symmetric _ _ a.2) b.1
    (fun e => (t d).moved ((x_injective P three big e).symm)) (Ne.symm b.2.1) (Ne.symm b.2.2) h

noncomputable def deepShore (v : Fin n) : Bool := by
  classical exact decide (R v = true ∧ (∀ d : Gate G R, v ≠ x d) ∧ (∀ d : Gate G R, v ≠ (t d).inner))

include P three big in
theorem deepNeighbor_mem (d : Gate G R) : deepShore t (deepNeighbor t d) = true := by
  classical
  have D := deep_data t d
  obtain ⟨c,col⟩ := three_crossings_part P R three
  have portCol (e : Gate G R) : P.part (x e) = c := col e.val e.property
  have innerCol (e : Gate G R) : P.part (t e).inner = !c := by
    rw [P.cross _ _ (t e).adjacent_inner.1,portCol]
  have dc : P.part (deepNeighbor t d) = c := by rw [P.cross _ _ D.1,innerCol,Bool.not_not]
  apply decide_eq_true
  refine ⟨?_,?_,?_⟩
  · cases h : R (deepNeighbor t d) with
    | true => rfl
    | false =>
      let u : Gate G R := ⟨dartOf G D.1,mem_crossings.mpr ⟨(t d).inside,h⟩⟩
      have contradicts : c = !c := (portCol u).symm.trans (innerCol d)
      cases c <;> contradiction
  · intro e eq
    have a : (t d).inner ∈ G.neighbors (x e) := eq ▸ G.symmetric _ _ D.1
    rcases port_neighbors three t e a with ext|i|p
    · have h := (t d).inside; rw [ext,y_out e] at h; contradiction
    · exact D.2.1 (eq.trans (congrArg x (strip_inner_injective three t i).symm))
    · have de := strip_inner_injective three t p
      have nxt : (t d).next = e := de ▸ next_prev t e
      exact D.2.2 (eq.trans (congrArg x nxt.symm))
  · intro e eq
    have h := dc.symm.trans ((congrArg P.part eq).trans (innerCol e))
    cases c <;> contradiction

private theorem deep_not_port (d : Gate G R) : deepShore t (x d) = false := by
  apply decide_eq_false; intro h; exact h.2.1 d rfl
private theorem deep_not_inner (d : Gate G R) : deepShore t (t d).inner = false := by
  apply decide_eq_false; intro h; exact h.2.2 d rfl

include P three big in
/-- Peeling six vertices of the hexagonal collar exposes three actual edges.
The deeper shore is nonempty and strictly smaller than the old one. -/
theorem peel_three :
    boundaryLength (G := G) (deepShore t) = 3 ∧
    (∃ z, deepShore t z = true) ∧
    (Finset.univ.filter (fun z : Fin n => deepShore t z = true)).card < (Finset.univ.filter (fun z : Fin n => R z = true)).card := by
  classical
  let edge (d : Gate G R) := dartOf G (G.symmetric _ _ (deep_data t d).1)
  have inj : Function.Injective edge := fun d e eq => strip_inner_injective three t
    (congrArg (fun u : Dart G => u.val.2) eq)
  have hi := deepNeighbor_mem P three big t
  have eq : Finset.univ.image edge = crossings (G := G) (deepShore t) := by
    ext u
    simp only [Finset.mem_image,Finset.mem_univ,true_and,mem_crossings]
    constructor
    · rintro ⟨d,rfl⟩; exact ⟨hi d,deep_not_inner t d⟩
    · rintro ⟨hv,notw⟩
      obtain ⟨rv,notp,noti⟩ := of_decide_eq_true hv
      have rw' : R u.val.2 = true := by
        cases h : R u.val.2 with
        | true => rfl
        | false => exact False.elim (notp ⟨u,mem_crossings.mpr ⟨rv,h⟩⟩ rfl)
      have np : ∀ d : Gate G R, u.val.2 ≠ x d := by
        intro d h
        have a := G.symmetric _ _ (adjacent G u)
        rw [h] at a
        rcases port_neighbors three t d a with ex|i|j
        · rw [ex,y_out d] at rv; contradiction
        · exact noti _ i
        · exact noti _ j
      have inside : ∃ d : Gate G R, u.val.2 = (t d).inner := by
        by_contra no
        have m : deepShore t u.val.2 = true := decide_eq_true ⟨rw',np,fun d eq => no ⟨d,eq⟩⟩
        simp [notw] at m
      obtain ⟨d,hd⟩ := inside
      have a := G.symmetric _ _ (adjacent G u)
      rw [hd] at a
      rcases inner_neighbors P three big t d a with z|z|z
      · exact False.elim (notp _ z)
      · exact False.elim (notp _ z)
      · exact ⟨d,Subtype.ext (Prod.ext z.symm hd.symm)⟩
  have card : Fintype.card (Gate G R) = 3 := (Fintype.card_coe _).trans three
  obtain ⟨d⟩ : Nonempty (Gate G R) := Fintype.card_pos_iff.mp (by omega)
  refine ⟨?_,⟨_,hi d⟩,Finset.card_lt_card ?_⟩
  · change (crossings (G := G) (deepShore t)).card = 3
    rw [← eq,Finset.card_image_of_injective _ inj,Finset.card_univ,card]
  · apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(of_decide_eq_true (Finset.mem_filter.mp hz).2).1⟩,?_⟩
    intro e
    have m : x d ∈ Finset.univ.filter (fun z : Fin n => R z = true) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,x_in d⟩
    rw [← e] at m
    have h := (Finset.mem_filter.mp m).2
    simp [deep_not_port] at h

end HeZhang.FacialMap.Sphere.Seam
#print axioms HeZhang.FacialMap.Sphere.Seam.peel_three
