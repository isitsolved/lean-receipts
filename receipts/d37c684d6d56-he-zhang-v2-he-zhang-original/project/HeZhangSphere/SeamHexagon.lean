import HeZhangSphere.FaceRim

namespace HeZhang.FacialMap.Sphere
variable {n : Nat} {G : Map n}

def largeShore (R : Fin n → Bool) := ∃ x y, R x = true ∧ R y = true ∧ x ≠ y

theorem reverse_boundary (R : Fin n → Bool) :
    boundaryLength (G := G) (fun x => !R x) = boundaryLength (G := G) R := by
  let rev : Dart G ≃ Dart G := ⟨reverseDart G,reverseDart G,reverse_reverse G,reverse_reverse G⟩
  have eq : (crossings (G := G) R).map rev.toEmbedding = crossings (G := G) (fun x => !R x) := by
    ext d
    rw [Finset.mem_map_equiv,mem_crossings,mem_crossings]
    change (R d.val.2 = true ∧ R d.val.1 = false) ↔ _
    simp [and_comm]
  change (crossings (G := G) (fun x => !R x)).card = (crossings (G := G) R).card
  rw [← eq,Finset.card_map]

theorem crossing_neighbor_unique (P : Bipartition G) (R : Fin n → Bool)
    (three : boundaryLength (G := G) R = 3) (big : largeShore R)
    {x y z : Fin n} (xy : y ∈ G.neighbors x) (xz : z ∈ G.neighbors x)
    (rx : R x = true) (ry : R y = false) (rz : R z = false) : y = z := by
  obtain full|⟨u,single⟩ := three_ports_or_cap P R three
  · have same : (ports (G := G) R).card = (crossings (G := G) R).card := full.trans three.symm
    have inj := Finset.card_image_iff.mp same
    have e := @inj (dartOf G xy) (mem_crossings.mpr ⟨rx,ry⟩) (dartOf G xz) (mem_crossings.mpr ⟨rx,rz⟩) rfl
    exact congrArg (fun d : Dart G => d.val.2) e
  · obtain ⟨a,b,ha,hb,ne⟩ := big
    exact False.elim (ne (((single a).mp ha).trans ((single b).mp hb).symm))

/-- After turning away from a crossing edge, the next two vertices remain
on its shore: the first by port injectivity and the second by port color. -/
theorem inward_pair (P : Bipartition G) (R : Fin n → Bool)
    (three : boundaryLength (G := G) R = 3) (big : largeShore R)
    {x y z w : Fin n} (xy : y ∈ G.neighbors x) (xz : z ∈ G.neighbors x)
    (zw : w ∈ G.neighbors z) (zy : z ≠ y) (rx : R x = true) (ry : R y = false) :
    R z = true ∧ R w = true := by
  have rz : R z = true := by
    cases h : R z with
    | true => rfl
    | false => exact False.elim (zy (crossing_neighbor_unique P R three big xz xy rx h ry))
  refine ⟨rz,?_⟩
  cases h : R w with
  | true => rfl
  | false =>
    obtain ⟨c,color⟩ := three_crossings_part P R three
    have cx := color (dartOf G xy) (mem_crossings.mpr ⟨rx,ry⟩)
    have cz := color (dartOf G zw) (mem_crossings.mpr ⟨rz,h⟩)
    change P.part x = c at cx
    change P.part z = c at cz
    have e := cz.symm.trans ((P.cross _ _ xz).trans (congrArg Bool.not cx))
    cases c <;> contradiction

/-- Each face meeting a nontrivial three-edge cut is a hexagon. Its two
crossings split its cyclic boundary into two triples, with no further
crossing or hidden vertices on either side. -/
theorem crossing_hexagon (P : Bipartition G) (R : Fin n → Bool)
    (three : boundaryLength (G := G) R = 3) (big : largeShore R) (other : largeShore (fun x => !R x))
    {x y : Fin n} {f : Face G} (fd : (x,y) ∈ darts f.val) (rx : R x = true) (ry : R y = false) :
    ∃ a b c d, [x,y,a,b,c,d].Perm f.val ∧ (darts [x,y,a,b,c,d]).Perm (darts f.val) ∧
      R a = false ∧ R b = false ∧ R c = true ∧ R d = true := by
  have fm := List.mem_toFinset.mp f.property
  obtain ⟨nd,lens⟩ := G.facial _ fm
  obtain ⟨t,p,dp⟩ := start_at_dart (by omega) fd
  have len := p.length_eq
  simp only [List.length_cons] at len
  have simple := p.nodup_iff.mpr nd
  have adj {u v} (h : (u,v) ∈ darts (x::y::t)) : v ∈ G.neighbors u := dart_iff.mpr ⟨f.val,fm,dp.mem_iff.mp h⟩
  have tr := (reverse_boundary (G := G) R).trans three
  have inside {z w} (xz : z ∈ G.neighbors x) (zw : w ∈ G.neighbors z) (zy : z ≠ y) :=
    inward_pair P R three big (dart_iff.mpr ⟨f.val,fm,fd⟩) xz zw zy rx ry
  have outside {z w} (yz : z ∈ G.neighbors y) (zw : w ∈ G.neighbors z) (zx : z ≠ x) :
      R z = false ∧ R w = false := by
    have h := inward_pair P (fun v => !R v) tr other (G.symmetric _ _ (dart_iff.mpr ⟨f.val,fm,fd⟩))
      yz zw zx (by simp [ry]) (by simp [rx])
    simpa using h
  rcases lens with four|six
  · obtain ⟨a,b,rfl⟩ := List.length_eq_two.mp (by omega : t.length = 2)
    have ya := adj (u := y) (v := a) (by simp [darts,List.rotateLeft,List.zip])
    have ab := adj (u := a) (v := b) (by simp [darts,List.rotateLeft,List.zip])
    have bx := adj (u := b) (v := x) (by simp [darts,List.rotateLeft,List.zip])
    simp at simple
    have i := inside (G.symmetric _ _ bx) (G.symmetric _ _ ab) (by tauto)
    have j := outside ya ab (by tauto)
    simp [i.1] at j
  · obtain ⟨a,b,c,d,eq⟩ : ∃ a b c d, t = [a,b,c,d] := by
      cases t with
      | nil => simp at len; omega
      | cons a w =>
        obtain ⟨b,c,d,eq⟩ := List.length_eq_three.mp (by simp at len; omega : w.length = 3)
        exact ⟨a,b,c,d,by rw [eq]⟩
    subst t
    have ya := adj (u := y) (v := a) (by simp [darts,List.rotateLeft,List.zip])
    have ab := adj (u := a) (v := b) (by simp [darts,List.rotateLeft,List.zip])
    have cd := adj (u := c) (v := d) (by simp [darts,List.rotateLeft,List.zip])
    have dx := adj (u := d) (v := x) (by simp [darts,List.rotateLeft,List.zip])
    simp at simple
    have i := inside (G.symmetric _ _ dx) (G.symmetric _ _ cd) (by tauto)
    have j := outside ya ab (by tauto)
    exact ⟨a,b,c,d,p,dp,j.1,j.2,i.2,i.1⟩

end HeZhang.FacialMap.Sphere
#print axioms HeZhang.FacialMap.Sphere.crossing_hexagon
