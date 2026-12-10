import HeZhangSphere.Branch411TriangleStops
import HeZhangSphere.ClassPatch

namespace HeZhang.FacialMap.Sphere.Branch411
open Site TriangleRoot Branch600 Disk
variable {n : ℕ} {G : Map n} (P : Bipartition G) (o : Fin n)

noncomputable def faceMark (q : Face G) (v : Fin n) : Bool :=
  if P.part v then decide (v = o ∨ dist P o (center v) < dist P o (corner q))
  else decide (dist P o (corner q) < dist P o (center v))

noncomputable def faceMarkCount (v : Fin n) : ℕ :=
  (Finset.univ.filter (fun q : Face G => v ∈ q.val ∧ faceMark P o q v)).card

def faceSelected (e : Edge G) : Prop := triangleLevel P o (src G e) ≠ triangleLevel P o (dst G e)

noncomputable def faceSelectedDegree (v : Fin n) : ℕ := by
  classical
  exact (Finset.univ.filter (fun e : Edge G => atVertex v e ∧ faceSelected P o e)).card

private def hits (X : Fin 3 → Bool) := (Finset.univ.filter (fun i => X i)).card
private def blackBend (M E : Fin 3 → Bool) (i : Fin 3) : Prop :=
  M i ∧ ∀ j, i ≠ j → E j = false
private def whiteBend (M E : Fin 3 → Bool) (i : Fin 3) : Prop :=
  E i = false ∧ ∀ j, j ≠ i → M j = true

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem black_table : ∀ M E : Fin 3 → Bool,
    (∀ i j, blackBend M E i → blackBend M E j → i = j) →
    hits M ≤ hits E + 1 ∨
      (hits M ≤ hits E + 2 ∧ ∃ i, blackBend M E i ∧ ∀ j, M j) := by
  unfold blackBend hits
  letI {p : (Fin 3 → Bool) → Prop} [DecidablePred p] : Decidable (∀ i, p i) := Fintype.decidableForallFintype
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem white_table : ∀ M E : Fin 3 → Bool,
    (∀ i j, whiteBend M E i → whiteBend M E j → i = j) →
    hits M ≤ hits E + 1 ∨
      (hits M ≤ hits E + 2 ∧ ∃ i, whiteBend M E i ∧ M i = false) := by
  unfold whiteBend hits
  letI {p : (Fin 3 → Bool) → Prop} [DecidablePred p] : Decidable (∀ i, p i) := Fintype.decidableForallFintype
  decide

private noncomputable def M {v} (L : Link (G := G) v) (i : Fin 3) := faceMark P o (L.face i) v
private noncomputable def E {v} (L : Link (G := G) v) (i : Fin 3) :=
  decide (triangleLevel P o v ≠ triangleLevel P o (L.nbr i))

private theorem read_mark {v} (L : Link (G := G) v) : hits (M P o L) = faceMarkCount P o v := by
  classical
  unfold hits faceMarkCount
  rw [←Finset.card_image_of_injective _ L.faces]
  congr 1
  ext q
  simp only [Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,M]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨L.incident i,hi⟩
  · rintro ⟨inc,mark⟩
    obtain ⟨i,rfl⟩ := L.corners _ inc
    exact ⟨i,mark,rfl⟩

private theorem read_edges {v} (L : Link (G := G) v) : hits (E P o L) ≤ faceSelectedDegree P o v := by
  classical
  let edgeAt (i) := undirected (dartOf G (L.adjacent i))
  have pair (i) : (edgeAt i).val.val = edge v (L.nbr i) := edge_pair _
  have inj : Function.Injective edgeAt := by
    intro i j h
    apply L.nbrs
    have eq := congrArg (fun e : Edge G => e.val.val) h
    change (edgeAt i).val.val = (edgeAt j).val.val at eq
    rw [pair,pair] at eq
    unfold edge at eq
    split at eq <;> split at eq <;> simp_all
  unfold hits faceSelectedDegree
  rw [← Finset.card_image_of_injective _ inj]
  apply Finset.card_le_card
  intro e he
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
  have ne := of_decide_eq_true (Finset.mem_filter.mp hi).2
  apply Finset.mem_filter.mpr
  refine ⟨by simp,?_⟩
  unfold atVertex faceSelected src dst
  rw [pair]
  unfold edge
  split <;> simp [E,ne,Ne.symm ne]

private theorem bend_whites {v : Fin n} (L : Link (G := G) v) (white : P.part o = true)
    (black : P.part v = false) {i} (bend : blackBend (M P o L) (E P o L) i)
    {x : Fin n} (hit : Touch (L.face i).val v x) :
    x ≠ o ∧ P.part x = true ∧ dist P o (corner (L.face i)) < dist P o (center x) := by
  obtain ⟨j,rfl⟩ := L.neighbors x (touch_adj (List.mem_toFinset.mp (L.face i).property) hit)
  have ij := (L.touches i j).mp hit
  have equal : triangleLevel P o v = triangleLevel P o (L.nbr j) := by simpa [E] using bend.2 j ij
  have vo : v ≠ o := fun e => by rw [e,white] at black; contradiction
  have jo : L.nbr j ≠ o := by
    intro e
    simp [e,triangleLevel,vo] at equal
  have wj : P.part (L.nbr j) = true := by simp [P.cross _ _ (L.adjacent j),black]
  have mark : dist P o (corner (L.face i)) < dist P o (center v) := by simpa [M,faceMark,black] using bend.1
  have bv := residue P o (center v)
  have wv := residue P o (center (L.nbr j))
  simp [triangleLevel,vo,jo] at equal
  simp [phase,black,wj] at bv wv
  exact ⟨jo,wj,by omega⟩

private theorem black_bend_corner {v : Fin n} (L : Link (G := G) v) (white : P.part o = true)
    (black : P.part v = false) {i} (bend : blackBend (M P o L) (E P o L) i) :
    (∀ b ∈ (L.face i).val, P.part b = false → dist P o (corner (L.face i)) < dist P o (center b)) ∧
    (o ∉ (L.face i).val → ∃ z, faceLowWedge P o (L.face i) z) ∧
    (o ∈ (L.face i).val → v ∉ G.neighbors o ∧ (L.face i).val.length ≠ 4) := by
  let q := L.face i
  have qm := List.mem_toFinset.mp q.property
  obtain ⟨x,y,xy,tx,ty⟩ := two_neighbors qm (L.incident i)
  obtain ⟨xo,wx,hx⟩ := bend_whites P o L white black bend tx
  obtain ⟨yo,wy,hy⟩ := bend_whites P o L white black bend ty
  have xq := (Fold.touch_ends tx).2
  have yq := (Fold.touch_ends ty).2
  refine ⟨fun _ => all_black_above P o xq yq xy wx wy hx hy,fun no => two_high_face_wedge P o no xq yq xy wx wy hx hy,?_⟩
  intro oq
  have notTouch (t : Touch q.val v o) : False := (bend_whites P o L white black bend t).1 rfl
  have notAdjacent : v ∉ G.neighbors o := fun adj =>
    notTouch (facial_induced (G.symmetric _ _ adj) (L.incident i) oq)
  exact ⟨notAdjacent,(opposite_capacity P oq white (L.incident i) (L.incident i) black black notAdjacent notAdjacent).1⟩

/-- A local index defect at a black centroid is an actual terminal
configuration on the sole outgoing ray. -/
structure BlackFaceStop (v : Fin n) : Prop where
  black : P.part v = false
  terminal : ∃ (p q : Face G) (u z : Fin n), FaceArrival P o p q u z ∧
    (∀ b, ¬TriangleRoot.Fan P o q b) ∧ v ∈ q.val ∧ v ∉ G.neighbors z ∧
    (∀ b ∈ q.val, P.part b = false → dist P o (corner q) < dist P o (center b))

structure WhiteFaceStop (v : Fin n) : Prop where
  white : P.part v = true
  terminal : ∃ (p q : Face G) (u : Fin n), LastFaceBand P o p q u v ∧
    dist P o (corner q) = dist P o (corner p)

private theorem white_bend_fan {v : Fin n} (L : Link (G := G) v) (rootWhite : P.part o = true)
    (white : P.part v = true) (vo : v ≠ o) {i} (bend : whiteBend (M P o L) (E P o L) i) :
    ∃ p : Face G, TriangleRoot.Fan P o p (L.nbr i) ∧
      dist P o (corner p) + 4 = dist P o (center v) ∧
      (∀ j, j ≠ i → dist P o (corner (L.face j)) = dist P o (corner p) + 6) := by
  let b := L.nbr i
  have black : P.part b = false := by simp [b,P.cross _ _ (L.adjacent i),white]
  have bo : b ≠ o := fun eq => by rw [eq,rootWhite] at black; contradiction
  obtain ⟨a,oa,att⟩ := attains P o (center b)
  obtain ⟨p,bp,ph⟩ := Fold.black_has_low_corner P a black
  have pLe := dist_le P o (corner p) oa
  have reach := triangle_inequality P o (MeshStep.radius (P := P) bp)
  simp [phase,black] at reach
  have pb : dist P o (corner p) + 2 = dist P o (center b) := by omega
  have same : dist P o (center v)/6 = dist P o (center b)/6 := by
    have eq : triangleLevel P o v = triangleLevel P o b := by simpa [E,b] using bend.1
    simpa [triangleLevel,vo,bo] using eq
  have bv := residue P o (center b)
  have wv := residue P o (center v)
  simp [phase,black,white] at bv wv
  have high {j} (ne : j ≠ i) : dist P o (corner (L.face j)) = dist P o (corner p) + 6 := by
    have up : dist P o (center v) < dist P o (corner (L.face j)) := by
      simpa [M,faceMark,white,vo] using bend.2 j ne
    have rad := triangle_inequality P o (MeshStep.radiusRev (P := P) (L.incident j))
    have mod := residue P o (corner (L.face j))
    simp [phase,white] at rad mod
    omega
  obtain ⟨j,k,jk,ji,ki⟩ := (by decide : ∀ t : Fin 3, ∃ j k : Fin 3, j ≠ k ∧ j ≠ t ∧ k ≠ t) i
  have bj := (Fold.touch_ends ((L.touches _ _).mpr ji)).2
  have bk := (Fold.touch_ends ((L.touches _ _).mpr ki)).2
  have diff {j} (ji : j ≠ i) : p ≠ L.face j := by
    intro eq
    have := high ji
    rw [←eq] at this
    omega
  refine ⟨p,⟨black,bp,?_⟩,by omega,fun _ => high⟩
  intro g bg ne
  rcases Fold.triangle_faces bp bj bk (diff ji) (diff ki) (fun h => jk (L.faces h)) bg with eq|eq|eq
  · exact False.elim (ne eq)
  · rw [eq,high ji]
  · rw [eq,high ki]

section TwoSquares
variable (white : P.part o = true) {i j : Face G}
variable (oi : o ∈ i.val) (oj : o ∈ j.val) (ij : i ≠ j) (si : i.val.length = 4) (sj : j.val.length = 4)
include white oi oj ij si sj

theorem face_black_index {v : Fin n} (black : P.part v = false) :
    faceMarkCount P o v ≤ faceSelectedDegree P o v + 1 ∨
    faceMarkCount P o v ≤ faceSelectedDegree P o v + 2 ∧ BlackFaceStop P o v := by
  obtain ⟨L⟩ := link_exists (G := G) v
  have ht {a} (ma : M P o L a = true) : dist P o (corner (L.face a)) + 2 = dist P o (center v) := by
    have low : dist P o (corner (L.face a)) < dist P o (center v) := by simpa [M,faceMark,black] using ma
    have up := triangle_inequality P o (MeshStep.radius (P := P) (L.incident a))
    simp [phase,black] at up
    have h0 := residue P o (corner (L.face a))
    have h2 := residue P o (center v)
    simp [phase,black] at h0 h2
    omega
  have unique (a b) (ba : blackBend (M P o L) (E P o L) a) (bb : blackBend (M P o L) (E P o L) b) :
      a = b := by
    have same : dist P o (corner (L.face a)) = dist P o (corner (L.face b)) := by
      have h1 := ht ba.1
      have h2 := ht bb.1
      omega
    obtain ⟨_,wa,ra⟩ := black_bend_corner P o L white black ba
    obtain ⟨_,wb,rb⟩ := black_bend_corner P o L white black bb
    apply L.faces
    by_cases oa : o ∈ (L.face a).val
    · have ob := (triangle_corner_zero P o _).mp (same.symm.trans (at_corner P o oa))
      rcases Fold.triangle_faces oi oj oa ij (fun e => (ra oa).2 (e ▸ si))
          (fun e => (ra oa).2 (e ▸ sj)) ob with e|e|e
      · exact False.elim ((rb ob).2 (e.symm ▸ si))
      · exact False.elim ((rb ob).2 (e.symm ▸ sj))
      · exact e.symm
    · have ob : o ∉ (L.face b).val := fun h => oa ((triangle_corner_zero P o _).mp (same.trans (at_corner P o h)))
      obtain ⟨z,za⟩ := wa oa
      obtain ⟨w,zb⟩ := wb ob
      exact (one_face_wedge_at_height P o white oi oj ij si sj za zb same).1
  rw [←read_mark P o L]
  have e := read_edges P o L
  rcases black_table (M P o L) (E P o L) unique with simple|⟨cap,a,ba,all⟩
  · exact Or.inl (by omega)
  refine Or.inr ⟨by omega,black,?_⟩
  obtain ⟨above,hasWedge,root⟩ := black_bend_corner P o L white black ba
  let q := L.face a
  have no : o ∉ q.val := by
    intro oq
    obtain ⟨noAdj,hex⟩ := root oq
    obtain ⟨b,ab⟩ := (by decide : ∀ a : Fin 3, ∃ b, a ≠ b) a
    have same := ht (all b)
    have old := ht ba.1
    have ob : o ∈ (L.face b).val := (triangle_corner_zero P o _).mp (by
      have h : dist P o (corner (L.face a)) = 0 := at_corner P o oq
      omega)
    rcases Fold.triangle_faces oi oj oq ij (fun h => hex (show q.val.length = 4 from h ▸ si)) (fun h => hex (show q.val.length = 4 from h ▸ sj)) ob with eq|eq|eq
    · exact (opposite_capacity P ob white (L.incident b) (L.incident b) black black noAdj noAdj).1 (eq.symm ▸ si)
    · exact (opposite_capacity P ob white (L.incident b) (L.incident b) black black noAdj noAdj).1 (eq.symm ▸ sj)
    · exact ab (L.faces eq.symm)
  obtain ⟨z,wedge⟩ := hasWedge no
  have far : v ∉ G.neighbors z := by
    intro adj
    have touch := facial_induced (G.symmetric _ _ adj) (L.incident a) wedge.1
    exact (Nat.lt_asymm wedge.2.2.1) (bend_whites P o L white black ba touch).2.2
  have dead (b) (fan : TriangleRoot.Fan P o q b) : False := by
    have far' : b ∉ G.neighbors z := fun adj => (Nat.lt_asymm wedge.2.2.1)
      (face_fan_neighbor_high P o fan wedge.1 (G.symmetric _ _ adj))
    have eq := (opposite_capacity P wedge.1 wedge.2.1 (L.incident a) fan.2.1 black fan.1 far far').2
    subst b
    obtain ⟨t,diff⟩ := (by decide : ∀ a : Fin 3, ∃ t, t ≠ a) a
    have h : dist P o (corner (L.face t)) = dist P o (corner (L.face a)) + 6 :=
      fan.2.2 (L.face t) (L.incident t) (fun e => diff (L.faces e))
    have ht' := ht (all t)
    have ha' := ht ba.1
    omega
  obtain ⟨p,u,arrival⟩ := face_wedge_predecessor P o wedge
  exact ⟨p,q,u,z,arrival,dead,L.incident a,far,above⟩

omit oi oj ij si sj in
theorem root_mark_le_degree : faceMarkCount P o o ≤ faceSelectedDegree P o o := by
  have le : faceMarkCount P o o ≤ (starFaces (G := G) o).card :=
    Finset.card_le_card (fun q h => Finset.mem_filter.mpr ⟨by simp,(Finset.mem_filter.mp h).2.1⟩)
  rw [starFaces_card] at le
  have eq : faceSelectedDegree P o o = (Finset.univ.filter (atVertex (G := G) o)).card := by
    unfold faceSelectedDegree
    congr 1
    ext edge
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,and_iff_left_iff_imp]
    intro inc
    have h := root_edges_selected P o white inc
    rw [unit_load P o white] at h
    unfold faceSelected
    intro same
    simp [same] at h
  rw [eq,star_size]
  exact le

theorem face_white_index {v : Fin n} (wv : P.part v = true) :
    faceMarkCount P o v ≤ faceSelectedDegree P o v + 1 ∨
    faceMarkCount P o v ≤ faceSelectedDegree P o v + 2 ∧ WhiteFaceStop P o v := by
  by_cases vo : v = o
  · subst v
    have h := root_mark_le_degree P o white
    exact Or.inl (by omega)
  obtain ⟨L⟩ := link_exists (G := G) v
  have unique (a b) (ba : whiteBend (M P o L) (E P o L) a) (bb : whiteBend (M P o L) (E P o L) b) :
      a = b := by
    obtain ⟨p,fa,hp,_⟩ := white_bend_fan P o L white wv vo ba
    obtain ⟨q,fb,hq,_⟩ := white_bend_fan P o L white wv vo bb
    exact L.nbrs (one_fan_at_height P o white oi oj ij si sj fa fb (by omega)).2
  rw [←read_mark P o L]
  have e := read_edges P o L
  rcases white_table (M P o L) (E P o L) unique with simple|⟨cap,a,ba,ma⟩
  · exact Or.inl (by omega)
  refine Or.inr ⟨by omega,wv,?_⟩
  obtain ⟨p,fan,hp,high⟩ := white_bend_fan P o L white wv vo ba
  let q := L.face a
  have vq := L.incident a
  have nq : L.nbr a ∉ q.val := by
    intro mem
    exact ((L.touches a a).mp (facial_induced (L.adjacent a) vq mem)) rfl
  have vp : v ∉ p.val := by
    intro mem
    obtain ⟨b,bp⟩ := L.corners p mem
    by_cases eq : b = a
    · exact nq (by simpa [←bp,eq] using fan.2.1)
    · have h := high b eq
      rw [bp] at h
      omega
  have notHigh : ¬ dist P o (center v) < dist P o (corner q) := by
    simpa [M,faceMark,wv,vo,q] using ma
  have low := triangle_inequality P o (MeshStep.radius (P := P) vq)
  have mod := residue P o (corner q)
  have vm := residue P o (center v)
  simp [phase,wv] at low mod vm
  change dist P o (center v) ≤ dist P o (corner q)+4 at low
  have highBound : dist P o (corner q) ≤ dist P o (center v) := Nat.le_of_not_gt notHigh
  have qHeight : dist P o (corner q)+4 = dist P o (center v) := by omega
  have same : dist P o (corner q) = dist P o (corner p) := by omega
  exact ⟨p,q,L.nbr a,⟨fan,vq,G.symmetric _ _ (L.adjacent a),vp,nq,Or.inl (by rw [same]; omega)⟩,same⟩

omit oi oj ij si sj in
theorem triangle_peak_index {v : Fin n} (vo : v ≠ o)
    (upper : ∀ q : Face G, v ∈ q.val → dist P o (corner q) < dist P o (center v))
    (neighbors : ∀ w ∈ G.neighbors v, dist P o (center w) < dist P o (center v)) :
    faceMarkCount P o v ≤ faceSelectedDegree P o v := by
  classical
  obtain ⟨L⟩ := link_exists (G := G) v
  cases co : P.part v with
  | true =>
    have none : Finset.univ.filter (fun q : Face G => v ∈ q.val ∧ faceMark P o q v) = ∅ := by
      ext q
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.not_mem_empty,iff_false]
      rintro ⟨mem,mark⟩
      simpa [faceMark,co,vo,not_lt_of_ge (upper q mem).le] using mark
    unfold faceMarkCount
    rw [none,Finset.card_empty]
    omega
  | false =>
    rw [←read_mark P o L]
    have lim : hits (M P o L) ≤ 3 := by unfold hits; exact (Finset.card_filter_le _ _).trans_eq (by decide)
    have e := read_edges P o L
    have all (i) : E P o L i = true := by
      let w := L.nbr i
      have adj := L.adjacent i
      have wv : dist P o (center w) < dist P o (center v) := neighbors w adj
      by_cases wo : w = o
      · simp [E,triangleLevel,vo,show L.nbr i = o from wo]
      · have wh : P.part w = true := by simp [w,P.cross _ _ adj,co]
        have vh := residue P o (center v)
        have wm := residue P o (center w)
        simp [phase,co,wh] at vh wm
        have band : dist P o (center w)/6 < dist P o (center v)/6 := by omega
        have gap : dist P o (center v)/6 ≠ dist P o (center (L.nbr i))/6 := Nat.ne_of_gt band
        simp [E,triangleLevel,vo,show L.nbr i ≠ o from wo,gap]
    have three : hits (E P o L) = 3 := by simp [hits,all]
    omega

end TwoSquares

end HeZhang.FacialMap.Sphere.Branch411
#print axioms HeZhang.FacialMap.Sphere.Branch411.face_black_index

#print axioms HeZhang.FacialMap.Sphere.Branch411.face_white_index

#print axioms HeZhang.FacialMap.Sphere.Branch411.triangle_peak_index
