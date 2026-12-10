import HeZhangSphere.RootAnchor

namespace HeZhang.FacialMap.Sphere
variable {n : Nat} {G : Map n}

def undirected (d : Dart G) : Edge G :=
  if h : d.val.1 < d.val.2 then ⟨d,h⟩ else ⟨reverseDart G d,lt_of_le_of_ne (le_of_not_gt h) (unequal G d).symm⟩

theorem edge_pair (d : Dart G) : (undirected d).val.val = edge d.val.1 d.val.2 := by
  unfold undirected edge
  split <;> rename_i h
  · rw [if_pos (le_of_lt h)]
  · rw [if_neg (fun le => h (lt_of_le_of_ne le (unequal G d)))]; rfl

private theorem support_at (P : Bipartition G) (r : Face G) (d : Dart G) :
    selected P r (undirected d) ↔ level P r d.val.1 ≠ level P r d.val.2 := by
  unfold selected src dst undirected
  split
  · rfl
  · exact ne_comm

private theorem star_injective (x : Fin n) {a b : Fin n} (ha : a ∈ G.neighbors x) (hb : b ∈ G.neighbors x)
    (eq : undirected (dartOf G ha) = undirected (dartOf G hb)) : a = b := by
  have h := congrArg (fun e : Edge G => e.val.val) eq
  dsimp only at h
  rw [edge_pair,edge_pair] at h
  change edge x a = edge x b at h
  unfold edge at h
  split at h <;> split at h <;> simp_all

private theorem anchor_corner (P : Bipartition G) (r : Face G) (sq : r.val.length = 4) :
    ∃ x a b y, P.part x = true ∧ x ∈ r.val ∧ a ∈ r.val ∧ b ∈ r.val ∧ y ∉ r.val ∧ a ≠ b ∧
      a ∈ G.neighbors x ∧ b ∈ G.neighbors x ∧ y ∈ G.neighbors x := by
  let f := r.val
  have shape : ∃ i j k l, f = [i,j,k,l] := by
    cases hf : f with
    | nil => change f.length = 4 at sq; simp [hf] at sq
    | cons i t =>
      have len : t.length = 3 := by change f.length = 4 at sq; simp [hf] at sq; omega
      obtain ⟨j,k,l,rfl⟩ := List.length_eq_three.mp len
      exact ⟨i,j,k,l,rfl⟩
  obtain ⟨i,j,k,l,face⟩ := shape
  change r.val = _ at face
  have nd := (G.facial _ (List.mem_toFinset.mp r.property)).1
  rw [face] at nd
  have around {u v} (uv : (u,v) ∈ darts [i,j,k,l]) : v ∈ G.neighbors u :=
    dart_iff.mpr ⟨r.val,List.mem_toFinset.mp r.property,face.symm ▸ uv⟩
  have ij := around (u := i) (v := j) (by simp [darts,List.rotateLeft,List.zip])
  have jk := around (u := j) (v := k) (by simp [darts,List.rotateLeft,List.zip])
  have kl := around (u := k) (v := l) (by simp [darts,List.rotateLeft,List.zip])
  have li := around (u := l) (v := i) (by simp [darts,List.rotateLeft,List.zip])
  have outside (x a b t : Fin n) (same : P.part t = P.part x)
      (list : ∀ z ∈ r.val, z = x ∨ z = a ∨ z = b ∨ z = t) : ∃ y ∈ G.neighbors x, y ∉ r.val := by
    by_contra! no
    have cap := packing_length (G.neighbors x) [a,b] (G.simple x).1 (fun y hy => by
      rcases list y (no y hy) with rfl|rfl|rfl|rfl
      · exact False.elim ((G.simple _).2 hy)
      · simp
      · simp
      · have p := P.cross _ _ hy
        rw [same] at p; cases hh : P.part x <;> simp [hh] at p)
    simp [G.cubic] at cap
  have ci := P.cross _ _ ij
  have cj := P.cross _ _ jk
  have ck := P.cross _ _ kl
  cases h : P.part i with
  | false =>
    obtain ⟨y,hy,hout⟩ := outside j i k l (by simp [ck,cj]) (by simp [face])
    exact ⟨j,i,k,y,by simp [ci,h],by simp [face],by simp [face],by simp [face],hout,
      (by simp at nd; tauto),G.symmetric _ _ ij,jk,hy⟩
  | true =>
    obtain ⟨y,hy,hout⟩ := outside i j l k (by simp [cj,ci]) (by simp [face])
    exact ⟨i,j,l,y,h,by simp [face],by simp [face],by simp [face],hout,
      (by simp at nd; tauto),ij,G.symmetric _ _ li,hy⟩

/-- At every square root a real vertex star has one already selected edge.
Completing its triangular anchor adds exactly two distinct real edges. -/
theorem square_anchor (P : Bipartition G) (r : Face G) (sq : r.val.length = 4) :
    let old := Finset.univ.filter (selected P r)
    ∃ x : Fin n, ∃ a b base : Edge G, x ∈ r.val ∧ P.part x = true ∧
      atVertex x a ∧ atVertex x b ∧ atVertex x base ∧ base ∈ old ∧
      a ∉ old ∧ b ∉ old ∧ a ≠ b ∧ (insert a (insert b old)).card = old.card + 2 := by
  classical
  let old := Finset.univ.filter (selected P r)
  obtain ⟨x,u,v,y,white,hx,hu,hv,out,uv,au,av,ay⟩ := anchor_corner P r sq
  let E {z} (h : z ∈ G.neighbors x) := undirected (dartOf G h)
  have incident {z} (h : z ∈ G.neighbors x) : atVertex x (E h) := by
    unfold atVertex src dst
    rw [show (E h).val.val = edge x z from edge_pair _]
    unfold edge; split <;> simp
  have low {z} (hz : z ∈ r.val) : level P r z = 0 := by
    unfold level; rw [incident_height hz]; simp only [phase]; split <;> decide
  have absent {z} (h : z ∈ G.neighbors x) (hz : z ∈ r.val) : E h ∉ old := by
    simp only [old,Finset.mem_filter,Finset.mem_univ,true_and]
    rw [show selected P r (E h) ↔ level P r x ≠ level P r z from support_at P r _,low hx,low hz]
    simp
  have base : E ay ∈ old := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,(support_at _ _ _).mpr ?_⟩
    have := anchor_base white hx ay out
    change level P r x ≠ level P r y
    omega
  have ne : E au ≠ E av := fun h => uv (star_injective x au av h)
  exact ⟨x,E au,E av,E ay,hx,white,incident _,incident _,incident _,base,absent au hu,absent av hv,ne,
    by simp [old,Finset.card_insert_of_not_mem,show E au ∉ insert (E av) old by simp [ne,absent au hu],
      absent av hv]⟩

end HeZhang.FacialMap.Sphere
#print axioms HeZhang.FacialMap.Sphere.square_anchor
