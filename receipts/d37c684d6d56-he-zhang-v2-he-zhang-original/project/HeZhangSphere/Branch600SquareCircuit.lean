import HeZhangSphere.Branch600PrimalCircuit

namespace HeZhang.FacialMap.Sphere.Disk
open Fold
variable {n : Nat} {G : Map n}

/-- Every simple primal quadrilateral bounds an actual square face.
Cubic degree gives one off-cycle neighbour per boundary vertex, and
three-connectivity would require at least three on each side. -/
theorem primal_quadrilateral_is_face (v : Fin 4 → Fin n) (inj : Function.Injective v)
    (adj : ∀ i, v (i+1) ∈ G.neighbors (v i)) :
    ∃ f : Face G, f.val.length = 4 ∧ ∀ x, x ∈ f.val ↔ ∃ i, v i = x := by
  classical
  let E (i : Fin 4) : Edge G := undirected (dartOf G (adj i))
  have joins (i : Fin 4) : primalJoins (E i) (v i) (v (i+1)) := dart_joins (adj i)
  have injE : Function.Injective E := by
    intro i j eq
    have ji := joins i
    have jj := joins j
    rw [←eq] at jj
    rcases ji with ⟨a,b⟩|⟨a,b⟩ <;> rcases jj with ⟨c,d⟩|⟨c,d⟩
    · exact inj (a.symm.trans c)
    · exact False.elim ((by decide : ∀ i j : Fin 4, i = j+1 → i+1 ≠ j) i j
        (inj (a.symm.trans c)) (inj (b.symm.trans d)))
    · exact False.elim ((by decide : ∀ i j : Fin 4, i = j+1 → i+1 ≠ j) i j
        (inj (b.symm.trans d)) (inj (a.symm.trans c)))
    · exact inj (b.symm.trans d)
  let es := List.ofFn E
  have nd : es.Nodup := List.nodup_ofFn.mpr injE
  have path : PrimalWalk (v 0) (v 0) es :=
    .cons (joins 0) (.cons (joins 1) (.cons (joins 2) (.cons (joins 3) (.nil _))))
  obtain ⟨s,cut⟩ := face_partition_of_primal_circuit path nd
  let U := Finset.univ.image v
  have uc : U.card = 4 := by simp [U,Finset.card_image_of_injective _ inj]
  have on (i : Fin 4) : v i ∈ U := Finset.mem_image_of_mem v (Finset.mem_univ _)
  have edges {e : Edge G} (inc : e ∈ es) : src G e ∈ U ∧ dst G e ∈ U := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp inc
    rcases joins i with ⟨a,b⟩|⟨a,b⟩ <;> simp [a,b,on]
  have offPure {x : Fin n} (out : x ∉ U) {f : Face G} (xf : x ∈ f.val) :
      Strict s (s f) x := by
    intro g xg
    by_cases eq : g = f
    · rw [eq]
    obtain ⟨e,inc,j⟩ := incident_dual_edge xg xf eq
    have small : e ∉ es := fun h => out (inc.elim (fun e' => e' ▸ (edges h).1) (fun e' => e' ▸ (edges h).2))
    have same : s (left G e) = s (right G e) := not_not.mp (fun h => small ((cut e).mp h))
    have gEq : g = left G e ∨ g = right G e := by
      have m : g ∈ sides e := by simp [j]
      simpa [sides] using m
    have fEq : f = left G e ∨ f = right G e := by
      have m : f ∈ sides e := by simp [j]
      simpa [sides] using m
    rcases gEq with h|h <;> rcases fEq with k|k <;> rw [h,k] <;> first | rfl | exact same | exact same.symm
  have opposite {x} (p : Strict s false x) (q : Strict s true x) : False := by
    obtain ⟨L⟩ := Branch600.link_exists (G := G) x
    exact Bool.noConfusion ((p _ (L.incident 0)).symm.trans (q _ (L.incident 0)))
  let exits (b : Bool) := U.filter (fun u => ∃ x, x ∉ U ∧ Strict s b x ∧ x ∈ G.neighbors u)
  have exits_big (b : Bool) {x y : Fin n} (xo : x ∉ U) (yo : y ∉ U)
      (xp : Strict s b x) (yp : Strict s (!b) y) : 3 ≤ (exits b).card := by
    by_contra! small
    let del := (exits b).toList
    have xu : x ∉ del := by simp [del,exits,xo]
    have yu : y ∉ del := by simp [del,exits,yo]
    have route := G.connected del (by simpa [del] using (show (exits b).card ≤ 2 by omega)) x y xu yu
    have follow {u} (p : Reach (fun u w => w ∈ G.neighbors u) del x u) : u ∉ U ∧ Strict s b u := by
      induction p with
      | start => exact ⟨xo,xp⟩
      | @step u w hs edge nd ih =>
        have out : w ∉ U := fun wu => nd (by
          have m : w ∈ exits b := Finset.mem_filter.mpr ⟨wu,⟨u,ih.1,ih.2,G.symmetric _ _ edge⟩⟩
          simpa [del] using m)
        obtain ⟨g,_,_,ug,wg,_⟩ := edge_faces edge
        exact ⟨out,ih.2 g ug ▸ offPure out wg⟩
    have bad := (follow route).2
    cases b
    · exact opposite bad yp
    · exact opposite yp bad
  have dis : Disjoint (exits false) (exits true) := by
    apply Finset.disjoint_left.mpr
    intro u h k
    obtain ⟨ur,x,xu,xp,ux⟩ := Finset.mem_filter.mp h
    obtain ⟨_,y,yu,yp,uy⟩ := Finset.mem_filter.mp k
    have ne : x ≠ y := fun e => opposite (e ▸ xp) yp
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ur
    have around : ∀ i : Fin 4, i+1 ≠ i-1 := by decide
    have p := adj i
    have back : v (i-1) ∈ G.neighbors (v i) := by
      have z := G.symmetric _ _ (adj (i-1))
      have ii : i-1+1 = i := (by decide : ∀ j : Fin 4, j-1+1 = j) i
      simpa only [ii] using z
    have nd' : [v (i+1),v (i-1),x,y].Nodup := by
      have pair : v (i+1) ≠ v (i-1) := fun eq => around i (inj eq)
      have px : v (i+1) ≠ x := fun eq => xu (eq ▸ on _)
      have py : v (i+1) ≠ y := fun eq => yu (eq ▸ on _)
      have qx : v (i-1) ≠ x := fun eq => xu (eq ▸ on _)
      have qy : v (i-1) ≠ y := fun eq => yu (eq ▸ on _)
      simp [pair,px,py,qx,qy,ne]
    have too := packing_length _ (G.neighbors (v i)) nd' (by simp [p,back,ux,uy])
    simp [G.cubic] at too
  have notBoth : ¬((∃ x, x ∉ U ∧ Strict s false x) ∧ (∃ y, y ∉ U ∧ Strict s true y)) := by
    rintro ⟨⟨x,xo,xp⟩,⟨y,yo,yp⟩⟩
    have lo := exits_big false xo yo xp yp
    have hi := exits_big true yo xo yp xp
    have sub (b) : exits b ⊆ U := Finset.filter_subset _ _
    have bound := Finset.card_le_card (Finset.union_subset (sub false) (sub true))
    rw [Finset.card_union_of_disjoint dis,uc] at bound
    omega
  have existsSide (b : Bool) : ∃ f, s f = b := by
    have hit : E 0 ∈ es := List.mem_ofFn.mpr ⟨0,rfl⟩
    have d := (cut (E 0)).mpr hit
    cases h : s (left G (E 0))
    · have k : s (right G (E 0)) = true := Bool.eq_true_of_not_eq_false (fun he => d (h.trans he.symm))
      cases b
      · exact ⟨_,h⟩
      · exact ⟨_,k⟩
    · have k : s (right G (E 0)) = false := Bool.eq_false_iff.mpr (fun he => d (h.trans he.symm))
      cases b
      · exact ⟨_,k⟩
      · exact ⟨_,h⟩
  have chooseFace (b : Bool) (none : ¬∃ x, x ∉ U ∧ Strict s b x) :
      ∃ f : Face G, f.val.length = 4 ∧ ∀ x, x ∈ f.val ↔ ∃ i, v i = x := by
    obtain ⟨f,hf⟩ := existsSide b
    have sub : f.val.toFinset ⊆ U := by
      intro x hx
      by_contra out
      exact none ⟨x,out,hf ▸ offPure out (List.mem_toFinset.mp hx)⟩
    have len := (G.facial _ (List.mem_toFinset.mp f.property)).2
    have nd := (G.facial _ (List.mem_toFinset.mp f.property)).1
    have l := Finset.card_le_card sub
    rw [List.toFinset_card_of_nodup nd,uc] at l
    have sq : f.val.length = 4 := by omega
    have eq : f.val.toFinset = U := Finset.eq_of_subset_of_card_le sub (by rw [List.toFinset_card_of_nodup nd,sq,uc])
    exact ⟨f,sq,fun x => by simpa only [List.mem_toFinset, U,Finset.mem_image,Finset.mem_univ,true_and]
      using Finset.ext_iff.mp eq x⟩
  by_cases a : ∃ x, x ∉ U ∧ Strict s false x
  · exact chooseFace true (fun b => notBoth ⟨a,b⟩)
  · exact chooseFace false a

/-- Two distinct common neighbours of distinct primal vertices determine
a square face incident to all four vertices. -/
theorem square_of_common_neighbors {u v x y : Fin n}
    (uv : u ≠ v) (xy : x ≠ y) (ux : x ∈ G.neighbors u) (uy : y ∈ G.neighbors u)
    (vx : x ∈ G.neighbors v) (vy : y ∈ G.neighbors v) :
    ∃ f : Face G, f.val.length = 4 ∧ u ∈ f.val ∧ v ∈ f.val ∧ x ∈ f.val ∧ y ∈ f.val := by
  let cycle : Fin 4 → Fin n := ![u,x,v,y]
  have xu : u ≠ x := unequal G (dartOf G ux)
  have yu : u ≠ y := unequal G (dartOf G uy)
  have xv : v ≠ x := unequal G (dartOf G vx)
  have yv : v ≠ y := unequal G (dartOf G vy)
  have inj : Function.Injective cycle := by
    intro i j e
    fin_cases i <;> fin_cases j <;> simp_all [cycle,Ne.symm uv,Ne.symm xy,Ne.symm xu,Ne.symm yu,Ne.symm xv,Ne.symm yv]
  have edges (i : Fin 4) : cycle (i+1) ∈ G.neighbors (cycle i) := by
    fin_cases i <;> first | exact ux | exact G.symmetric _ _ vx | exact vy | exact G.symmetric _ _ uy
  obtain ⟨f,len,mem⟩ := primal_quadrilateral_is_face cycle inj edges
  exact ⟨f,len,(mem u).2 ⟨0,rfl⟩,(mem v).2 ⟨2,rfl⟩,(mem x).2 ⟨1,rfl⟩,(mem y).2 ⟨3,rfl⟩⟩

end HeZhang.FacialMap.Sphere.Disk
#print axioms HeZhang.FacialMap.Sphere.Disk.primal_quadrilateral_is_face
#print axioms HeZhang.FacialMap.Sphere.Disk.square_of_common_neighbors
