import HeZhangSphere.Branch600Index

namespace HeZhang.FacialMap.Sphere.Branch600
open Site Fold
variable {n : Nat} {G : Map n}

structure Link (v : Fin n) where
  face : Fin 3 → Face G
  nbr : Fin 3 → Fin n
  faces : Function.Injective face
  nbrs : Function.Injective nbr
  incident : ∀ i, v ∈ (face i).val
  adjacent : ∀ i, nbr i ∈ G.neighbors v
  corners : ∀ q : Face G, v ∈ q.val → ∃ i, face i = q
  neighbors : ∀ y ∈ G.neighbors v, ∃ i, nbr i = y
  touches : ∀ i j, Touch (face i).val v (nbr j) ↔ i ≠ j

theorem link_exists (v : Fin n) : Nonempty (Link (G := G) v) := by
  classical
  obtain ⟨A,B,C,part,ac,bc,cc,_⟩ := ordered_classes G
  have pick {X : List (List (Fin n))} (hc : CoversOnce X) : ∃ f ∈ X, v ∈ f :=
    List.mem_flatten.mp (hc.mem_iff.mpr (List.mem_finRange _))
  obtain ⟨a,aa,va⟩ := pick ac
  obtain ⟨b,bb,vb⟩ := pick bc
  obtain ⟨c,cc',vc⟩ := pick cc
  have nd := part.nodup_iff.mpr (faces_nodup G)
  obtain ⟨abnd,_,sep⟩ := List.pairwise_append.mp nd
  have ab := (List.pairwise_append.mp abnd).2.2 _ aa _ bb
  have ax := sep _ (List.mem_append_left _ aa) _ cc'
  have bx := sep _ (List.mem_append_right _ bb) _ cc'
  have ma := part.mem_iff.mp (show a ∈ A ++ B ++ C by simp [aa])
  have mb := part.mem_iff.mp (show b ∈ A ++ B ++ C by simp [bb])
  have mc := part.mem_iff.mp (show c ∈ A ++ B ++ C by simp [cc'])
  obtain ⟨x,xb,xc⟩ := common_edge_at_vertex mb mc vb vc
  obtain ⟨y,ya,yc⟩ := common_edge_at_vertex ma mc va vc
  obtain ⟨z,za,zb⟩ := common_edge_at_vertex ma mb va vb
  have no {t} (u : Touch a v t) (w : Touch b v t) (s : Touch c v t) : False :=
    triple_impossible part ⟨⟨a,aa,u⟩,⟨b,bb,w⟩,⟨c,cc',s⟩⟩
  have xn := fun t => no t xb xc
  have yn := fun t => no ya t yc
  have zn := fun t => no za zb t
  have xy : x ≠ y := fun h => xn (h ▸ ya)
  have xz : x ≠ z := fun h => xn (h ▸ za)
  have yz : y ≠ z := fun h => yn (h ▸ zb)
  let f : Fin 3 → Face G := ![⟨a,List.mem_toFinset.mpr ma⟩,⟨b,List.mem_toFinset.mpr mb⟩,⟨c,List.mem_toFinset.mpr mc⟩]
  let m : Fin 3 → Fin n := ![x,y,z]
  have fa : (f 0).val = a := rfl
  have fb : (f 1).val = b := rfl
  have fc : (f 2).val = c := rfl
  have finj : Function.Injective f := by
    intro i j eq
    have e := congrArg Subtype.val eq
    fin_cases i <;> fin_cases j <;> first | rfl | exfalso; solve_by_elim [Ne.symm ab,Ne.symm ax,Ne.symm bx]
  have minj : Function.Injective m := by
    intro i j eq
    fin_cases i <;> fin_cases j <;> first | rfl | exfalso; solve_by_elim [Ne.symm xy,Ne.symm xz,Ne.symm yz]
  have adj : ∀ i, m i ∈ G.neighbors v := by
    intro i; fin_cases i <;> first | exact touch_adj mb xb | exact touch_adj ma ya | exact touch_adj ma za
  have nbr : ∀ t ∈ G.neighbors v, ∃ i, m i = t := by
    intro t ht
    by_contra! h
    have four : [x,y,z,t].Nodup := by
      simp [xy,xz,yz,show x ≠ t from h 0,show y ≠ t from h 1,show z ≠ t from h 2]
    have bound := packing_length _ (G.neighbors v) four (by simpa using And.intro (adj 0) (And.intro (adj 1) (And.intro (adj 2) ht)))
    simp [G.cubic] at bound
  have inc : ∀ i, v ∈ (f i).val := by intro i; fin_cases i <;> assumption
  refine ⟨⟨f,m,finj,minj,inc,adj,?_,nbr,?_⟩⟩
  · intro q vq
    rcases triangle_faces (inc 0) (inc 1) (inc 2)
      (fun h => (by decide : (0 : Fin 3) ≠ 1) (finj h))
      (fun h => (by decide : (0 : Fin 3) ≠ 2) (finj h))
      (fun h => (by decide : (1 : Fin 3) ≠ 2) (finj h)) vq with e|e|e
    · exact ⟨0,e.symm⟩
    · exact ⟨1,e.symm⟩
    · exact ⟨2,e.symm⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [f,m,xb,xc,ya,yc,za,zb] <;> assumption

end HeZhang.FacialMap.Sphere.Branch600
