import HeZhangSphere.PlaneInput

namespace HeZhang.FacialMap.GraphModel
variable {V W : Type*} {H : SimpleGraph V} {J : SimpleGraph W} (e : H ≃g J)

private def rename (M : H.Subgraph) : J.Subgraph where
  verts := e.symm ⁻¹' M.verts
  Adj x y := M.Adj (e.symm x) (e.symm y)
  adj_sub h := e.symm.map_rel_iff.mp (M.adj_sub h)
  edge_vert h := M.edge_vert h
  symm := fun _ _ h => M.symm h

private theorem rename_back (M : H.Subgraph) : rename e.symm (rename e M) = M := by
  apply SimpleGraph.Subgraph.ext
  · ext x; simp [rename]
  · exact funext₂ fun x y => by simp [rename]

private theorem perfect_rename {M : H.Subgraph} (h : M.IsPerfectMatching) :
    (rename e M).IsPerfectMatching := by
  apply SimpleGraph.Subgraph.isPerfectMatching_iff.2
  intro x
  obtain ⟨y,hy,unique⟩ := SimpleGraph.Subgraph.isPerfectMatching_iff.1 h (e.symm x)
  exact ⟨e y,by simpa [rename] using hy,fun z hz => e.symm.injective
    (by simpa using unique _ hz)⟩

private def edgeEmb := e.toEquiv.toEmbedding.sym2Map

include e in
private theorem completeSize_rename {k} (feas : completeSize H k) : completeSize J k := by
  obtain ⟨S,card,sub,forces⟩ := feas
  let T := S.map (edgeEmb e)
  refine ⟨T,(Finset.card_map _).trans card,?_,?_⟩
  · intro w hw
    obtain ⟨d,hd,rfl⟩ := Finset.mem_map.1 hw
    induction d using Sym2.inductionOn with
    | _ x y => exact e.map_rel_iff.2 (sub hd)
  · intro M N hm hn agree
    have eq := forces (rename e.symm M) (rename e.symm N)
      (perfect_rename e.symm hm) (perfect_rename e.symm hn) (by
        intro d
        induction d using Sym2.inductionOn with
        | _ x y =>
          rintro ⟨hmxy,sel⟩
          exact agree (a := s(e x,e y)) ⟨hmxy,Finset.mem_map.mpr ⟨_,sel,rfl⟩⟩)
    have h := congrArg (rename e) eq
    exact (rename_back e.symm M).symm.trans (h.trans (rename_back e.symm N))

include e in
theorem completeSize_iso (k : ℕ) : completeSize H k ↔ completeSize J k :=
  ⟨completeSize_rename e,completeSize_rename e.symm⟩

private theorem alternates_rename {M : H.Subgraph} {f : List V} (h : alternates M f) :
    alternates (rename e M) (f.map e) := by
  intro w hw
  obtain ⟨x,hx,rfl⟩ := List.mem_map.1 hw
  obtain ⟨y,⟨⟨a,b⟩,hd,eq⟩,adj⟩ := h x hx
  refine ⟨e y,⟨(e a,e b),?_,congrArg (Sym2.map e) eq⟩,by simpa [rename] using adj⟩
  change (e a,e b) ∈ boundaryDarts (f.map e)
  rw [map_boundaryDarts]
  exact List.mem_map.mpr ⟨_,hd,rfl⟩

private def listEmb : List V ↪ List W where
  toFun := List.map e
  inj' := List.map_injective_iff.mpr e.injective

private theorem packingSize_rename {faces : List (List V)} {c k} (feas : packingSize H faces c k) :
    packingSize J (faces.map (List.map e)) c k := by
  obtain ⟨M,S,pm,card,alt,sep⟩ := feas
  refine ⟨rename e M,S.map (listEmb e),perfect_rename e pm,(Finset.card_map _).trans card,?_,?_⟩
  · intro g hg
    obtain ⟨f,hf,rfl⟩ := Finset.mem_map.1 hg
    exact ⟨List.mem_map_of_mem (alt f hf).1,alternates_rename e (alt f hf).2⟩
  · intro hc f hf g hg diff w hw hw'
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.1 hf
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.1 hg
    obtain ⟨x,hx,rfl⟩ := List.mem_map.1 hw
    obtain ⟨y,hy,eq⟩ := List.mem_map.1 hw'
    exact sep hc _ ha _ hb (fun eq => diff (congrArg _ eq)) x hx (e.injective eq ▸ hy)

theorem packingSize_iso (faces : List (List V)) (c : Bool) (k : ℕ) :
    packingSize H faces c k ↔ packingSize J (faces.map (List.map e)) c k := by
  refine ⟨packingSize_rename e,fun h => ?_⟩
  have hh := packingSize_rename e.symm h
  simpa [List.map_map,Function.comp_def] using hh

variable [Fintype V] [DecidableEq V] [DecidableRel H.Adj]

theorem completeSize_input (P : PlaneInput H) (k : ℕ) :
    completeSize H k ↔ cfSize (toMap P (Fintype.equivFin V)) k :=
  (completeSize_iso (graphIso P _) _).trans (cfSize_iff _ _).symm

theorem packingSize_input (P : PlaneInput H) (c : Bool) (k : ℕ) :
    packingSize H P.faces c k ↔ faceSize (toMap P (Fintype.equivFin V)) c k :=
  (packingSize_iso (graphIso P _) _ _ _).trans (faceSize_iff _ _ _).symm

end HeZhang.FacialMap.GraphModel
#print axioms HeZhang.FacialMap.GraphModel.completeSize_input
#print axioms HeZhang.FacialMap.GraphModel.packingSize_input
