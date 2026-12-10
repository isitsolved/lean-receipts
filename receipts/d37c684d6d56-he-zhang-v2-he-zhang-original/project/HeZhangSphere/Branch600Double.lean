import HeZhangSphere.Branch600Quota
import HeZhangSphere.Branch222Layers

namespace HeZhang.FacialMap.Sphere.Branch600
open Fold
variable {n : Nat} {G : Map n} {A B C : List (List (Fin n))}
variable (part : (A ++ B ++ C).Perm G.faces)
variable (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
variable (qa : squares A = 6) (qb : squares B = 0) (qc : squares C = 0)

include part ac bc cc qa qb qc

/-- The original support costs three edges per unit of the common class
load. Each empty B-corner reduces the budget used by three. -/
theorem raw_budget (P : Bipartition G) (r : Face G) (ra : r.val ∈ A) (sq : r.val.length = 4) :
    (Finset.univ.filter (selected P r)).card + 4 + 3 * slots P r 0 B = 2*A.length+B.length := by
  have am (f) (hf : f ∈ A) := part.mem_iff.mp (show f ∈ A ++ B ++ C by simp [hf])
  have bm (f) (hf : f ∈ B) := part.mem_iff.mp (show f ∈ A ++ B ++ C by simp [hf])
  have cm (f) (hf : f ∈ C) := part.mem_iff.mp (show f ∈ A ++ B ++ C by simp [hf])
  have a := cover_arity P r am ac
  have b := cover_arity P r bm bc
  have c := cover_arity P r cm cc
  have h := Branch222.support_card_eq_sum P r
  have sum : (∑ q : Face G, arity P r q) = (G.faces.map (faceArity P r)).sum := by
    have same (q : Face G) : arity P r q = faceArity P r q.val := by
      simp [faceArity,List.mem_toFinset.mp q.property]
    simp_rw [same]
    rw [Finset.sum_coe_sort G.faces.toFinset (faceArity P r),List.sum_toFinset _ (faces_nodup G)]
  rw [sum,← (part.map (faceArity P r)).sum_eq,List.map_append,List.map_append,List.sum_append,List.sum_append] at h
  have ⟨_,_,empty,_⟩ := zero_slot_quota P r part ac bc cc qa qb qc ra sq
  have sizes := quota_geometry part ac bc cc qa qb qc
  have occ : (B.map (faceArity P r)).sum + slots P r 0 B = B.length + slots P r 2 B := by
    exact occupancy P r (fun f hf => by
      simpa [faceArity,bm f hf] using arity_le_two P r sq ⟨f,List.mem_toFinset.mpr (bm f hf)⟩)
  omega

/-- For the actual input classes choose a square source and a distinct
source-colored integer peak. Complete both stars on the original levels.
The cardinality and the balanced short-shore conclusion refer to this same U. -/
theorem double_anchor :
    ∃ (P : Bipartition G) (r q : Face G) (U : Finset (Edge G)),
      r.val ∈ A ∧ r.val.length = 4 ∧ q.val ∈ A ∧ q ≠ r ∧ arity P r q = 0 ∧
      Finset.univ.filter (selected P r) ⊆ U ∧
      U.card = (Finset.univ.filter (selected P r)).card + 4 ∧
      U.card + 3 * slots P r 0 B = 2*A.length + B.length ∧
      (∃ x ∈ r.val, ∃ a d base, base ∈ U ∧ atVertex x a ∧ atVertex x d ∧ atVertex x base ∧
        a ∈ U ∧ d ∈ U ∧ a ≠ d ∧ ¬selected P r a ∧ ¬selected P r d ∧ selected P r base) ∧
      (∃ x ∈ q.val, ∃ a d base, base ∈ U ∧ atVertex x a ∧ atVertex x d ∧ atVertex x base ∧
        a ∈ U ∧ d ∈ U ∧ a ≠ d ∧ ¬selected P r a ∧ ¬selected P r d ∧ selected P r base) ∧
      (¬forcing G (primalEdges G U) → ∃ (s : Face G → Bool) (k : Nat),
        (∃ f, s f = true) ∧ (∃ f, s f = false) ∧ ConnectedSide (fun f => s f = true) ∧
        ConnectedSide (fun f => s f = false) ∧
        (∀ e ∈ U, s (tail P e) = true → s (head P e) = true) ∧ BoundaryAt s (level P r) k ∧
        boundaryLength (G := G) (highShore P r s k) ≤ 6 ∧ ∀ b, charge P s b = 0) := by
  classical
  obtain ⟨P⟩ := bipartition G
  obtain ⟨_,_,_,r,ra,sq⟩ := quota_geometry part ac bc cc qa qb qc
  have quota := (zero_slot_quota P r part ac bc cc qa qb qc ra sq).1
  let holes := A.filter (fun f => faceArity P r f == 0)
  have card : 2 ≤ holes.length := by
    change 2 ≤ (List.filter _ A).length
    rw [←List.countP_eq_length_filter]
    change 2 ≤ slots P r 0 A
    omega
  have nd := part.nodup_iff.mpr (faces_nodup G)
  have ha := (List.pairwise_append.mp (List.pairwise_append.mp nd).1).1
  obtain ⟨f,hf,ne⟩ : ∃ f ∈ holes, f ≠ r.val := by
    by_contra! single
    have le := packing_length holes [r.val] (ha.filter _) (fun f hf => by simp [single f hf])
    simp at le
    omega
  obtain ⟨fa,fz⟩ := List.mem_filter.mp hf
  let q : Face G := ⟨f,List.mem_toFinset.mpr (part.mem_iff.mp (by simp [fa]))⟩
  have qr : q ≠ r := fun e => ne (congrArg Subtype.val e)
  have zero : arity P r q = 0 := by simpa [faceArity, List.mem_toFinset.mp q.property,q] using fz
  let old := Finset.univ.filter (selected P r)
  obtain ⟨x,a,d,base,xr,_,ax,dx,bx,bs,ma,md,ad,size⟩ := square_anchor P r sq
  obtain ⟨y,i,j,t,yq,_,iy,jy,ty,ts,mi,mj,ij,iq,iq',jq,jq'⟩ :=
    peak_anchor P r (classColor A B) (classColor_proper part ac bc cc) qr
      (by simp [classColor,q,fa,ra]) zero
  have xout : x ∉ q.val := fun h => qr (Subtype.ext (common_vertex_unique (cover_separates ac) fa ra h xr))
  have outside {e : Edge G} (xe : atVertex x e) {k : Edge G} (sk : src G k ∈ q.val)
      (dk : dst G k ∈ q.val) : k ≠ e := by
    rintro rfl
    rcases xe with h|h <;> exact xout (by simpa [←h] using ‹_›)
  have ia := outside ax iq iq'
  have id' := outside dx iq iq'
  have ja := outside ax jq jq'
  have jd := outside dx jq jq'
  let U := insert i (insert j (insert a (insert d old)))
  have inc : old ⊆ U := by intro e h; simp [U,h]
  change base ∈ old at bs
  change t ∈ old at ts
  change i ∉ old at mi
  change j ∉ old at mj
  change (insert a (insert d old)).card = old.card + 2 at size
  have sz : U.card = old.card + 4 := by
    have noJ : j ∉ insert a (insert d old) := by simp [ja,jd,mj]
    have noI : i ∉ insert j (insert a (insert d old)) := by simp [ij,ia,id',mi]
    simp [U,Finset.card_insert_of_not_mem,noI,noJ,size,Nat.add_assoc]
  have budget := raw_budget part ac bc cc qa qb qc P r ra sq
  change old.card + 4 + _ = _ at budget
  refine ⟨P,r,q,U,ra,sq,fa,qr,zero,inc,sz,by omega,?_,?_,?_⟩
  · exact ⟨x,xr,a,d,base,inc bs,ax,dx,bx,by simp [U],by simp [U],ad,
      by simpa using ma,by simpa using md,(Finset.mem_filter.mp bs).2⟩
  · exact ⟨y,yq,i,j,t,inc ts,iy,jy,ty,by simp [U],by simp [U],ij,
      by simpa [old] using mi,by simpa [old] using mj,(Finset.mem_filter.mp ts).2⟩
  · exact short_obstruction_of_failure P r sq U (fun e h => inc (Finset.mem_filter.mpr ⟨by simp,h⟩))

end HeZhang.FacialMap.Sphere.Branch600

#print axioms HeZhang.FacialMap.Sphere.Branch600.double_anchor
