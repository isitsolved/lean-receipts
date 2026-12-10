import HeZhangSphere.GraphMatching

namespace HeZhang.FacialMap.GraphModel
variable {n : ℕ} {G : Map n}

def completeSize {V : Type*} (H : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ S : Finset (Sym2 V), S.card = k ∧ (↑S : Set _) ⊆ H.edgeSet ∧ complete (H := H) S

private def pairEmb : Sym2 (Fin n) ↪ Fin n × Fin n where
  toFun := sortedPair
  inj' a b e := (sym_sorted a).symm.trans ((e ▸ rfl : s((sortedPair a).1,(sortedPair a).2) =
    s((sortedPair b).1,(sortedPair b).2)).trans (sym_sorted b))

private theorem sorted_order (e : Sym2 (Fin n)) (h : e ∈ (graph G).edgeSet) :
    (sortedPair e).1 < (sortedPair e).2 ∧ (sortedPair e).2 ∈ G.neighbors (sortedPair e).1 := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    change b ∈ G.neighbors a at h
    have ne : a ≠ b := by rintro rfl; exact (G.simple a).2 h
    change (edge a b).1 < (edge a b).2 ∧ (edge a b).2 ∈ G.neighbors (edge a b).1
    unfold edge
    split
    · rename_i hab; exact ⟨lt_of_le_of_ne hab ne,h⟩
    · rename_i hab; exact ⟨lt_of_not_ge hab,G.symmetric _ _ h⟩

private def forget (d : Fin n × Fin n) : Sym2 (Fin n) := s(d.1,d.2)

private theorem sort_forget {d : Fin n × Fin n} (h : d.1 < d.2) :
    sortedPair (forget d) = d := by
  change edge d.1 d.2 = d
  simp [edge,h.le]

theorem cfSize_iff (G : Map n) (k : ℕ) : cfSize G k ↔ completeSize (graph G) k := by
  classical
  constructor
  · rintro ⟨s,nd,len,ord,forces⟩
    let S := s.toFinset.image forget
    have membership (e : Sym2 (Fin n)) : e ∈ S ↔ sortedPair e ∈ s := by
      constructor
      · rintro he
        obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp he
        rw [sort_forget (ord _ (List.mem_toFinset.mp hd)).1]
        exact List.mem_toFinset.mp hd
      · intro he
        exact Finset.mem_image.mpr ⟨sortedPair e,List.mem_toFinset.mpr he,sym_sorted e⟩
    refine ⟨S,?_,?_,?_⟩
    · refine (Finset.card_image_iff.mpr ?_).trans ((List.toFinset_card_of_nodup nd).trans len)
      intro a ha b hb eq
      exact (sort_forget (ord _ (List.mem_toFinset.mp ha)).1).symm.trans
        ((congrArg sortedPair eq).trans (sort_forget (ord _ (List.mem_toFinset.mp hb)).1))
    · intro e he
      have hd := (ord _ ((membership _).1 he)).2
      rw [← sym_sorted e]
      exact hd
    · have same : (↑S : Set _) = {e | sortedPair e ∈ s} := Set.ext membership
      rw [same]
      exact (forcing_iff s).mp forces
  · rintro ⟨S,card,sub,forces⟩
    let s := (S.map pairEmb).toList
    have mem (d : Fin n × Fin n) : d ∈ s ↔ ∃ e ∈ S, sortedPair e = d := by
      simp [s,Finset.mem_map,pairEmb]
    refine ⟨s,Finset.nodup_toList _,by simpa [s] using card,?_,(forcing_iff s).2 ?_⟩
    · intro d hd
      obtain ⟨e,he,rfl⟩ := (mem d).1 hd
      exact sorted_order _ (sub he)
    · have same : {e | sortedPair e ∈ s} = (↑S : Set _) := by
        ext e
        change sortedPair e ∈ s ↔ e ∈ S
        rw [mem]
        constructor
        · rintro ⟨w,hw,eq⟩
          exact (pairEmb.injective eq : w = e) ▸ hw
        · exact fun he => ⟨e,he,rfl⟩
      rwa [same]

/-- Unordered edges of the face boundary, including its closing edge. -/
def rimEdges {V : Type*} (f : List V) : Set (Sym2 V) :=
  {e | ∃ d ∈ f.zip (f.rotateLeft 1), s(d.1,d.2) = e}

/-- The intersection with the rim saturates every vertex of the face. -/
def alternates {V : Type*} {H : SimpleGraph V} (M : H.Subgraph) (f : List V) : Prop :=
  ∀ x ∈ f, ∃ y, s(x,y) ∈ rimEdges f ∧ M.Adj x y

theorem alternating_iff (M : Perfect G) (f : List (Fin n)) :
    alternating M f ↔ alternates (submatching M).val f := by
  constructor
  · intro h x hx
    obtain ⟨d,hd,left|right⟩ := h x hx
    · exact ⟨M.mate x,⟨d,hd,by rw [left.1,left.2]⟩,rfl⟩
    · exact ⟨M.mate x,⟨d,hd,by rw [right.1,right.2,Sym2.eq_swap]⟩,rfl⟩
  · intro h x hx
    obtain ⟨y,⟨d,hd,eq⟩,hm⟩ := h x hx
    change M.mate x = y at hm
    subst y
    refine ⟨d,hd,?_⟩
    rcases d with ⟨a,b⟩
    simpa [Sym2.eq,Sym2.rel_iff',Prod.mk.injEq,Prod.swap_prod_mk,and_comm] using eq

def packingSize {V : Type*} (H : SimpleGraph V) (faces : List (List V)) (clar : Bool)
    (k : ℕ) : Prop :=
  ∃ (M : H.Subgraph) (fs : Finset (List V)), M.IsPerfectMatching ∧ fs.card = k ∧
    (∀ f ∈ fs, f ∈ faces ∧ alternates M f) ∧
    (clar = true → ∀ f ∈ fs, ∀ g ∈ fs, f ≠ g → ∀ x ∈ f, x ∉ g)

theorem faceSize_iff (G : Map n) (clar : Bool) (k : ℕ) :
    faceSize G clar k ↔ packingSize (graph G) G.faces clar k := by
  classical
  constructor
  · rintro ⟨M,fs,nd,len,alt,sep⟩
    refine ⟨(submatching M).val,fs.toFinset,(submatching M).property,
      (List.toFinset_card_of_nodup nd).trans len,?_,?_⟩
    · intro f hf
      have h := alt f (List.mem_toFinset.mp hf)
      exact ⟨h.1,(alternating_iff _ _).1 h.2⟩
    · intro c
      intro f hf g hg ne
      exact (sep c).set_pairwise (fun _ _ h x hx hy => h x hy hx)
        (List.mem_toFinset.mp hf) (List.mem_toFinset.mp hg) ne
  · rintro ⟨M,fs,pm,card,alt,sep⟩
    let m : Matching G := ⟨M,pm⟩
    have hm : (submatching (mateOf m)).val = M :=
      congrArg Subtype.val ((matchingEquiv G).apply_symm_apply m)
    refine ⟨mateOf m,fs.toList,fs.nodup_toList,by simpa using card,?_,?_⟩
    · intro f hf
      have h := alt f (Finset.mem_toList.mp hf)
      exact ⟨h.1,(alternating_iff _ _).2 (hm ▸ h.2)⟩
    · intro c
      apply List.Pairwise.imp_of_mem _ fs.nodup_toList
      intro f g hf hg ne
      exact sep c f (Finset.mem_toList.mp hf) g (Finset.mem_toList.mp hg) ne

end HeZhang.FacialMap.GraphModel
#print axioms HeZhang.FacialMap.GraphModel.cfSize_iff
#print axioms HeZhang.FacialMap.GraphModel.faceSize_iff
