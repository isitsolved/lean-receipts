import HeZhangSphere.CutBudget

namespace HeZhang.FacialMap.Sphere.Branch222

variable {n : ℕ} {G : Map n}

private def shore (P : Bipartition G) (b : Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun x => P.part x = b)

private theorem shore_card (P : Bipartition G) (M : Perfect G) (order : n = 8) (b : Bool) :
    (shore P b).card = 4 := by
  classical
  have transport (b : Bool) : (shore P b).image M.mate = shore P (!b) := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      simpa [shore,P.cross _ _ (M.adjacent y),(Finset.mem_filter.mp hy).2]
    · intro hx
      refine Finset.mem_image.mpr ⟨M.mate x,?_,M.invol x⟩
      simp [shore,P.cross _ _ (M.adjacent x),(Finset.mem_filter.mp hx).2]
  have sizes := congrArg Finset.card (transport false)
  rw [Finset.card_image_of_injective _ (Function.LeftInverse.injective M.invol)] at sizes
  have sum := Finset.filter_card_add_filter_neg_card_eq_card (s := (Finset.univ : Finset (Fin n)))
      (fun x => P.part x = false)
  simp only [Bool.not_eq_false,Finset.card_univ,Fintype.card_fin] at sum
  change (shore P false).card + (shore P true).card = n at sum
  change (shore P false).card = (shore P true).card at sizes
  cases b <;> omega

/-- In a cubic bipartite graph with four vertices on either shore each vertex
has a unique non-neighbour on the opposite shore. -/
private theorem antipode (P : Bipartition G) (M : Perfect G) (order : n = 8) (x : Fin n) :
    ∃! y, P.part y = !P.part x ∧ y ∉ G.neighbors x := by
  let side := shore P (!P.part x)
  let near := (G.neighbors x).toFinset
  have sub : near ⊆ side := fun y hy =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,P.cross _ _ (List.mem_toFinset.mp hy)⟩
  have card : (side \ near).card = 1 := by
    rw [Finset.card_sdiff sub,shore_card P M order,List.toFinset_card_of_nodup (G.simple x).1,G.cubic]
  obtain ⟨y,one⟩ := Finset.card_eq_one.mp card
  have test (z) : (P.part z = !P.part x ∧ z ∉ G.neighbors x) ↔ z = y := by
    have h := Finset.ext_iff.mp one z
    simpa [side,near,shore] using h
  exact ⟨y,(test y).mpr rfl,fun z hz => (test z).mp hz⟩

private def star (G : Map n) (x : Fin n) := (G.neighbors x).map (edge x)

private theorem edge_ends {x y a b : Fin n} (e : edge x y = edge a b) :
    (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  unfold edge at e
  split at e <;> split at e <;> simp_all

private theorem two_stars (x p : Fin n) (apart : p ∉ G.neighbors x) (diff : x ≠ p)
    (forced : forcing G (star G x ++ star G p)) : cfSize G 6 := by
  have nd (v : Fin n) : (star G v).Nodup :=
    (G.simple v).1.map (fun _ _ h => by rcases edge_ends h with h|h <;> simp_all)
  refine ⟨_,List.nodup_append.mpr ⟨nd _,nd _,?_⟩,by simp [star,G.cubic],?_,forced⟩
  · intro e he hf
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp he
    obtain ⟨v,_,eq⟩ := List.mem_map.mp hf
    rcases edge_ends eq with h|h
    · exact diff h.1.symm
    · exact apart (h.1.symm ▸ hu)
  · intro e he
    have valid (v : Fin n) (he : e ∈ star G v) : e.1 < e.2 ∧ e.2 ∈ G.neighbors e.1 := by
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp he
      have ne : v ≠ u := fun h => (G.simple _).2 (h ▸ hu)
      unfold edge
      split <;> simp_all [G.symmetric _ _ hu] <;> omega
    exact (List.mem_append.mp he).elim (valid _) (valid _)


private theorem agree_on_shore (P : Bipartition G) (base : Perfect G) (order : n = 8)
    {x p : Fin n} (opp : P.part p = !P.part x) (apart : p ∉ G.neighbors x)
    (M N : Perfect G) (fx : N.mate x = M.mate x) (fp : N.mate p = M.mate p)
    {u : Fin n} (same : P.part u = P.part x) : N.mate u = M.mate u := by
  classical
  by_contra diff
  let a := M.mate u
  let b := N.mate u
  let v := M.mate b
  let w := N.mate a
  have ab : a ≠ b := Ne.symm diff
  have ma : M.mate a = u := M.invol u
  have nb : N.mate b = u := N.invol u
  have mv : M.mate v = b := M.invol b
  have nw : N.mate w = a := N.invol a
  have mi := Function.LeftInverse.injective M.invol
  have ni := Function.LeftInverse.injective N.invol
  have ux : u ≠ x := fun h => diff (h ▸ fx)
  have mp : M.mate (M.mate p) = p := M.invol p
  have np : N.mate (M.mate p) = p := fp ▸ N.invol p
  have up : u ≠ M.mate p := fun h => diff (by rw [h,np,mp])
  have ap : a ≠ p := fun h => up (ma ▸ congrArg M.mate h)
  have bp : b ≠ p := fun h => up (nb ▸ (congrArg N.mate h).trans fp)
  have vx : v ≠ x := by
    intro h
    have eq : N.mate x = b := fx.trans (h ▸ mv)
    exact ux (ni eq.symm)
  have wx : w ≠ x := by
    intro h
    have eq : M.mate x = a := fx.symm.trans (h ▸ nw)
    exact ux (mi eq.symm)
  have vp : v ≠ M.mate p := fun h => bp (mv ▸ (congrArg M.mate h).trans mp)
  have wp : w ≠ M.mate p := fun h => ap (nw ▸ (congrArg N.mate h).trans np)
  have xp : x ≠ M.mate p := fun h => apart ((h.symm ▸ M.invol p) ▸ M.adjacent x)
  have uv : u ≠ v := fun h => ab ((congrArg M.mate h).trans mv)
  have uw : u ≠ w := fun h => ab ((congrArg N.mate h).trans nw).symm
  have colors (T : Perfect G) (i : Fin n) : P.part (T.mate i) = !P.part i := P.cross _ _ (T.adjacent i)
  have cv : P.part v = P.part x := by simp [v,b,colors,same]
  have cw : P.part w = P.part x := by simp [w,a,colors,same]
  have vw : v = w := by
    by_contra ne
    let rows := [x,M.mate p,u,v,w]
    have nd : rows.Nodup := by simp [rows,xp,Ne.symm ux,Ne.symm vx,Ne.symm wx,Ne.symm up,
      Ne.symm vp,Ne.symm wp,uv,uw,ne]
    have sub : rows.toFinset ⊆ shore P (P.part x) := by
      intro z hz
      simp [rows] at hz
      rcases hz with rfl|rfl|rfl|rfl|rfl <;> simp [shore,colors,opp,same,cv,cw]
    have bound := Finset.card_le_card sub
    rw [List.toFinset_card_of_nodup nd,shore_card P base order] at bound
    exact (by decide : ¬5 ≤ 4) bound
  have antip {i j} (h : P.part j = !P.part i) (absent : j ∉ G.neighbors i)
      {k} (hc : P.part k = !P.part i) (ne : k ≠ j) : k ∈ G.neighbors i := by
    by_contra no
    exact ne ((antipode P base order i).unique ⟨hc,no⟩ ⟨h,absent⟩)
  have rev : x ∉ G.neighbors p := fun h => apart (G.symmetric _ _ h)
  have pu : p ∈ G.neighbors u := G.symmetric _ _ (antip (by simp [opp]) rev (by simp [opp,same]) ux)
  have pv : p ∈ G.neighbors v := G.symmetric _ _ (antip (by simp [opp]) rev (by simp [opp,cv]) vx)
  have va : a ∈ G.neighbors v := by rw [vw,←nw]; exact N.adjacent w
  have vb : b ∈ G.neighbors v := mv ▸ M.adjacent v
  let triple := [a,b,p]
  have exhaust (z : Fin n) (ha : a ∈ G.neighbors z) (hb : b ∈ G.neighbors z)
      (hp : p ∈ G.neighbors z) : (G.neighbors z).toFinset = triple.toFinset := by
    apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro i hi; apply List.mem_toFinset.mpr; simp [triple] at hi; rcases hi with rfl|rfl|rfl <;> assumption
    · have nd : triple.Nodup := by simp [triple,ab,ap,bp]
      rw [List.toFinset_card_of_nodup nd,List.toFinset_card_of_nodup (G.simple z).1,G.cubic]
      exact Nat.le_refl 3
  have twin := (exhaust u (M.adjacent u) (N.adjacent u) pu).trans (exhaust v va vb pv).symm
  obtain ⟨d,⟨cd,du⟩,_⟩ := antipode P base order u
  have dv : d ∉ G.neighbors v := by simpa [←List.mem_toFinset,←twin] using du
  apply uv
  apply (antipode P base order d).unique
  · exact ⟨by simp [cd],fun h => du (G.symmetric _ _ h)⟩
  · exact ⟨by simp [cd,same,cv],fun h => dv (G.symmetric _ _ h)⟩

/-- The two complete vertex stars at opposite non-neighbours fix a matching
on both shores. The given face partition supplies a perfect matching. -/
theorem six_faces {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (six : G.faces.length = 6) : cfSize G (2*A.length+B.length) := by
  have ia := color_incidence G A (fun f hf => part.mem_iff.mp (by simp [hf])) ac
  have ib := color_incidence G B (fun f hf => part.mem_iff.mp (by simp [hf])) bc
  have ic := color_incidence G C (fun f hf => part.mem_iff.mp (by simp [hf])) cc
  have sum := part.length_eq
  simp only [List.length_append] at sum
  have order : n = 8 := by omega
  rw [show 2*A.length+B.length = 6 by omega]
  obtain ⟨P⟩ := bipartition G
  obtain ⟨base,_,_⟩ := color_pair_matching part ac bc cc
  let x : Fin n := ⟨0,by omega⟩
  obtain ⟨p,⟨opp,apart⟩,_⟩ := antipode P base order x
  have ne : x ≠ p := by
    intro eq
    rw [←eq] at opp
    cases h : P.part x <;> simp [h] at opp
  apply two_stars x p apart ne
  intro M N agree u
  have fx := agree x (List.mem_append_left _ (List.mem_map.mpr ⟨_,M.adjacent x,rfl⟩))
  have fp := agree p (List.mem_append_right _ (List.mem_map.mpr ⟨_,M.adjacent p,rfl⟩))
  by_cases same : P.part u = P.part x
  · exact agree_on_shore P base order opp apart M N fx fp same
  · apply agree_on_shore P base order (x := p) (p := x) (by simp [opp])
      (fun h => apart (G.symmetric _ _ h)) M N fp fx
    cases h : P.part x <;> cases hu : P.part u <;> simp_all

#print axioms six_faces
end HeZhang.FacialMap.Sphere.Branch222
