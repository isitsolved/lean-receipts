import HeZhangSphere.Branch411NineStartCycle
import HeZhangSphere.Branch222Orient

namespace HeZhang.FacialMap.Sphere.Branch411
open Branch600 Branch330

variable {n : ℕ} {G : Map n} (P : Bipartition G)

/-- Two dual faces joined by a gate of the specified rim. -/
def RimAdj (U : Finset (Edge G)) (g k : Face G) : Prop :=
  ∃ e ∈ U, (tail P e = g ∧ head P e = k) ∨ (head P e = g ∧ tail P e = k)

theorem RimAdj.symm {U g k} (edge : RimAdj P U g k) : RimAdj P U k g := by
  obtain ⟨e,eu,h⟩ := edge
  exact ⟨e,eu,h.elim (fun h => Or.inr ⟨h.2,h.1⟩) (fun h => Or.inl ⟨h.2,h.1⟩)⟩

theorem rimAdj_iff_sides {U g k} : RimAdj P U g k ↔
    g ≠ k ∧ ∃ e ∈ U, g ∈ sides e ∧ k ∈ sides e := by
  obtain ⟨c,proper⟩ := face_three_color G
  have separated (e : Edge G) : tail P e ≠ head P e := by
    cases pc : P.part (src G e)
    · simpa [tail,head,pc,ne_comm] using (show left G e ≠ right G e from fun eq => proper e (congrArg c eq))
    · simpa [tail,head,pc,ne_comm] using (show left G e ≠ right G e from fun eq => proper e (congrArg c eq))
  simp only [RimAdj]
  constructor
  · rintro ⟨e,eu,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact ⟨separated e,e,eu,by rw [main_sides P]; simp,by rw [main_sides P]; simp⟩
    · exact ⟨(separated e).symm,e,eu,by rw [main_sides P]; simp,by rw [main_sides P]; simp⟩
  · rintro ⟨ne,e,eu,hg,hk⟩
    simp only [main_sides P,Finset.mem_insert,Finset.mem_singleton] at hg hk
    refine ⟨e,eu,?_⟩
    rcases hg with rfl|rfl <;> rcases hk with rfl|rfl
    · contradiction
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inr ⟨rfl,rfl⟩
    · contradiction

/-- The actual nine gates form a cyclically colored successor permutation.
Any two same-color rim faces which do not lie on rim triangles are
joined by an arc of length three. -/
theorem rim_short_arc {U : Finset (Edge G)} (nine : U.card = 9)
    (deg : ∀ g : Face G,
      (U.filter (fun e => tail P e = g)).card = (U.filter (fun e => head P e = g)).card ∧
      (U.filter (fun e => tail P e = g)).card ≤ 1)
    (c : Face G → ZMod 3) (proper : ∀ e, c (left G e) ≠ c (right G e))
    {a b : Face G} (ab : a ≠ b) (same : c a = c b)
    (am : ∃ g, RimAdj P U a g) (bm : ∃ g, RimAdj P U b g)
    (noA : ∀ g k, g ≠ k → RimAdj P U a g → RimAdj P U a k → ¬ RimAdj P U g k)
    (noB : ∀ g k, g ≠ k → RimAdj P U b g → RimAdj P U b k → ¬ RimAdj P U g k) :
    ∃ g k, RimAdj P U a g ∧ RimAdj P U g k ∧ RimAdj P U k b := by
  classical
  let W := U.image (tail P)
  have head_mem {e : Edge G} (eu : e ∈ U) : head P e ∈ W := by
    have m : e ∈ U.filter (fun z => head P z = head P e) := by simp [eu]
    have pos := Finset.card_pos.mpr ⟨e,m⟩
    rw [←(deg (head P e)).1] at pos
    obtain ⟨z,hz⟩ := Finset.card_pos.mp pos
    obtain ⟨zu,ze⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_image.mpr ⟨z,zu,ze⟩
  let tt (e : ↥U) : ↥W := ⟨tail P e.val,Finset.mem_image.mpr ⟨e.val,e.property,rfl⟩⟩
  let hh (e : ↥U) : ↥W := ⟨head P e.val,head_mem e.property⟩
  have ti : Function.Injective tt := by
    intro e f eq
    have ef : tail P e.val = tail P f.val := congrArg Subtype.val eq
    apply Subtype.ext
    exact Finset.card_le_one_iff.mp (deg (tail P f.val)).2
      (Finset.mem_filter.mpr ⟨e.property,ef⟩) (Finset.mem_filter.mpr ⟨f.property,rfl⟩)
  have hi : Function.Injective hh := by
    intro e f eq
    have ef : head P e.val = head P f.val := congrArg Subtype.val eq
    have le := (deg (head P f.val)).2
    rw [(deg (head P f.val)).1] at le
    apply Subtype.ext
    exact Finset.card_le_one_iff.mp le
      (Finset.mem_filter.mpr ⟨e.property,ef⟩) (Finset.mem_filter.mpr ⟨f.property,rfl⟩)
  have ts : Function.Surjective tt := by
    intro g
    obtain ⟨e,eu,eg⟩ := Finset.mem_image.mp g.property
    exact ⟨⟨e,eu⟩,Subtype.ext eg⟩
  have hs : Function.Surjective hh := by
    intro g
    obtain ⟨e,eu,eg⟩ := Finset.mem_image.mp g.property
    have m : e ∈ U.filter (fun z => tail P z = g.val) := Finset.mem_filter.mpr ⟨eu,eg⟩
    have pos := Finset.card_pos.mpr ⟨e,m⟩
    rw [(deg g.val).1] at pos
    obtain ⟨d,hd⟩ := Finset.card_pos.mp pos
    obtain ⟨du,dg⟩ := Finset.mem_filter.mp hd
    exact ⟨⟨d,du⟩,Subtype.ext dg⟩
  let T := Equiv.ofBijective tt ⟨ti,ts⟩
  let H := Equiv.ofBijective hh ⟨hi,hs⟩
  let next := T.symm.trans H
  let C (g : ↥W) := c g.val
  have W9 : Fintype.card ↥W = 9 := by
    rw [←Fintype.card_congr T,Fintype.card_coe,nine]
  obtain ⟨delta,dn,cyclic⟩ := Branch222.cyclic_order P c proper
  have step (g : ↥W) : C (next g) = C g + -delta := by
    let e := T.symm g
    have tailEq : tail P e.val = g.val := congrArg Subtype.val (T.apply_symm_apply g)
    have info := cyclic e.val
    rw [tailEq] at info
    change c (head P e.val) = c g.val + -delta
    linear_combination -info
  have arc (g : ↥W) : RimAdj P U g.val (next g).val := by
    let e := T.symm g
    exact ⟨e.val,e.property,Or.inl ⟨congrArg Subtype.val (T.apply_symm_apply g),rfl⟩⟩
  have member {v w : Face G} (adj : RimAdj P U v w) : v ∈ W := by
    rcases adj with ⟨e,eu,⟨eq,_⟩|⟨eq,_⟩⟩
    · exact Finset.mem_image.mpr ⟨e,eu,eq⟩
    · exact eq ▸ head_mem eu
  have nontri (v : ↥W)
      (no : ∀ g k, g ≠ k → RimAdj P U v.val g → RimAdj P U v.val k → ¬ RimAdj P U g k) :
      next (next (next v)) ≠ v := by
    intro close
    have left := arc v
    have mid := arc (next v)
    have right := arc (next (next v))
    rw [close] at right
    have ne := (rimAdj_iff_sides P).mp mid |>.1
    exact no _ _ ne left right.symm mid
  obtain ⟨a',ta⟩ : ∃ a' : ↥W, a'.val = a := ⟨⟨a,am.elim (fun _ => member)⟩,rfl⟩
  obtain ⟨b',tb⟩ : ∃ b' : ↥W, b'.val = b := ⟨⟨b,bm.elim (fun _ => member)⟩,rfl⟩
  subst a b
  have distinct : a' ≠ b' := fun eq => ab (congrArg Subtype.val eq)
  rcases nine_three_edge_arc W9 next C (neg_ne_zero.mpr dn) step distinct same
      (nontri a' noA) (nontri b' noB) with go|back
  · refine ⟨(next a').val,(next (next a')).val,arc a',arc (next a'),?_⟩
    have last := arc (next (next a'))
    rwa [go] at last
  · refine ⟨(next (next b')).val,(next b').val,?_,(arc (next b')).symm,(arc b').symm⟩
    have last := (arc (next (next b'))).symm
    rwa [back] at last

end HeZhang.FacialMap.Sphere.Branch411
#print axioms HeZhang.FacialMap.Sphere.Branch411.rim_short_arc
