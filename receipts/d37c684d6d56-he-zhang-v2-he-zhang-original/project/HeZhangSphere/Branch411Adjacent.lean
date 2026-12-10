import HeZhangSphere.Branch411Peak
import HeZhangSphere.DualTriangles
import HeZhangSphere.Branch411Index
import HeZhangSphere.TriangleSupport

namespace HeZhang.FacialMap.Sphere.Branch411
open Site TriangleRoot
variable {n : Nat} {G : Map n} (P : Bipartition G) (o : Fin n)

def flatFace (q : Face G) :=
  ∀ x ∈ q.val, ∀ y ∈ q.val, triangleLevel P o x = triangleLevel P o y

def Port (q : Face G) (b : Fin n) := b ∈ q.val ∧ P.part b = false ∧
    ∃ v ∈ G.neighbors b, triangleLevel P o v ≠ triangleLevel P o b

noncomputable def port (q : Face G) : Fin n := by
  classical exact if h : ∃ b, Port P o q b then h.choose else o

noncomputable def completed : Finset (Edge G) := by
  classical exact Finset.univ.filter (fun e => e ∈ TriangleRoot.support P o ∨
    ∃ q : Face G, flatFace P o q ∧ atVertex (port P o q) e)

theorem sealed_star {U : Finset (Edge G)} {s : Face G → Bool}
    (closed : ∀ e ∈ U, s (tail P e) = true → s (head P e) = true)
    {x} (all : ∀ e : Edge G, atVertex x e → e ∈ U) {q : Face G} (xq : x ∈ q.val) :
    Strict s (s q) x := by
  classical
  let w := anchorPotential P (fun _ => 0) x
  have weight (e) : load P w e = if atVertex x e then 1 else 0 := by
    rw [show w = _ from rfl,anchor_load]; simp [load]
  have sealed := constant_on_support P w (fun e => by rw [weight]; split <;> decide) s
    (fun e pos => closed e (all e (by by_contra no; simp [weight,no] at pos)))
  intro g xg
  obtain ⟨v,tg,tq⟩ := common_edge_at_vertex (List.mem_toFinset.mp g.property)
    (List.mem_toFinset.mp q.property) xg xq
  let d := dartOf G (touch_adj (List.mem_toFinset.mp g.property) tg)
  have he (e : Edge G) (inc : atVertex x e) : s (left G e) = s (right G e) := by
    have h := sealed e (by simp [weight,inc])
    cases c : P.part (src G e) <;> simp [tail,head,c] at h <;> tauto
  have touchEq : s (faceOf G d) = s (faceOf G (reverseDart G d)) := by
    by_cases h : x < v
    · exact he ⟨d,h⟩ (Or.inl rfl)
    · exact (he ⟨reverseDart G d,lt_of_le_of_ne (le_of_not_gt h) (unequal G d).symm⟩ (Or.inr rfl)).symm
  have side {g : Face G} (t : Touch g.val x v) : s g = s (faceOf G d) := by
    rcases t with t|t
    · rw [(faceOf_eq G (d := d)).mpr t]
    · rw [←(faceOf_eq G (d := reverseDart G d)).mpr t]; exact touchEq.symm
  exact (side tg).trans (side tq).symm

private theorem bound_level {s : Face G → Bool} (hi : ∃ g, s g = true) (lo : ∃ g, s g = false)
    (ct : ConnectedSide (fun g => s g = true)) (cf : ConnectedSide (fun g => s g = false))
    (closed : ∀ e ∈ completed P o, s (tail P e) = true → s (head P e) = true)
    (white : P.part o = true) : ∃ k : Nat, BoundaryAt s (triangleLevel P o) (k+1) := by
  classical
  let f := fun x => (triangleLevel P o x : ℚ)
  have pos (e) : 0 ≤ load P f e := by rw [show load P f e = _ from unit_load P o white e]; split <;> decide
  have sealed := constant_on_support P f pos s (fun e h => closed e (Finset.mem_filter.mpr
    ⟨by simp,Or.inl (Finset.mem_filter.mpr ⟨by simp,h⟩)⟩))
  have flat (e) (d : s (left G e) ≠ s (right G e)) : f (src G e) = f (dst G e) := by
    by_contra no
    have sel : 0 < load P f e := by
      rw [show load P f e = _ from unit_load P o white e,if_neg (fun eq => no (congrArg Nat.cast eq))]
      decide
    have h := sealed e sel
    cases c : P.part (src G e) <;> simp [tail,head,c] at h <;> tauto
  obtain ⟨v,h⟩ := bond_boundary_value s f hi lo ct cf flat
  obtain ⟨e,d⟩ : ∃ e : Edge G, s (left G e) ≠ s (right G e) := by
    apply Classical.byContradiction
    intro no; push_neg at no
    obtain ⟨g,hg⟩ := hi; obtain ⟨t,ht⟩ := lo
    have := dual_connected G s no g t; simp_all
  let K := triangleLevel P o (src G e)
  have cut : BoundaryAt s (triangleLevel P o) K := fun a d' =>
    ⟨Nat.cast_injective (R := ℚ) (((h a d').1).trans (h e d).1.symm),
     Nat.cast_injective (R := ℚ) (((h a d').2).trans (h e d).1.symm)⟩
  have nonzero : K ≠ 0 := by
    intro z
    have atO {x} (h : triangleLevel P o x = 0) : x = o := by by_contra no; simp [triangleLevel,no] at h
    exact unequal G e.val ((atO ((cut e d).1.trans z)).trans (atO ((cut e d).2.trans z)).symm)
  obtain ⟨k,eq⟩ := Nat.exists_eq_succ_of_ne_zero nonzero
  rw [eq] at cut
  exact ⟨k,cut⟩

/-- Every adjacent two-square root in the (4,1,1) class has a completely
forcing support obtained by anchoring all its flat faces. This statement
does not presume either a cut exclusion or a cardinality of this support. -/
theorem adjacent_forcing {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 4) (qb : squares B = 1) (qc : squares C = 1)
    (white : P.part o = true) {i j : Face G} (oi : o ∈ i.val) (oj : o ∈ j.val)
    (ij : i ≠ j) (si : i.val.length = 4) (sj : j.val.length = 4) :
    forcing G (primalEdges G (completed P o)) := by
  classical
  by_contra fail
  obtain ⟨s,hi,lo,ct,cf,closed',zero⟩ := balanced_cut_of_not_forcing P _ fail
  have closed := fun e (he : e ∈ completed P o) => closed' e ((primalEdges_mem G).mpr he)
  obtain ⟨k,cut⟩ := bound_level P o hi lo ct cf closed white
  have root : Strict s (s i) o := strict_off_level cut (by simp [triangleLevel]) oi
  let c := !s i
  have nc : c ≠ s i := by dsimp [c]; cases s i <;> decide
  have bandCut := band_boundary P o cut
  let R := highPart (band P o) s c k
  have off {x} (nx : x ≠ o) (low : band P o x < k) {g : Face G} (xg : x ∈ g.val) :
      s g = s i := by
    have rad := triangle_inequality P o (MeshStep.radiusRev (P := P) xg)
    have hm := residue P o (center x)
    exact low_corner P o bandCut root (by unfold band at low; cases a : P.part x <;> simp [phase,a] at rad hm <;> omega)
  have highAt {g : Face G} (sg : s g = c) : ∃ x ∈ g.val, R x = true := by
    by_contra! no
    have atK (x) (xg : x ∈ g.val) : band P o x = k := by
      have nx : x ≠ o := fun h => nc (sg.symm.trans (root g (h ▸ xg)))
      apply le_antisymm
      · by_contra! high
        have pure := strict_off_level bandCut high.ne' xg
        have yes : R x = true := decide_eq_true ⟨high,sg ▸ pure⟩
        have h := no x xg; simp_all
      · exact le_of_not_gt (fun low => nc (sg.symm.trans (off nx low xg)))
    have levelK (x) (xg : x ∈ g.val) : triangleLevel P o x = k+1 := by
      have nx : x ≠ o := fun h => nc (sg.symm.trans (root g (h ▸ xg)))
      simpa only [triangleLevel,if_neg nx] using congrArg (·+1) (atK x xg)
    have flat : flatFace P o g := fun x xg y yg => (levelK x xg).trans (levelK y yg).symm
    have ex : ∃ b, Port P o g b := descent_port P o white oi oj ij si sj flat
    have chosen : Port P o g (port P o g) := by simpa [port,ex] using ex.choose_spec
    obtain ⟨bg,bb,v,bv,ne⟩ := chosen
    let b := port P o g
    have whole := sealed_star P closed (x := b) (fun e he => Finset.mem_filter.mpr ⟨by simp,Or.inr ⟨g,flat,he⟩⟩) bg
    obtain ⟨t,_,_,bt,vt,_⟩ := Fold.edge_faces bv
    have st := whole t bt
    by_cases vo : v = o
    · exact nc (sg.symm.trans (st.symm.trans (root t (vo ▸ vt))))
    have bne : b ≠ o := fun h => by change P.part b = false at bb; simp [h,white] at bb
    have choices := level_pair P o bv bb
    have vk : band P o v < k := by
      change band P o b = band P o v ∨ band P o b = band P o v+1 at choices
      change triangleLevel P o v ≠ triangleLevel P o b at ne
      have kb := atK b bg
      simp [triangleLevel,vo,bne] at ne
      unfold band at *; omega
    exact nc (sg.symm.trans (st.symm.trans (off vo vk vt)))
  have small := balanced_boundary_three P o white oi oj ij si sj bandCut root (zero _)
  change boundaryLength (G := G) R ≤ 3 at small
  obtain ⟨g,sg⟩ : ∃ g, s g = c := by cases h : s i <;> simp only [c,h,Bool.not_false,Bool.not_true] <;> assumption
  obtain ⟨x,xg,hx⟩ := highAt sg
  have rootOut {v} {g : Face G} (vg : v ∈ g.val) (og : o ∈ g.val) : R v = false := by
    cases h : R v with
    | false => rfl
    | true => exact False.elim (nc (((of_decide_eq_true h).2 g vg).symm.trans (root g og)))
  have ro : R o = false := rootOut oi oi
  have compLarge : largeShore (fun v => !R v) := by
    obtain ⟨v,ov⟩ := List.exists_mem_of_length_pos (show 0 < (G.neighbors o).length by rw [G.cubic]; decide)
    obtain ⟨t,_,_,ot,vt,_⟩ := Fold.edge_faces ov
    exact ⟨o,v,by simp [ro],by simp [rootOut vt ot],fun eq => (G.simple _).2 (eq ▸ ov)⟩
  have notEmpty : boundaryLength (G := G) R ≠ 0 := by
    intro e; have := empty_boundary_constant R e x o; simp_all
  have closedHigh (a b : Fin n) (ha : R a = true) (ab : b ∈ G.neighbors a) (hb : k+1 ≤ band P o b) : R b = true := by
    obtain ⟨t,_,_,ta,tb,_⟩ := Fold.edge_faces ab
    have st := (of_decide_eq_true ha).2 t ta
    exact decide_eq_true ⟨hb,st ▸ strict_off_level bandCut (by omega : band P o b ≠ k) tb⟩
  have mass := component_mass_of_order P (band P o) (fun a b ab bb => by
    rcases level_pair P o ab bb with h|h <;> unfold band <;> omega)
    (k+1) R (fun _ h => (of_decide_eq_true h).1) closedHigh
  have three : boundaryLength (G := G) R = 3 := by omega
  have single := three_boundary_small part ac bc cc qa qb qc R three
  have unique {y} (hy : R y = true) : y = x := by
    by_contra ne; exact single ⟨⟨y,x,hy,hx,ne⟩,compLarge⟩
  have only {y} (pure : Strict s c y) : y = x := by
    apply starFaces_unique
    intro t yt
    obtain ⟨v,vt,yes⟩ := highAt (pure t (Finset.mem_filter.mp yt).2)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,unique yes ▸ vt⟩
  have px := (of_decide_eq_true hx).2
  have eq (y) : Strict s c y ↔ y = x := ⟨only,fun he => he ▸ px⟩
  have z0 := zero c
  simp only [charge,eq] at z0
  have reduce : (∑ y : Fin n, if y = x then (if P.part y then (1 : ℤ) else -1) else 0) =
      (if P.part x then 1 else -1) := by simp
  rw [reduce] at z0; split at z0 <;> norm_num at z0

end HeZhang.FacialMap.Sphere.Branch411
#print axioms HeZhang.FacialMap.Sphere.Branch411.adjacent_forcing
