import HeZhangSphere.Split222SimultaneousToggle
import HeZhangSphere.Branch222FractionalCutTrace

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600
open private Branch222.RelayWalk.join from HeZhangSphere.Branch222FractionalCutTrace
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- Half-walks along the original descent use no A faces at the
terminal height besides their own terminal. -/
theorem descent_half_walk {k : ℕ} {q : Face G} {f : Fin n → ℚ}
    (rep : Branch411.Repaired P r k q f)
    {c : Face G → ZMod 3} (proper : ∀ e, c (left G e) ≠ c (right G e))
    (root : c r = 0) {j : ZMod 3} (jne : j ≠ 0) :
    c q = 0 ∧ ∃ vs es, RelayWalk P r c 0 j r q vs es ∧ vs.Nodup ∧
      ∀ x ∈ vs, height P r (corner x) ≤ height P r (corner q) ∧
        (c x = 0 → x = q ∨ height P r (corner x) < height P r (corner q)) := by
  classical
  induction rep with
  | root => exact ⟨root,_,_,.nil _,by simp,by simp⟩
  | @extend k p u q z f rep fan arr ih =>
    obtain ⟨p0,vs,es,walk,nd,low⟩ := ih
    have q0 := (Branch411.arrival_color P r c proper fan arr).trans root
    have rise := arr.unitRise
    have other : j ≠ c r := root ▸ jne
    obtain ⟨_,m,e,d,mj,eside,dside,un,old⟩ := arrival_relay P r fan arr c proper other
    have mq : m ≠ q := fun eq => jne (mj.symm.trans ((congrArg c eq).trans q0))
    have qm := Branch330.selected_at_height P r old (g := q) (by simp [dside])
    have mm := Branch330.selected_at_height P r old (g := m) (by simp [dside])
    have mH := mm.trans qm.symm
    let step : RelayWalk P r c 0 j p q [p,m,q] [e,d] :=
      .cons eside (.inl ⟨p0,mj,un⟩)
        (.cons (by simpa [Finset.pair_comm] using dside) (.inr ⟨mj,q0,old⟩) (.nil _))
    have mNew : m ∉ vs := by intro on; have := (low m on).1; omega
    have qNew : q ∉ vs := by intro on; have := (low q on).1; omega
    refine ⟨q0,vs ++ [m,q],es ++ [e,d],Branch222.RelayWalk.join P r walk step,?_,?_⟩
    · exact List.nodup_append.mpr ⟨nd,by simp [mq],by simpa using And.intro mNew qNew⟩
    · intro x mem
      rcases List.mem_append.mp mem with prev|rest
      · have h := (low x prev).1
        exact ⟨by omega,fun _ => .inr (by omega)⟩
      simp at rest
      rcases rest with rfl|rfl
      · exact ⟨by omega,fun eq => False.elim (jne (mj.symm.trans eq))⟩
      · exact ⟨le_rfl,fun _ => .inl rfl⟩

/-- The high half-move in the square core uses exactly the two edges
through its opposite color at the gate. -/
theorem inward_half_walk {q g : Face G} {b w : Fin n} (move : Inward P r q g b w)
    {c : Face G → ZMod 3} (proper : ∀ e, c (left G e) ≠ c (right G e))
    (q0 : c q = 0) {j : ZMod 3} (jne : j ≠ 0) :
    ∃ vs es, RelayWalk P r c 0 j g q vs es ∧ vs.Nodup ∧
      ∀ e ∈ es, g ∈ sides e ∨ q ∈ sides e := by
  obtain ⟨same,m,e,d,mj,eside,dside,un,old⟩ := inward_relay P r move c proper (q0 ▸ jne)
  have g0 := same.trans q0
  have gm : g ≠ m := fun eq => jne (mj.symm.trans ((congrArg c eq).symm.trans g0))
  have mq : m ≠ q := fun eq => jne (mj.symm.trans ((congrArg c eq).trans q0))
  have gq : g ≠ q := fun eq => by
    have rise := move.rise
    rw [eq] at rise
    omega
  refine ⟨[g,m,q],[e,d],.cons eside (.inl ⟨g0,mj,un⟩)
    (.cons (by simpa [Finset.pair_comm] using dside) (.inr ⟨mj,q0,old⟩) (.nil _)),
    by simp [gm,mq,gq],?_⟩
  intro k mem
  simp at mem
  rcases mem with rfl|rfl
  · exact .inl (by simp [eside])
  · exact .inr (by simp [dside])

/-- The actual four walks used in the split repair. The two walks using
the same color pair are disjoint because their A endpoints are separated
by the simultaneous terminal level. -/
theorem SameHeightHalfRepairCase.half_walks {q t : Face G}
    (d : SameHeightHalfRepairCase P r q t)
    (qt : q ≠ t) (qs : 2 ≤ arity P r q) (ts : 2 ≤ arity P r t)
    {c : Face G → ZMod 3} (proper : ∀ e, c (left G e) ≠ c (right G e))
    (root : c r = 0) :
    ∃ (v₁ v₂ v₃ v₄ : List (Face G)) (e₁ e₂ e₃ e₄ : List (Edge G)),
      RelayWalk P r c 0 1 r q v₁ e₁ ∧ v₁.Nodup ∧
      RelayWalk P r c 0 1 d.peak t v₂ e₂ ∧ v₂.Nodup ∧
      RelayWalk P r c 0 2 r t v₃ e₃ ∧ v₃.Nodup ∧
      RelayWalk P r c 0 2 d.peak q v₄ e₄ ∧ v₄.Nodup ∧
      List.Disjoint e₁ e₂ ∧ List.Disjoint e₃ e₄ ∧
      (∀ x ∈ v₁, height P r (corner x) ≤ height P r (corner q) ∧
        (c x = 0 → x = q ∨ height P r (corner x) < height P r (corner q))) ∧
      (∀ x ∈ v₃, height P r (corner x) ≤ height P r (corner t) ∧
        (c x = 0 → x = t ∨ height P r (corner x) < height P r (corner t))) ∧
      (∀ e ∈ e₂, d.peak ∈ sides e ∨ t ∈ sides e) ∧
      (∀ e ∈ e₄, d.peak ∈ sides e ∨ q ∈ sides e) := by
  have q0 := (saddle_root_color P r c proper qs).trans root
  have t0 := (saddle_root_color P r c proper ts).trans root
  obtain ⟨zq,wq⟩ := saddle_has_wedge P r qs
  obtain ⟨zt,wt⟩ := saddle_has_wedge P r ts
  obtain ⟨_,_,_,_,_,_,rq,_,_⟩ := Branch411.saddle_wedge_repair P r qs wq
  obtain ⟨_,_,_,_,_,_,rt,_,_⟩ := Branch411.saddle_wedge_repair P r ts wt
  obtain ⟨_,v₁,e₁,w₁,n₁,low₁⟩ := descent_half_walk P r rq proper root (by decide : (1 : ZMod 3) ≠ 0)
  obtain ⟨_,v₃,e₃,w₃,n₃,low₃⟩ := descent_half_walk P r rt proper root (by decide : (2 : ZMod 3) ≠ 0)
  obtain ⟨v₂,e₂,w₂,n₂,high₂⟩ := inward_half_walk P r d.moveT proper t0 (by decide : (1 : ZMod 3) ≠ 0)
  obtain ⟨v₄,e₄,w₄,n₄,high₄⟩ := inward_half_walk P r d.moveQ proper q0 (by decide : (2 : ZMod 3) ≠ 0)
  have eq : height P r (corner q) = height P r (corner t) := d.heightQ.trans d.heightT.symm
  have peak : height P r (corner t) < height P r (corner d.peak) := by
    have rise := d.moveT.rise
    omega
  refine ⟨v₁,v₂,v₃,v₄,e₁,e₂,e₃,e₄,w₁,n₁,w₂,n₂,w₃,n₃,w₄,n₄,?_,?_,low₁,low₃,high₂,high₄⟩
  · apply List.disjoint_left.mpr
    intro e l h
    rcases high₂ e h with g|t'
    · have on := RelayWalk.edges_on P r c 0 1 w₁ l g
      exact (not_le_of_gt (eq.symm ▸ peak)) (low₁ _ on).1
    · have on := RelayWalk.edges_on P r c 0 1 w₁ l t'
      rcases (low₁ _ on).2 t0 with tq|lt
      · exact qt tq.symm
      · omega
  · apply List.disjoint_left.mpr
    intro e l h
    rcases high₄ e h with g|q'
    · have on := RelayWalk.edges_on P r c 0 2 w₃ l g
      exact (not_le_of_gt peak) (low₃ _ on).1
    · have on := RelayWalk.edges_on P r c 0 2 w₃ l q'
      rcases (low₃ _ on).2 q0 with tq|lt
      · exact qt tq
      · omega

/-- The square core admits the actual crossed half-deficit repair as a
binary unit potential. Its four toggled walks and their exact loads
are retained for the matched-cut argument. -/
theorem square_half_repair_candidate {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4)
    {q t : Face G} (qt : q ≠ t) (qs : 2 ≤ arity P r q) (ts : 2 ≤ arity P r t)
    (d : SameHeightHalfRepairCase P r q t) :
    let c := classColor (G := G) A B
    ∃ (f : Fin n → ℚ) (e₁ e₂ e₃ e₄ : List (Edge G)),
      Binary P f ∧ (support P f).card = 2*A.length+B.length ∧ (∀ g, occupancyQ P f g = 1) ∧
      (∀ e, load P f e = load P (initial P r) e +
        toggle P r e₁ e + toggle P r e₂ e + toggle P r e₃ e + toggle P r e₄ e) ∧
      (∃ v₁, RelayWalk P r c 0 1 r q v₁ e₁ ∧ v₁.Nodup ∧
        ∀ x ∈ v₁, height P r (corner x) ≤ height P r (corner q) ∧
          (c x = 0 → x = q ∨ height P r (corner x) < height P r (corner q))) ∧
      ((∃ v₂, RelayWalk P r c 0 1 d.peak t v₂ e₂ ∧ v₂.Nodup) ∧
        ∀ e ∈ e₂, d.peak ∈ sides e ∨ t ∈ sides e) ∧
      (∃ v₃, RelayWalk P r c 0 2 r t v₃ e₃ ∧ v₃.Nodup ∧
        ∀ x ∈ v₃, height P r (corner x) ≤ height P r (corner t) ∧
          (c x = 0 → x = t ∨ height P r (corner x) < height P r (corner t))) ∧
      ((∃ v₄, RelayWalk P r c 0 2 d.peak q v₄ e₄ ∧ v₄.Nodup) ∧
        ∀ e ∈ e₄, d.peak ∈ sides e ∨ q ∈ sides e) := by
  classical
  dsimp only
  let c := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  have root0 : c r = 0 := by simp [c,classColor,ra]
  have q0 := (saddle_root_color P r c proper qs).trans root0
  have t0 := (saddle_root_color P r c proper ts).trans root0
  have peak0 := (d.moveQ.same_color P r c proper).symm.trans q0
  obtain ⟨v₁,v₂,v₃,v₄,e₁,e₂,e₃,e₄,w₁,n₁,w₂,n₂,w₃,n₃,w₄,n₄,disjB,disjC,low₁,low₃,high₂,high₄⟩ :=
    SameHeightHalfRepairCase.half_walks P r d qt qs ts proper root0
  obtain ⟨f,bin,card,occ,load⟩ := square_half_repair_toggle_walks P r c proper root0
    q0 t0 peak0 w₁ n₁ w₂ n₂ w₃ n₃ w₄ n₄ disjB disjC
  have budget := (integer_budget P r part ac bc cc qa qb qc ra sq qs).2
  have length := card.trans ((congrArg Finset.card (initial_support P r)).trans budget)
  have noOther {g : Face G} (gq : g ≠ q) (gt : g ≠ t) : arity P r g ≤ 1 := by
    by_contra! gs
    have into {i : Face G} (h : 2 ≤ arity P r i) : i ∈ saddles P r := Finset.mem_filter.mpr ⟨by simp,h⟩
    have sub : ({g,q,t} : Finset _) ⊆ saddles P r := by
      intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl <;> apply into <;> assumption
    have many := Finset.card_le_card sub
    simp [gq,gt,qt] at many
    have maxS := Branch330.saddle_counts P r sq
    change (saddles P r).card + _ ≤ 2 at maxS
    omega
  have rise := d.moveQ.rise
  have pr : d.peak ≠ r := by
    intro eq
    rw [eq,root_height] at rise
    omega
  have p0 := d.peakArity
  have cap (g : Face G) : occupancyQ P f g ≤ 1 := by
    have r0 : arity P r r = 0 := by simp [arity,lows,below,root_height]
    have small := arity_le_two P r sq g
    rw [occ,initial_occ]
    by_cases gr : g = r
    · subst g; simp only [r0,Nat.cast_zero,if_pos rfl,if_neg pr.symm]; split_ifs <;> norm_num
    by_cases gp : g = d.peak
    · subst g; simp only [p0,Nat.cast_zero,if_pos rfl,if_neg gr]; split_ifs <;> norm_num
    simp only [if_neg gr,if_neg gp,add_zero]
    by_cases gq : g = q
    · simp only [if_pos gq,if_neg (fun gt => qt (gq.symm.trans gt)),sub_zero]
      exact_mod_cast (show (arity P r g : ℤ) - 1 ≤ 1 by omega)
    by_cases gt : g = t
    · simp only [if_pos gt,if_neg gq,sub_zero]
      exact_mod_cast (show (arity P r g : ℤ) - 1 ≤ 1 by omega)
    simp only [if_neg gq,if_neg gt,sub_zero]; exact_mod_cast noOther gq gt
  have total : (∑ g : Face G, occupancyQ P f g) = ∑ _g : Face G, (1 : ℚ) := by
    simp_rw [occ,initial_occ]
    simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
    have count : Fintype.card (Face G) = G.faces.length :=
      (Fintype.card_coe _).trans (List.toFinset_card_of_nodup (faces_nodup G))
    have mass := (support_card_eq_sum P r).symm.trans (budget.trans (balanced_sizes part ac bc cc qa qb qc).2.2.symm)
    have eq : (∑ g : Face G, (arity P r g : ℚ)) = Fintype.card (Face G) := by exact_mod_cast mass.trans count.symm
    linarith
  have unit g := (Finset.sum_eq_sum_iff_of_le (fun x _ => cap x)).mp total g (Finset.mem_univ _)
  exact ⟨f,e₁,e₂,e₃,e₄,bin,length,unit,load,⟨v₁,w₁,n₁,low₁⟩,⟨⟨v₂,w₂,n₂⟩,high₂⟩,⟨v₃,w₃,n₃,low₃⟩,⟨⟨v₄,w₄,n₄⟩,high₄⟩⟩

#print axioms descent_half_walk
#print axioms inward_half_walk
#print axioms SameHeightHalfRepairCase.half_walks
#print axioms square_half_repair_candidate
end HeZhang.FacialMap.Sphere.Branch222
