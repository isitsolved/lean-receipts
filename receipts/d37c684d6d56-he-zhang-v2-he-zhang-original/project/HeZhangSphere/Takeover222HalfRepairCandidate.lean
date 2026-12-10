import HeZhangSphere.Takeover222HalfRepairTrace

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600 Branch330
open private Branch222.RelayWalk.last_slot from HeZhangSphere.Branch222FractionalCutTrace
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- The indexed source-ray history retained by the half repair. -/
structure IntegerHalfSource (c : Face G → ZMod 3) (j : ZMod 3) (q : Face G) (k : ℕ) where
  base : Fin n
  white : Fin n
  vertices : List (Face G)
  edges : List (Edge G)
  ending : ArmEnds P r base q white
  walk : RelayWalk P r c 0 j r q vertices edges
  simple : vertices.Nodup
  rank : vertices.map (relayRank P r c j) = List.range' 1 (edges.length+1)
  length : edges.length = 2*(k+1)
  once : OneRemovalPerLayer P r edges
  arm : ∀ l ≤ k, ∃ p u, vertices[2*l]? = some p ∧ Arm P r base l p u
  moves : ∀ l ≤ k, Nonempty (SourceRhombusOnWalk P r l vertices edges)
  terminal : ∃ tr : SourceRhombusOnWalk P r k vertices edges, tr.finish = q ∧ tr.white = white

/-- The two upper walks of the same square core. -/
structure IntegerHalfUpper (c : Face G → ZMod 3) (j : ZMod 3) (peak q : Face G) where
  vertices : List (Face G)
  edges : List (Edge G)
  walk : RelayWalk P r c 0 j peak q vertices edges
  simple : vertices.Nodup
  ends : ∀ e ∈ edges, peak ∈ sides e ∨ q ∈ sides e

private theorem integer_half_source {c : Face G → ZMod 3}
    (proper : ∀ e, c (left G e) ≠ c (right G e)) (root : c r = 0)
    {j : ZMod 3} (j0 : j ≠ 0) {q : Face G} (qs : 2 ≤ arity P r q)
    {k : ℕ} (heightQ : height P r (corner q) = 6*(k+1)) :
    Nonempty (IntegerHalfSource P r c j q k) := by
  obtain ⟨w,wedge⟩ := saddle_has_wedge P r qs
  obtain ⟨base,l,vs,es,ends,heightQ',walk,nd,len,slots,once,arm,moves,last⟩ :=
    saddle_half_walk_on_ray P r proper root j0 qs wedge
  obtain rfl : l = k := by omega
  exact ⟨⟨base,w,vs,es,ends,walk,nd,slots,len,once,arm,moves,last⟩⟩

theorem IntegerHalfSource.no_peer {c : Face G → ZMod 3} {j : ZMod 3} (j0 : j ≠ 0)
    {q : Face G} {k : ℕ} (low : IntegerHalfSource P r c j q k)
    {t : Face G} (t0 : c t = 0) (tNe : t ≠ q)
    (tHigh : height P r (corner t) ≥ 6*(k+1)) :
    t ∉ low.vertices := by
  intro on
  have bound : relayRank P r c j t ≤ low.edges.length+1 := by
    have hr : relayRank P r c j t ∈ low.vertices.map (relayRank P r c j) := List.mem_map_of_mem on
    rw [low.rank,List.mem_range'] at hr
    omega
  have hLast := low.walk.end_rank P r low.rank
  have heq : relayRank P r c j t = relayRank P r c j q := by
    have tl : k+1 ≤ height P r (corner t)/6 := by omega
    rw [hLast]
    simp only [relayRank,t0,if_neg j0.symm] at bound ⊢
    rw [low.length] at bound ⊢
    omega
  have inj : (low.vertices.map (relayRank P r c j)).Nodup := by
    rw [low.rank]
    exact List.nodup_range'
  obtain ⟨atQ,eqQ⟩ := List.getElem?_eq_some_iff.mp (Branch222.RelayWalk.last_slot P r low.walk)
  have qMem : q ∈ low.vertices := by
    exact Eq.mp (congrArg (fun x => x ∈ low.vertices) eqQ) (List.getElem_mem atQ)
  exact tNe (((List.nodup_map_iff_inj_on low.simple).mp inj) t on q qMem heq)

private theorem half_disjoint {c : Face G → ZMod 3} {j : ZMod 3} (j0 : j ≠ 0)
    {q t g : Face G} {k : ℕ} (low : IntegerHalfSource P r c j q k)
    (upper : IntegerHalfUpper P r c j g t)
    (t0 : c t = 0) (g0 : c g = 0) (tq : t ≠ q) (gq : g ≠ q)
    (tHigh : height P r (corner t) ≥ 6*(k+1))
    (gHigh : height P r (corner g) ≥ 6*(k+1)) :
    List.Disjoint low.edges upper.edges := by
  apply List.disjoint_left.mpr
  intro e lo hi
  rcases upper.ends e hi with atG|atT
  · exact low.no_peer P r j0 g0 gq gHigh (low.walk.edges_on P r c 0 j lo atG)
  · exact low.no_peer P r j0 t0 tq tHigh (low.walk.edges_on P r c 0 j lo atT)

private theorem inward_half_walk_at_gate {q g : Face G} {b w : Fin n} (move : Inward P r q g b w)
    {c : Face G → ZMod 3} (proper : ∀ e, c (left G e) ≠ c (right G e))
    (q0 : c q = 0) {j : ZMod 3} (jne : j ≠ 0) :
    ∃ walk : IntegerHalfUpper P r c j g q,
      ∀ e ∈ walk.edges, selected P r e → atVertex b e := by
  obtain ⟨m,bm,mj⟩ := at_color c proper b j
  have g0 := (move.same_color P r c proper).symm.trans q0
  have qm : q ≠ m := fun eq => jne (mj.symm.trans ((congrArg c eq).symm.trans q0))
  have gm : g ≠ m := fun eq => jne (mj.symm.trans ((congrArg c eq).symm.trans g0))
  have gq : g ≠ q := fun eq => by have rise := move.rise; rw [eq] at rise; omega
  have wq := ((move.tips P r q).1.mpr rfl).2
  have bg := ((move.tips P r g).2.mpr rfl).2
  have wm : w ∈ m.val := by
    by_contra off
    exact qm (((move.tips P r m).1.mp ⟨bm,off⟩).symm)
  obtain ⟨d,bd,ds⟩ := incident_dual_edge move.start.onFace bm qm
  obtain ⟨e,we,es⟩ := incident_dual_edge move.target wm gm
  obtain ⟨x,adj,xd,test⟩ := edge_at P r bd
  obtain ⟨y,adj',ye,test'⟩ := edge_at P r we
  have xw : x ≠ w := fun eq => wq (endpoints_on_face (eq ▸ xd) (by simp [ds]))
  have yb : y ≠ b := fun eq => bg (endpoints_on_face (eq ▸ ye) (by simp [es]))
  have old : selected P r d := test.mpr (by have := move.blackLegs x adj xw; omega)
  have new : ¬selected P r e := fun h => test'.mp h (move.whiteLegs y adj' yb).symm
  let walk : IntegerHalfUpper P r c j g q :=
    ⟨[g,m,q],[e,d],.cons es (.inl ⟨g0,mj,new⟩)
      (.cons (by simpa [Finset.pair_comm] using ds) (.inr ⟨mj,q0,old⟩) (.nil _)),
      by simp [gm,qm.symm,gq],by
        intro a mem
        simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
        rcases mem with rfl|rfl
        · exact .inl (by simp [es])
        · exact .inr (by simp [ds])⟩
  refine ⟨walk,?_⟩
  intro a mem sel
  change a ∈ [e,d] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact False.elim (new sel)
  · exact bd

/-- The exact four-walk repair with both source rays indexed by
their original layers. -/
structure RankedSquareHalfRepair (A B : List (List (Fin n))) {q t : Face G}
    (d : SameHeightHalfRepairCase P r q t) where
  downB : IntegerHalfSource P r (classColor A B) 1 q d.layer
  upB : IntegerHalfUpper P r (classColor A B) 1 d.peak t
  downC : IntegerHalfSource P r (classColor A B) 2 t d.layer
  upC : IntegerHalfUpper P r (classColor A B) 2 d.peak q
  potential : Fin n → ℚ
  binary : Binary P potential
  budget : (support P potential).card = 2*A.length+B.length
  unit : ∀ g, occupancyQ P potential g = 1
  loads : ∀ e, load P potential e = load P (initial P r) e +
    toggle P r downB.edges e + toggle P r upB.edges e +
    toggle P r downC.edges e + toggle P r upC.edges e
  upBGate : ∀ e ∈ upB.edges, selected P r e → atVertex d.gateT e
  upCGate : ∀ e ∈ upC.edges, selected P r e → atVertex d.gateQ e

theorem ranked_square_half_repair {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4)
    {q t : Face G} (qt : q ≠ t) (qs : 2 ≤ arity P r q) (ts : 2 ≤ arity P r t)
    (d : SameHeightHalfRepairCase P r q t) : Nonempty (RankedSquareHalfRepair P r A B d) := by
  classical
  let c := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  have root0 : c r = 0 := by simp [c,classColor,ra]
  have q0 := (saddle_root_color P r c proper qs).trans root0
  have t0 := (saddle_root_color P r c proper ts).trans root0
  have peak0 := (d.moveQ.same_color P r c proper).symm.trans q0
  obtain ⟨a⟩ := integer_half_source P r proper root0 (by decide : (1 : ZMod 3) ≠ 0) qs d.heightQ
  obtain ⟨b⟩ := integer_half_source P r proper root0 (by decide : (2 : ZMod 3) ≠ 0) ts d.heightT
  obtain ⟨u,gateU⟩ := inward_half_walk_at_gate P r d.moveT proper t0 (by decide : (1 : ZMod 3) ≠ 0)
  obtain ⟨v,gateV⟩ := inward_half_walk_at_gate P r d.moveQ proper q0 (by decide : (2 : ZMod 3) ≠ 0)
  have rise := d.moveQ.rise
  have peakHigh : height P r (corner d.peak) > 6*(d.layer+1) := by
    rw [d.heightQ] at rise
    omega
  have disjB := half_disjoint P r (by decide) a u t0 peak0 qt.symm
    (fun eq => by rw [eq,d.heightQ] at peakHigh; omega) d.heightT.ge peakHigh.le
  have disjC := half_disjoint P r (by decide) b v q0 peak0 qt
    (fun eq => by rw [eq,d.heightT] at peakHigh; omega) d.heightQ.ge peakHigh.le
  obtain ⟨f,bin,card,occ,load⟩ := square_half_repair_toggle_walks P r c proper root0
    q0 t0 peak0 a.walk a.simple u.walk u.simple b.walk b.simple v.walk v.simple disjB disjC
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
  exact ⟨⟨a,u,b,v,f,bin,length,unit,load,gateU,gateV⟩⟩

#print axioms IntegerHalfSource.no_peer
#print axioms ranked_square_half_repair

end HeZhang.FacialMap.Sphere.Branch222
