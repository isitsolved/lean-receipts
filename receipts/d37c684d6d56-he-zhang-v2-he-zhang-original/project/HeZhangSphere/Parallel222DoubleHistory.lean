import HeZhangSphere.Branch222IntegerJoin
import HeZhangSphere.Branch330Inward

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- The first active inward band records the actual starting saddle. -/
def FirstInwardBand (q : Face G) (h : Fin n → ℚ) : Prop :=
  let j := height P r (corner q)/6
  (∀ x, level P r x = j → h x = initial P r x) ∨
    ∃ t b w, Inward P r q t b w ∧ level P r b = j ∧ level P r w = j ∧
      ∀ x, level P r x = j →
        h x = initial P r x - (if x = b then 1 else 0) - (if x = w then 1 else 0)

private theorem inward_history {q p : Face G} (arm : Strand P r q (corner p)) :
    ∃ h : Fin n → ℚ, Binary P h ∧ (support P h).card = (support P (initial P r)).card ∧
      (∀ x, level P r x < height P r (corner q)/6 → h x = initial P r x) ∧
      (∀ x y, y ∈ G.neighbors x → level P r x + 1 = level P r y →
        level P r y = height P r (corner q)/6 → h y ≠ initial P r y → y ∈ q.val) ∧
      (∀ g, occupancyQ P h g = arity P r g + (if g = p then 1 else 0) - (if g = q then 1 else 0)) ∧
      Branch330.InwardBands P r h ∧ FirstInwardBand P r q h := by
  generalize eq : corner p = dst at arm
  cases arm with
  | peak peak =>
    cases eq
    exact ⟨initial P r,(by intro e; unfold initial; rw [height_load]; split <;> simp),rfl,fun _ _ => rfl,
      fun _ _ _ _ _ no => False.elim (no rfl),(fun g => by rw [initial_occ]; ring),(fun _ => Or.inl (fun _ _ => rfl)),Or.inl (fun _ _ => rfl)⟩
  | blackEnd | whiteEnd => cases eq
  | @extend q t b w dst d path =>
    cases eq
    obtain ⟨f,bf,cf,below,occ,bands,_⟩ := Branch330.strand_band_repair P r path
    obtain ⟨bn,cn⟩ := d.splice P r f bf below
    obtain ⟨lb,lw,lt⟩ := d.band P r
    refine ⟨_,bn,cn.trans cf,?_,?_,?_,?_,?_⟩
    · intro x hx
      have xb : x ≠ b := by intro h; subst x; omega
      have xw : x ≠ w := by intro h; subst x; omega
      simp [inwardPotential,xb,xw,below x (by omega)]
    · intro x y adj xy ly hy
      by_cases yb : y = b
      · exact yb ▸ d.start.onFace
      by_cases yw : y = w
      · subst y
        have xb : x ≠ b := by intro e; subst x; omega
        have := d.whiteLegs _ (G.symmetric _ _ adj) xb
        omega
      exact False.elim (hy (by simp [inwardPotential,yb,yw,below y (by omega)]))
    · intro g; rw [d.transfers P r,occ]; ring
    · intro j
      by_cases hj : j = level P r b
      · subst j
        exact .inr ⟨q,t,b,w,d,rfl,lw.trans lb.symm,fun x hx => by
          simp only [inwardPotential,below x (by omega)]⟩
      have keep {x} (hx : level P r x = j) : inwardPotential f b w x = f x := by
        have xb : x ≠ b := by intro h; subst x; omega
        have xw : x ≠ w := by intro h; subst x; omega
        simp [inwardPotential,xb,xw]
      rcases bands j with fixed|⟨a,z,u,v,mv,lu,lv,band⟩
      · exact .inl (fun x hx => (keep hx).trans (fixed x hx))
      · exact .inr ⟨a,z,u,v,mv,lu,lv,fun x hx => (keep hx).trans (band x hx)⟩
    · exact .inr ⟨t,b,w,d,lb,lw,fun x hx => by
        simp only [inwardPotential,below x (by omega)]⟩

private theorem join_ordered_with_history {q t p : Face G} {k f} (rep : Branch411.Repaired P r k q f)
    (arm : Strand P r t (corner p)) (qs : 2 ≤ arity P r q) (ts : 2 ≤ arity P r t)
    (qt : q ≠ t) (order : height P r (corner q) ≤ height P r (corner t)) :
    ∃ h, (∀ x, level P r x < height P r (corner t)/6 → h x = initial P r x) ∧
      Branch330.InwardBands P r h ∧ Binary P h ∧ FirstInwardBand P r t h ∧
      let F := combine (initial P r) f h
      Binary P F ∧ (support P F).card = (support P (initial P r)).card ∧
      ∀ g, occupancyQ P F g = arity P r g + (if g = r then 1 else 0) + (if g = p then 1 else 0) -
        (if g = q then 1 else 0) - (if g = t then 1 else 0) := by
  obtain ⟨h,bh,ch,below,front,occ,bands,first⟩ := inward_history P r arm
  obtain ⟨cf,above,bf⟩ := rep.invariants P r
  let old := initial P r
  have disjoint {x y} (adj : y ∈ G.neighbors x) (mx : f x ≠ old x) (my : h y ≠ old y) : False := by
    have lx : level P r x < height P r (corner q)/6 := lt_of_not_ge (fun hi => mx (above _ hi))
    have ly : height P r (corner t)/6 ≤ level P r y := le_of_not_gt (fun lo => my (below _ lo))
    have near : level P r y ≤ level P r x + 1 := by
      cases col : P.part x
      · have := level_step r adj col; omega
      · have col' : P.part y = false := by simp [P.cross _ _ adj,col]
        have := level_step r (G.symmetric _ _ adj) col'; omega
    have yq := descent_front P r rep adj (by omega) (by omega) mx
    have yt := front x y adj (by omega) (by omega) my
    obtain ⟨c,proper⟩ := face_three_color G
    exact qt (around_distinct G c proper yq yt ((saddle_root_color P r c proper qs).trans (saddle_root_color P r c proper ts).symm))
  have same {x} (mx : f x ≠ old x) : h x = old x := below _ (by
    have := lt_of_not_ge (fun hi => mx (above _ hi)); omega)
  have bin : Binary P (combine old f h) := by
    intro e
    have adj : dst G e ∈ G.neighbors (src G e) := adjacent G e.val
    rw [combine_load]
    by_cases a : f (src G e) = old (src G e) ∧ f (dst G e) = old (dst G e)
    · have z : load P f e = load P old e := by simp only [load,a.1,a.2]
      rcases bh e with l|l <;> simp [z,l]
    · have ends : h (src G e) = old (src G e) ∧ h (dst G e) = old (dst G e) := by
        by_cases s : f (src G e) = old (src G e)
        · have d : f (dst G e) ≠ old (dst G e) := fun eq => a ⟨s,eq⟩
          exact ⟨Classical.byContradiction (disjoint (G.symmetric _ _ adj) d),same d⟩
        · exact ⟨same s,Classical.byContradiction (disjoint adj s)⟩
      have z : load P h e = load P old e := by simp only [load,ends.1,ends.2]
      rcases bf e with l|l <;> simp [z,l]
  have init : Binary P old := by intro e; unfold old initial; rw [height_load]; split <;> simp
  refine ⟨h,below,bands,bh,first,bin,combine_card P init bf bh bin cf ch,?_⟩
  intro g
  rw [combine_occupancy,repaired_occupancy P r rep,occ,show occupancyQ P old g = _ from initial_occ P r g]
  ring

variable {A B C : List (List (Fin n))}
variable (part : (A ++ B ++ C).Perm G.faces)
variable (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
variable (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
include part ac bc cc qa qb qc

/-- The double integer construction with both modifications visible at
the eventual missed-cut level. -/
theorem two_integer_construction_with_history (ra : r.val ∈ A) (sq : r.val.length = 4) {q t : Face G}
    (qs : 2 ≤ arity P r q) (ts : 2 ≤ arity P r t) (qt : q ≠ t)
    (order : height P r (corner q) ≤ height P r (corner t)) :
    ∃ k f h, Branch411.Repaired P r k q f ∧
      (∀ x, level P r x < height P r (corner t)/6 → h x = initial P r x) ∧
      Branch330.InwardBands P r h ∧ Binary P h ∧ FirstInwardBand P r t h ∧
      let F := combine (initial P r) f h
      Binary P F ∧ (support P F).card = 2*A.length+B.length ∧
      ∀ g : Face G, occupancyQ P F g = 1 := by
  classical
  obtain ⟨p,b,u,w,v,hq,ht⟩ := common_integer_landing P r part ac bc cc qa qb qc ra sq qs ts qt
  obtain ⟨c,proper⟩ := face_three_color G
  obtain ⟨pr,p0,_⟩ := ht.integer_data P r c proper
  obtain ⟨z,wz⟩ := saddle_has_wedge P r qs
  obtain ⟨k,_,black,old,_,_,rep,_,_⟩ := Branch411.saddle_wedge_repair P r qs wz
  let f := rhombusPotential old black z
  have rep' : Branch411.Repaired P r (k+1) q f := rep
  obtain ⟨h,fixedBelow,bands,bh,first,bin,cost,occ⟩ := join_ordered_with_history P r rep' (ht.integer_strand P r) qs ts qt order
  let F := combine (initial P r) f h
  have card := (integer_budget P r part ac bc cc qa qb qc ra sq qs).2
  have regular {g : Face G} (gq : g ≠ q) (gt : g ≠ t) : arity P r g ≤ 1 := by
    by_contra! gs
    have mem {i : Face G} (h : 2 ≤ arity P r i) : i ∈ saddles P r := Finset.mem_filter.mpr ⟨by simp,h⟩
    have sub : ({g,q,t} : Finset _) ⊆ saddles P r := by
      intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl <;> apply mem <;> assumption
    have le := Finset.card_le_card sub
    simp [gq,gt,qt] at le
    have maxS := Branch330.saddle_counts P r sq
    change (saddles P r).card + _ ≤ 2 at maxS
    omega
  have cap (g : Face G) : occupancyQ P F g ≤ 1 := by
    have r0 : arity P r r = 0 := by simp [arity,lows,below,root_height]
    have small := arity_le_two P r sq g
    rw [occ]
    by_cases gr : g = r
    · subst g; simp only [r0,Nat.cast_zero,if_pos rfl,if_neg pr.symm]; split_ifs <;> norm_num
    by_cases gp : g = p
    · subst g; simp only [p0,Nat.cast_zero,if_pos rfl,if_neg gr]; split_ifs <;> norm_num
    simp only [if_neg gr,if_neg gp,add_zero]
    by_cases gq : g = q
    · simp only [if_pos gq,if_neg (fun gt => qt (gq.symm.trans gt)),sub_zero]
      exact_mod_cast (show (arity P r g : ℤ) - 1 ≤ 1 by omega)
    by_cases gt : g = t
    · simp only [if_pos gt,if_neg gq,sub_zero]
      exact_mod_cast (show (arity P r g : ℤ) - 1 ≤ 1 by omega)
    simp only [if_neg gq,if_neg gt,sub_zero]; exact_mod_cast regular gq gt
  have total : (∑ g : Face G, occupancyQ P F g) = ∑ _g : Face G, (1 : ℚ) := by
    dsimp only [F]
    simp_rw [occ]
    simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
    have count : Fintype.card (Face G) = G.faces.length :=
      (Fintype.card_coe _).trans (List.toFinset_card_of_nodup (faces_nodup G))
    have mass := (support_card_eq_sum P r).symm.trans (card.trans (balanced_sizes part ac bc cc qa qb qc).2.2.symm)
    have eq : (∑ g : Face G, (arity P r g : ℚ)) = Fintype.card (Face G) := by exact_mod_cast mass.trans count.symm
    linarith
  exact ⟨k+1,f,h,rep',fixedBelow,bands,bh,first,bin,cost.trans ((congrArg Finset.card (initial_support P r)).trans card),
    fun g => (Finset.sum_eq_sum_iff_of_le (fun x _ => cap x)).mp total g (Finset.mem_univ _)⟩

#print axioms two_integer_construction_with_history
end HeZhang.FacialMap.Sphere.Branch222
