import HeZhangSphere.Branch222IntegerPair

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- A modified lower endpoint immediately below the last descent band
can touch a vertex in that band only on the terminal saddle face. -/
theorem descent_front {k q f} (rep : Branch411.Repaired P r k q f) {x y : Fin n}
    (adj : y ∈ G.neighbors x) (lower : level P r x + 1 = height P r (corner q)/6)
    (higher : level P r y = height P r (corner q)/6) (modif : f x ≠ initial P r x) : y ∈ q.val := by
  cases rep with
  | root => exact False.elim (modif rfl)
  | @extend _ p u q z old pre fan hit =>
    have rise := hit.unitRise
    obtain ⟨lu,lz,leg,_⟩ := Branch411.arrival_levels P r fan hit
    have oldx := (pre.invariants P r).2.1 x (by omega)
    by_cases xu : x = u
    · subst x
      by_cases yz : y = z
      · subst y; omega
      · have := leg _ adj yz; omega
    by_cases xz : x = z
    · subst x
      have yu : y ≠ u := by intro h; subst y; omega
      exact (touch_ends (Branch411.external_touch hit.wedge.1 (G.symmetric _ _ hit.across) hit.leftNew adj yu)).2
    exact False.elim (modif (by simp [rhombusPotential,oldx,xu,xz,Branch411.initial,initial]))

/-- The initial band of an inward repair recognizes its starting face
on any edge descending one level from a modified center. -/
theorem ascent_front {q p : Face G} (arm : Strand P r q (corner p)) :
    ∃ h : Fin n → ℚ, Binary P h ∧ (support P h).card = (support P (initial P r)).card ∧
      (∀ x, level P r x < height P r (corner q)/6 → h x = initial P r x) ∧
      (∀ x y, y ∈ G.neighbors x → level P r x + 1 = level P r y →
        level P r y = height P r (corner q)/6 → h y ≠ initial P r y → y ∈ q.val) ∧
      ∀ g, occupancyQ P h g = arity P r g + (if g = p then 1 else 0) - (if g = q then 1 else 0) := by
  generalize eq : corner p = dst at arm
  cases arm with
  | peak peak =>
    cases eq
    exact ⟨initial P r,(by intro e; unfold initial; rw [height_load]; split <;> simp),rfl,fun _ _ => rfl,
      fun _ _ _ _ _ no => False.elim (no rfl),fun g => by rw [initial_occ]; ring⟩
  | blackEnd | whiteEnd => cases eq
  | @extend q t b w dst d path =>
    cases eq
    obtain ⟨f,bf,cf,below,occ⟩ := path.repair P r
    obtain ⟨bn,cn⟩ := d.splice P r f bf below
    obtain ⟨lb,lw,lt⟩ := d.band P r
    refine ⟨_,bn,cn.trans cf,?_,?_,?_⟩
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

theorem join_ordered {q t p : Face G} {k f} (rep : Branch411.Repaired P r k q f)
    (arm : Strand P r t (corner p)) (qs : 2 ≤ arity P r q) (ts : 2 ≤ arity P r t)
    (qt : q ≠ t) (order : height P r (corner q) ≤ height P r (corner t)) :
    ∃ F, Binary P F ∧ (support P F).card = (support P (initial P r)).card ∧
      ∀ g, occupancyQ P F g = arity P r g + (if g = r then 1 else 0) + (if g = p then 1 else 0) -
        (if g = q then 1 else 0) - (if g = t then 1 else 0) := by
  obtain ⟨h,bh,ch,below,front,occ⟩ := ascent_front P r arm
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
  refine ⟨_,bin,combine_card P init bf bh bin cf ch,?_⟩
  intro g
  rw [combine_occupancy,repaired_occupancy P r rep,occ,show occupancyQ P old g = _ from initial_occ P r g]
  ring

variable {A B C : List (List (Fin n))}
variable (part : (A ++ B ++ C).Perm G.faces)
variable (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
variable (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
include part ac bc cc qa qb qc

theorem two_integer_construction (ra : r.val ∈ A) (sq : r.val.length = 4) {q t : Face G}
    (qs : 2 ≤ arity P r q) (ts : 2 ≤ arity P r t) (qt : q ≠ t)
    (order : height P r (corner q) ≤ height P r (corner t)) :
    ∃ F, Binary P F ∧ (support P F).card = 2*A.length+B.length ∧ ∀ g : Face G, occupancyQ P F g = 1 := by
  classical
  obtain ⟨p,b,u,w,v,hq,ht⟩ := common_integer_landing P r part ac bc cc qa qb qc ra sq qs ts qt
  obtain ⟨c,proper⟩ := face_three_color G
  obtain ⟨pr,p0,_⟩ := ht.integer_data P r c proper
  obtain ⟨z,wz⟩ := saddle_has_wedge P r qs
  obtain ⟨k,_,_,_,_,_,rep,_,_⟩ := Branch411.saddle_wedge_repair P r qs wz
  obtain ⟨F,bin,cost,occ⟩ := join_ordered P r rep (ht.integer_strand P r) qs ts qt order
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
    simp_rw [occ]
    simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
    have count : Fintype.card (Face G) = G.faces.length :=
      (Fintype.card_coe _).trans (List.toFinset_card_of_nodup (faces_nodup G))
    have mass := (support_card_eq_sum P r).symm.trans (card.trans (balanced_sizes part ac bc cc qa qb qc).2.2.symm)
    have eq : (∑ g : Face G, (arity P r g : ℚ)) = Fintype.card (Face G) := by exact_mod_cast mass.trans count.symm
    linarith
  exact ⟨F,bin,cost.trans ((congrArg Finset.card (initial_support P r)).trans card),
    fun g => (Finset.sum_eq_sum_iff_of_le (fun x _ => cap x)).mp total g (Finset.mem_univ _)⟩

/-- Uniform integer-saddle construction including both equal-height and
different-height pairs. Root, peak, arms and their packing are derived. -/
theorem any_integer_construction (ra : r.val ∈ A) (sq : r.val.length = 4) {q : Face G} (qs : 2 ≤ arity P r q) :
    ∃ F, Binary P F ∧ (support P F).card = 2*A.length+B.length ∧ ∀ g : Face G, occupancyQ P F g = 1 := by
  classical
  by_cases one : ∀ g, 2 ≤ arity P r g → g = q
  · obtain ⟨_,f,_,bin,size,unit⟩ := one_integer_construction P r part ac bc cc qa qb qc ra sq qs one
    exact ⟨f,bin,size,unit⟩
  push_neg at one
  obtain ⟨t,ts,tq⟩ := one
  rcases le_total (height P r (corner q)) (height P r (corner t)) with h|h
  · exact two_integer_construction P r part ac bc cc qa qb qc ra sq qs ts tq.symm h
  · exact two_integer_construction P r part ac bc cc qa qb qc ra sq ts qs tq h

#print axioms two_integer_construction
#print axioms any_integer_construction
#print axioms join_ordered
end HeZhang.FacialMap.Sphere.Branch222
