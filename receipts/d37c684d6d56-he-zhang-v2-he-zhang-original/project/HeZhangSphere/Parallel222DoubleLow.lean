import HeZhangSphere.Branch222IntegerTerminalArc
import HeZhangSphere.Branch411NineStart

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600 Branch411 Seam
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)
variable {A B C : List (List (Fin n))}
variable (part : (A ++ B ++ C).Perm G.faces)
variable (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)

private theorem rim_colors_differ (c : Face G → ZMod 3)
    (proper : ∀ e, c (left G e) ≠ c (right G e)) {U : Finset (Edge G)} {g k : Face G}
    (adj : RimAdj P U g k) : c g ≠ c k := by
  rcases adj with ⟨e,_,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  all_goals cases h : P.part (src G e) <;> simpa [tail,head,h,ne_comm] using proper e

private theorem root_color_mem {A B : List (List (Fin n))} (ra : r.val ∈ A) {g : Face G}
    (eq : classColor (G := G) A B g = classColor A B r) : g.val ∈ A := by
  by_contra no
  by_cases mem : g.val ∈ B
  · have bad : (1 : ZMod 3) = 0 := by simpa [classColor,ra,no,mem] using eq
    exact (by decide : (1 : ZMod 3) ≠ 0) bad
  · have bad : (2 : ZMod 3) = 0 := by simpa [classColor,ra,no,mem] using eq
    exact (by decide : (2 : ZMod 3) ≠ 0) bad

include part ac bc cc

/-- A negative restored nine-edge cut below an integer repair is impossible
if the next band contains no integer saddle. The two genuine old ears
then determine a cross-level ribbon between the source arms. -/
theorem no_negative_nine_before_regular_band (ra : r.val ∈ A) (sq : r.val.length = 4)
    (separated : ¬Disk.AdjacentSquares G)
    {k t f} (rep : Repaired P r k t f) {s j}
    (cut : MissedLevel (G := G) f j s) {q : Face G}
    (qh : height P r (corner q) = 6*(j+1)) (opp : s q = !s r)
    (late : 6*(j+1) < height P r (corner t))
    (regular : ∀ g : Face G, height P r (corner g) = 6*(j+2) → arity P r g ≤ 1)
    (zero : charge P s (!s r) = 0)
    (neg : charge P (restoreRoot r s q) (!s r) = -1)
    (nine : boundaryLength (G := G) (highShore P r (restoreRoot r s q) (j+1)) = 9) :
    False := by
  classical
  let h := j+1
  let S := restoreRoot r s q
  let R := highShore P r S h
  let U := gateEdges G R
  obtain ⟨bound,_⟩ := rep.rollback_exception P r cut qh.le opp
  have root : S r = s r := by simp [S,restoreRoot]
  have nz : charge P S (!S r) = -1 := by simpa [root] using neg
  have mass := original_ear_mass P r bound
  change (boundaryLength (G := G) (highShore P r S h) : ℤ) =
    3*((lowWhites P r S h).card - charge P S (!S r)) at mass
  rw [show boundaryLength (G := G) (highShore P r S h) = 9 from nine,nz] at mass
  have ears : 2 ≤ (lowWhites P r S h).card := by omega
  obtain ⟨a,v,za,fan,arr,pureV,pure,_⟩ := exceptional_tip_next P r rep cut qh opp late
  have hA := arr.unitRise
  have aq : a ≠ q := by intro e; rw [e] at hA; omega
  have sa : S a = !S r := by simpa [S,restoreRoot,root,aq] using pure a arr.wedge.1
  have ma : za ∈ lowWhites P r S h := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,arr.wedge.2.1,?_,?_⟩
    · have lev := (arrival_levels P r fan arr).2.1
      dsimp [h]
      omega
    · intro g zg
      have gq : g ≠ q := fun eq => arr.leftOld (eq ▸ zg)
      simpa [S,restoreRoot,root,gq] using pure g zg
  obtain ⟨z,mb,zne⟩ : ∃ z ∈ lowWhites P r S h, z ≠ za := by
    by_contra missing
    have sub : lowWhites P r S h ⊆ {za} := by
      intro x hx
      exact Finset.mem_singleton.mpr (Classical.byContradiction (fun ne => missing ⟨x,hx,ne⟩))
    have := Finset.card_le_card sub
    simp at this
    omega
  obtain ⟨p,b,u,pFan,hit,bHeight,_,sb⟩ := old_ear_arrival P r sq bound mb ma zne
  obtain ⟨base,k₁,first,firstHeight⟩ := every_fan_on_arm P r fan
  obtain ⟨base',k₂,second,secondHeight⟩ := every_fan_on_arm P r pFan
  have h₁ : k₁ = h := by dsimp [h]; omega
  have h₂ : k₂ = h := by
    have up := hit.unitRise
    dsimp [h] at *
    omega
  subst k₁
  subst k₂
  have bases : base ≠ base' := by
    intro eq
    obtain ⟨sameQ,sameV⟩ := first.deterministic P r (eq.symm ▸ second)
    subst p
    subst u
    exact zne (next_white_unique fan.2.1 hit.across arr.across hit.leftOld arr.leftOld)
  have ab : a ≠ b := by
    intro eq
    subst b
    have big := arity_of_two_white_wedges P r zne hit.wedge arr.wedge
    have small := regular a (by dsimp [h] at *; omega)
    omega
  have qp := doubleCut_fan_distinct_corners P r bases (show 0 < h by dsimp [h]; omega) first second
  let c := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  have qA := root_color_mem r ra (fan_root_color P r c proper fan)
  have pA := root_color_mem r ra (fan_root_color P r c proper pFan)
  have colA := arrival_color P r c proper fan arr
  have colB := arrival_color P r c proper pFan hit
  have aA := root_color_mem r ra colA
  have bA := root_color_mem r ra colB
  have qB : q ≠ b := by intro eq; rw [←eq] at bHeight; dsimp [h] at *; omega
  have geometricRegular : ∀ g : Face G, height P r (corner g) = 6*(h+1) → arity P r g ≤ 1 :=
    fun g levelG => regular g (by dsimp [h] at *; omega)
  have degrees := old_high_regular_rim_degrees P r bound geometricRegular
  obtain ⟨am,an⟩ := old_arrival_rim_no_triangle P r bound geometricRegular fan arr
    (by dsimp [h] at *; omega) sa
  obtain ⟨bm,bn⟩ := old_arrival_rim_no_triangle P r bound geometricRegular pFan hit bHeight sb
  have number : U.card = 9 := by rw [show U = gateEdges G R from rfl,gateEdges_card_eq]; exact nine
  have same : c a = c b := colA.trans colB.symm
  obtain ⟨g,l,ag,gl,lb⟩ := rim_short_arc P number degrees c proper ab same am bm an.1 bn.1
  obtain ⟨neAG,d,du,da,dg⟩ := (rimAdj_iff_sides P).mp ag
  obtain ⟨_,e,eu,eg,el⟩ := (rimAdj_iff_sides P).mp gl
  obtain ⟨_,e',e'u,e'l,e'b⟩ := (rimAdj_iff_sides P).mp lb
  have la : l ≠ a := fun eq => rim_colors_differ P c proper lb (eq ▸ same)
  have de : d ≠ e := by
    intro eq
    obtain ⟨g',_,shape⟩ := Disk.face_other_on_edge da
    have gg : g = g' := by simpa [shape,Ne.symm neAG] using dg
    have le' : l ∈ sides d := eq ▸ el
    have lg : l = g := by simpa [shape,la,gg] using le'
    exact ((rimAdj_iff_sides P).mp gl).1 lg.symm
  obtain ⟨_,fromA⟩ := arrival_rim_gates P r bound first arr sa (degrees a)
  obtain ⟨_,zaD,_,_,_,_⟩ := fromA d du da
  have zag := Disk.end_on_side zaD dg
  obtain ⟨x,y,xy,xq,yq,xw,yw,px,py⟩ :=
    negative_exceptional_tip_two_whites P r zero fan.2.1 fan.1 pureV neg
  have vx := Disk.facial_induced (G.symmetric _ _
    (exceptional_white_touches_raised_black P r rep cut qh opp xq xw px fan)) fan.2.1 xq
  have vy := Disk.facial_induced (G.symmetric _ _
    (exceptional_white_touches_raised_black P r rep cut qh opp yq yw py fan)) fan.2.1 yq
  obtain ⟨gq,x₀,hx₀,x₀g⟩ := doubleCut_lip_side_finds_flank P r fan arr neAG.symm zag xy vx vy
  have vX₀ : Touch q.val v x₀ := hx₀.elim (fun eq => eq.symm ▸ vx) (fun eq => eq.symm ▸ vy)
  have pureX₀ : Strict s (!s r) x₀ := hx₀.elim (fun eq => eq.symm ▸ px) (fun eq => eq.symm ▸ py)
  obtain ⟨y₀,E,adj,y₀q,white,_,lx₀,_,x₀E,y₀E,yHigh,EU,small⟩ :=
    doubleCut_wing_gate P r part ac bc cc sq rep cut qA qh opp ears fan vX₀ pureX₀
  have x₀q := (touch_ends vX₀).2
  obtain ⟨gE,_⟩ := doubleCut_flank_gate_side gq x₀q x₀g adj y₀q x₀E y₀E
  have Ed : E ≠ d := fun eq => small a (eq.symm ▸ da) aA
  have Ee : E = e := (rim_two_gates P (degrees g) de du eu EU dg eg gE).resolve_left Ed
  have middle := Disk.facial_induced adj (Disk.end_on_side x₀E (Ee ▸ el)) (Disk.end_on_side y₀E (Ee ▸ el))
  obtain ⟨_,fromB⟩ := arrival_rim_gates P r bound second hit sb (degrees b)
  obtain ⟨w',zE',wE',_,wHigh,zw⟩ := fromB e' e'u e'b
  have zwl := Disk.facial_induced (touch_adj (List.mem_toFinset.mp b.property) zw)
    (Disk.end_on_side zE' e'l) (Disk.end_on_side wE' e'l)
  have x₀b : x₀ ∉ b.val := fun mem =>
    qB (Subtype.ext (common_vertex_unique (cover_separates ac) qA bA x₀q mem))
  have xz : x₀ ≠ z := fun eq => x₀b (eq.symm ▸ hit.wedge.1)
  have ph := doubleCut_arm_height P r second
  have lz := (arrival_levels P r pFan hit).2.1
  rw [ph] at lz
  have lz' : level P r z = h := by omega
  have yw := doubleCut_wing_same_high P r ac bound qA pA qp pFan hit ph
    x₀q y₀q xz white lx₀ lz' middle zwl yHigh wHigh (rim_width P (degrees l))
  have yb : y₀ ∈ b.val := yw.symm ▸ (touch_ends zw).2
  have byTouch : Touch b.val z y₀ := yw.symm ▸ zw
  exact separated (ribbon_cross_level_adjacent P r part ac bc cc ra sq bases first second arr hit
    ⟨x₀q,yb,adj,y₀q,x₀b⟩ vX₀ byTouch)

omit part ac bc cc in
/-- When both source rays still continue past an old cut level, two
pure old ears place both actual terminal faces on the nonroot side. -/
theorem two_old_ears_put_terminals_opposite (sq : r.val.length = 4)
    {s : Face G → Bool} {h : ℕ} (cut : BoundaryAt s (level P r) h)
    (ears : 2 ≤ (lowWhites P r s h).card)
    {q t : Face G} (qs : 2 ≤ arity P r q) (ts : 2 ≤ arity P r t)
    (qt : q ≠ t) (qHigh : 6*h < height P r (corner q))
    (tHigh : 6*h < height P r (corner t)) :
    s q = !s r ∧ s t = !s r := by
  classical
  obtain ⟨w,wq⟩ := saddle_has_wedge P r qs
  obtain ⟨z,zt⟩ := saddle_has_wedge P r ts
  obtain ⟨a,ar,ab,endsQ⟩ := saddle_wedge_on_terminal_arm P r qs wq
  obtain ⟨b,br,bb,endsT⟩ := saddle_wedge_on_terminal_arm P r ts zt
  have abne : a ≠ b := fun same => qt (terminal_unique P r endsQ (same.symm ▸ endsT)).1
  obtain ⟨v,vm,u,um,vu⟩ := Finset.one_lt_card.mp (show 1 < (lowWhites P r s h).card by omega)
  obtain ⟨p,g,x,fx,xv,ph,_,sg⟩ := old_ear_arrival P r sq cut vm um vu
  obtain ⟨i,d,y,fy,yu,ih,_,sd⟩ := old_ear_arrival P r sq cut um vm vu.symm
  obtain ⟨c,j,left,cj⟩ := every_fan_on_arm P r fx
  obtain ⟨e,k,right,ek⟩ := every_fan_on_arm P r fy
  have jh : j = h := by have := xv.unitRise; omega
  have kh : k = h := by have := yu.unitRise; omega
  subst j
  subst k
  have ce : c ≠ e := by
    intro eq
    obtain ⟨rfl,rfl⟩ := left.deterministic P r (eq.symm ▸ right)
    exact vu (next_white_unique fx.2.1 xv.across yu.across xv.leftOld yu.leftOld)
  have rootBase {f : Fin n} {g : Face G} {x : Fin n} (arm : Arm P r f h g x) :
      f = a ∨ f = b := by
    by_contra! bad
    let roots := r.val.filter (fun i => !P.part i)
    have count : roots.length = 2 := by
      have total := (List.filter_append_perm P.part r.val).length_eq
      have whites := face_whites P r
      simp only [List.length_append] at total
      dsimp [roots]
      omega
    have fan := arm.base_fan P r
    have tooMany := packing_length [a,b,f] roots (by simp [abne,bad.1.symm,bad.2.symm])
      (by simp [roots,ar,br,ab,bb,fan.2.1,fan.1])
    simp [count] at tooMany
  have onShore {base : Fin n} {q₀ : Face G} {z₀ : Fin n}
      (ends : ArmEnds P r base q₀ z₀) (upper : 6*h < height P r (corner q₀)) :
      (base = c ∨ base = e) → s q₀ = !s r := by
    intro on
    obtain ⟨a₀,g₀,b₀,w₀,trace,arr,side⟩ := doubleCut_terminal_ear P r cut ends upper
    rcases on with rfl|rfl
    · obtain ⟨rfl,rfl⟩ := trace.deterministic P r left
      have wv := next_white_unique fx.2.1 arr.across xv.across arr.leftOld xv.leftOld
      have pure := (Finset.mem_filter.mp vm).2.2.2
      exact side.symm.trans (pure g₀ (wv ▸ arr.wedge.1))
    · obtain ⟨rfl,rfl⟩ := trace.deterministic P r right
      have wu := next_white_unique fy.2.1 arr.across yu.across arr.leftOld yu.leftOld
      have pure := (Finset.mem_filter.mp um).2.2.2
      exact side.symm.trans (pure g₀ (wu ▸ arr.wedge.1))
  have ca := rootBase left
  have eb := rootBase right
  have reachesQ : a = c ∨ a = e := by
    rcases ca with ca|cb
    · exact Or.inl ca.symm
    · exact Or.inr (eb.resolve_right (fun eb => ce (cb.trans eb.symm))).symm
  have reachesT : b = c ∨ b = e := by
    rcases ca with ca|cb
    · exact Or.inr (eb.resolve_left (fun ea => ce (ca.trans ea.symm))).symm
    · exact Or.inl cb.symm
  exact ⟨onShore endsQ qHigh reachesQ,onShore endsT tHigh reachesT⟩

/-- A balanced restored six-edge level cannot contain the two different
root-colored terminal saddles. Its high shore lies over a single square. -/
theorem no_balanced_old_six_below_two_terminals (sq : r.val.length = 4)
    (separated : ¬Disk.AdjacentSquares G)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun v => !R v))
    {s : Face G → Bool} {h : ℕ} (pos : 0 < h) (cut : BoundaryAt s (level P r) h)
    (zero : charge P s (!s r) = 0) (six : boundaryLength (G := G) (highShore P r s h) = 6)
    (covered : ∀ g, s g = !s r → ∃ v ∈ g.val, highShore P r s h v = true)
    {q t : Face G} (qs : 2 ≤ arity P r q) (ts : 2 ≤ arity P r t)
    (qt : q ≠ t) (qHigh : 6*h < height P r (corner q))
    (tHigh : 6*h < height P r (corner t)) : False := by
  have mass := original_ear_mass P r cut
  rw [six,zero] at mass
  have ⟨sq',st'⟩ := two_old_ears_put_terminals_opposite P r sq cut (by omega) qs ts qt qHigh tHigh
  obtain ⟨g,_,_,cap,gCol⟩ := Disk.cap_of_balanced_six P r sq cut zero pos six separated noThree
  obtain ⟨x,xq,xR⟩ := covered q sq'
  obtain ⟨y,yt,yR⟩ := covered t st'
  let c := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  have sameQ := saddle_root_color P r c proper qs
  have sameT := saddle_root_color P r c proper ts
  have eqQ := around_distinct G c proper xq (cap x xR) (sameQ.trans (gCol c proper).symm)
  have eqT := around_distinct G c proper yt (cap y yR) (sameT.trans (gCol c proper).symm)
  exact qt (eqQ.trans eqT.symm)

/-- At a band immediately below both terminals, two old saddle
contributions require a perimeter of at least twelve. -/
theorem no_negative_old_nine_before_same_height_terminals (ra : r.val ∈ A) (sq : r.val.length = 4)
    {s : Face G → Bool} {h : ℕ} (cut : BoundaryAt s (level P r) h)
    (neg : charge P s (!s r) = -1) (nine : boundaryLength (G := G) (highShore P r s h) = 9)
    {q t : Face G} (qs : 2 ≤ arity P r q) (ts : 2 ≤ arity P r t) (qt : q ≠ t)
    (qHeight : height P r (corner q) = 6*(h+1))
    (tHeight : height P r (corner t) = 6*(h+1)) : False := by
  classical
  have earMass := original_ear_mass P r cut
  rw [nine,neg] at earMass
  have ⟨sq',st'⟩ := two_old_ears_put_terminals_opposite P r sq cut (by omega) qs ts qt (by omega) (by omega)
  let c := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  have qa := root_color_mem r ra (saddle_root_color P r c proper qs)
  have ta := root_color_mem r ra (saddle_root_color P r c proper ts)
  let mass := faceMass P (highShore P r s h)
  have qMass : mass q.val = arity P r q := by
    simpa [mass,qHeight,sq'] using old_high_rim_face_mass P r cut q
  have tMass : mass t.val = arity P r t := by
    simpa [mass,tHeight,st'] using old_high_rim_face_mass P r cut t
  have nonneg (l : List (Fin n)) (la : l ∈ A) : 0 ≤ mass l := by
    let g : Face G := ⟨l,List.mem_toFinset.mpr (part.mem_iff.mp (by simp [la]))⟩
    change 0 ≤ mass g.val
    rw [show mass g.val = _ from old_high_rim_face_mass P r cut g]
    split <;> positivity
  have nd : A.Nodup := (List.nodup_append.mp (List.nodup_append.mp
    (part.nodup_iff.mpr (faces_nodup G))).1).1
  have sub : ({q.val,t.val} : Finset _) ⊆ A.toFinset := by
    intro l m
    rcases Finset.mem_insert.mp m with rfl|m
    · exact List.mem_toFinset.mpr qa
    · obtain rfl := Finset.mem_singleton.mp m
      exact List.mem_toFinset.mpr ta
  have le := Finset.sum_le_sum_of_subset_of_nonneg (f := mass) sub
    (fun l la _ => nonneg l (List.mem_toFinset.mp la))
  have ne : q.val ≠ t.val := fun eq => qt (Subtype.ext eq)
  rw [Finset.sum_insert (by simpa using ne),Finset.sum_singleton,List.sum_toFinset _ nd,qMass,tMass] at le
  have total := original_rim_class_mass P r cut ac
  change (boundaryLength (G := G) (highShore P r s h) : ℤ) = 3*(A.map mass).sum at total
  rw [nine] at total
  have qb : (2 : ℤ) ≤ (arity P r q : ℤ) := by exact_mod_cast qs
  have tb : (2 : ℤ) ≤ (arity P r t : ℤ) := by exact_mod_cast ts
  have bound : (arity P r q : ℤ) + (arity P r t : ℤ) ≤ (A.map mass).sum := le
  have eq : (9 : ℤ) = 3*(A.map mass).sum := by exact total
  linarith

#print axioms no_balanced_old_six_below_two_terminals
#print axioms no_negative_old_nine_before_same_height_terminals
#print axioms two_old_ears_put_terminals_opposite
#print axioms no_negative_nine_before_regular_band
end HeZhang.FacialMap.Sphere.Branch222
