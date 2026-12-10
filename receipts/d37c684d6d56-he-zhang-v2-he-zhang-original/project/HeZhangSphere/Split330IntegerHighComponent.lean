import HeZhangSphere.Split330IntegerHighPorts

namespace HeZhang.FacialMap.Sphere.Branch330

open Site Fold Branch600

variable {n : ℕ} {G : Map n} {P : Bipartition G} {r t : Face G}
variable {A B C : List (List (Fin n))}

private theorem rim_below_section {g : Face G} {v : Fin n} (vg : v ∈ g.val) {h : ℕ}
    (gh : height P r (corner g) < 6*h) : level P r v < h := by
  have rad := height_of_radius P r vg
  have mod := height_mod P r (corner g)
  simp [phase] at mod
  unfold level
  cases c : P.part v <;> simp [phase,c] at rad <;> omega

private theorem rim_at_or_above_saddle {v : Fin n}
    (hi : height P r (corner t)/6 ≤ level P r v) :
    height P r (corner t) < height P r (center v) := by
  have tm := height_mod P r (corner t)
  simp [phase] at tm
  have vm := height_mod P r (center v)
  unfold level at hi
  cases color : P.part v <;> simp [phase,color] at vm <;> omega

private theorem repaired_le_old (d : PureIntegerRoute P r t A B) (v : Fin n) :
    d.f v ≤ level P r v := by
  rcases d.bands.range P r v with h|h <;> unfold initial at h <;> linarith

private theorem high_port_side_lower (d : PureIntegerRoute P r t A B)
    (i : Fin (d.top+1)) {g : Face G} (side : g ∈ sides (d.route.removed i)) :
    6*(i.val+1) ≤ height P r (corner g) := by
  by_contra! hl
  obtain ⟨xs,ys⟩ := side_contains side
  have low {v : Fin n} (vg : v ∈ g.val) : ¬ ((i.val+1 : ℕ) : ℚ) ≤ d.f v := by
    have lv := rim_below_section vg hl
    have cast : (level P r v : ℚ) < ((i.val+1 : ℕ) : ℚ) := by exact_mod_cast lv
    exact not_le_of_gt ((repaired_le_old d v).trans_lt cast)
  have pos := (d.route.port i).2.2
  simp only [load,integerSection,indicator,low xs,low ys,decide_false,if_false,sub_self,ite_self,
    lt_self_iff_false] at pos

private theorem high_port_head_side (d : PureIntegerRoute P r t A B) (i : Fin (d.top+1)) :
    head d.orientation (d.route.removed i) ∈ sides (d.route.removed i) := by
  rw [main_sides d.orientation]; simp

/-- Every removed port strictly above the saddle is an actual port in
the B component. This follows backwards along the route from its exit. -/
theorem PureIntegerRoute.upper_ports_in_B_component (d : PureIntegerRoute P r t A B)
    (i : Fin (d.top+1)) (upper : height P r (corner t) < 6*(i.val+1)) :
    (∀ g ∈ sides (d.route.removed i),
      Via (fun z => height P r (corner t) < height P r z) (corner g) (corner d.peaks.bPeak)) := by
  let D (z : Site G) := height P r (corner t) < height P r z
  let T (i : Fin (d.top+1)) :=
    height P r (corner t) < 6*(i.val+1) →
      ∀ g ∈ sides (d.route.removed i), Via D (corner g) (corner d.peaks.bPeak)
  have sameEdge {e : Edge G} {g h : Face G} (gs : g ∈ sides e) (hs : h ∈ sides e)
      (gh : D (corner g)) (hb : Via D (corner h) (corner d.peaks.bPeak)) :
      Via D (corner g) (corner d.peaks.bPeak) := by
    have xg := (side_contains gs).1
    have xh := d.peaks.rim_in_B_component P r hb (side_contains hs).1
    exact ⟨gh,(Relation.ReflTransGen.single ⟨Spoke.out xg,gh,xh.1⟩).trans xh.2⟩
  have visit : ∀ i, T i := Fin.reverseInduction (motive := T) (by
    intro high g side
    have exit : Via D (corner d.exit) (corner d.peaks.bPeak) := by
      rcases d.exit_component with equal|path
      · rw [Fin.val_last,←d.exit_height,equal] at high
        exact (Nat.lt_irrefl _ high).elim
      · exact path
    have tailExit := d.route.arrive
    have exitSide : d.exit ∈ sides (d.route.removed (Fin.last d.top)) :=
      Eq.mp (congrArg (fun g : Face G => g ∈ sides (d.route.removed (Fin.last d.top))) tailExit)
        (main_tail_side _ _)
    exact sameEdge side exitSide
      (high.trans_le (high_port_side_lower d _ side)) exit) (by
    intro j ih high g side
    have jHi : height P r (corner t) < 6*(j.succ.val+1) := by
      change height P r (corner t) < 6*(j.val+1) at high
      change height P r (corner t) < 6*(j.val+1+1)
      omega
    let a := tail d.orientation (d.route.removed j.castSucc)
    let b := head d.orientation (d.route.removed j.succ)
    have bPath : Via D (corner b) (corner d.peaks.bPeak) :=
      ih jHi b (high_port_head_side d _)
    have aSide : a ∈ sides (d.route.removed j.castSucc) := main_tail_side _ _
    have aHi : D (corner a) := high.trans_le (high_port_side_lower d _ aSide)
    obtain ⟨e,et,eh⟩ := d.route.link j.val (by have := j.isLt; omega)
    change tail d.orientation e = a at et
    change head d.orientation e = b at eh
    have es : sides e = {a,b} := by rw [main_sides,et,eh]
    have aPath := sameEdge (by rw [es]; simp : a ∈ sides e)
      (by rw [es]; simp : b ∈ sides e) aHi bPath
    exact sameEdge side aSide (high.trans_le (high_port_side_lower d _ side)) aPath)
  exact visit i upper

private theorem repaired_natural (d : PureIntegerRoute P r t A B)
    (above : 0 < height P r (corner t)/6) :
    ∀ v, ∃ k : ℕ, d.f v = k := by
  intro v
  rcases d.bands.range P r v with same|minus
  · exact ⟨_,same⟩
  by_cases hv : level P r v = 0
  · exact ⟨_,d.fixed v (by omega)⟩
  · refine ⟨level P r v-1,?_⟩
    rw [minus,initial,Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hv),Nat.cast_one]

/-- An upper missed bond is wholly in the unmodified B component.
Its old and repaired boundary levels agree. -/
theorem PureIntegerRoute.upper_missed_bond
    (d : PureIntegerRoute P r t A B)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (saddle : 2 ≤ arity P r t)
    (none : ∀ v, ¬Critical P r (center v))
    (p : IntegerBackbone d.orientation (supp P d.f) r d.peaks.bPeak (d.top+1))
    (removed : p.removed = d.route.removed)
    {s : Face G → Bool} (closed : ∀ e ∈ p.edgeSet, s (tail d.orientation e) = true →
      s (head d.orientation e) = true)
    (ct : ConnectedSide (fun g => s g = true)) (cf : ConnectedSide (fun g => s g = false))
    {i : Fin (d.top+1)} (upper : height P r (corner t) < 6*(i.val+1))
    (outT : s (tail d.orientation (p.removed i)) = true)
    (outH : s (head d.orientation (p.removed i)) = false) :
    ∀ (e : Edge G), BondEdge s e → ∀ v, atVertex v e →
      (level P r v = i.val ∨ level P r v = i.val+1) ∧
      Via (fun z => height P r (corner t) < height P r z) (center v) (corner d.peaks.bPeak) := by
  obtain ⟨v,w,vw,low,_,_⟩ := no_fractional_integer_kind P r part ac bc cc qa qb qc ra sq none saddle
  have heightPos : 0 < height P r (corner t)/6 := by
    have lt := low.2.2.1
    have hm := height_mod P r (corner t)
    simp [phase] at hm
    omega
  have sections (j : Fin (d.top+1)) :
      0 < load P (integerSection d.f (j.val+1)) (p.removed j) := by
    rw [removed]
    exact (d.route.port j).2.2
  have levels := p.missed_port_levels d.compatible d.binary (repaired_natural d heightPos)
    sections closed ct cf outT outH
  let D (z : Site G) := height P r (corner t) < height P r z
  have aCut : BondEdge s (p.removed i) := by
    unfold BondEdge
    cases c : d.orientation.part (src G (p.removed i)) <;>
      simp [tail,head,c] at outT outH <;> simp [outT,outH]
  have high {e : Edge G} (cross : BondEdge s e) : D (center (src G e)) ∧ D (center (dst G e)) := by
    have fromBound {x : Fin n} (val : d.f x = i.val ∨ d.f x = (i.val+1 : ℕ)) : D (center x) := by
      have le := repaired_le_old d x
      have lb : (i.val : ℚ) ≤ (level P r x : ℚ) := by
        rcases val with h|h <;> rw [h] at le
        · exact le
        · push_cast at le
          linarith
      have lb' : i.val ≤ level P r x := by exact_mod_cast lb
      exact rim_at_or_above_saddle (show height P r (corner t)/6 ≤ level P r x by omega)
    exact ⟨fromBound (levels e cross).1,fromBound (levels e cross).2⟩
  have start : Via D (center (src G (p.removed i))) (corner d.peaks.bPeak) := by
    rw [removed]
    have side := main_tail_side d.orientation (d.route.removed i)
    exact d.peaks.rim_in_B_component P r (d.upper_ports_in_B_component i upper _ side)
      (side_contains side).1
  have along {x : Fin n} (walk : Reach (BoundaryAdjacent s) [] (src G (p.removed i)) x) :
      Via D (center x) (corner d.peaks.bPeak) := by
    induction walk with
    | start _ => exact start
    | @step a b _ adj _ ih =>
      obtain ⟨e,cut,⟨es,ed⟩|⟨es,ed⟩⟩ := adj
      · have step : Spoke (center b) (center a) :=
          .across (by rw [←es,←ed]; exact G.symmetric _ _ (adjacent G e.val))
        exact ⟨ed ▸ (high cut).2,(Relation.ReflTransGen.single ⟨step,ed ▸ (high cut).2,ih.1⟩).trans ih.2⟩
      · have step : Spoke (center b) (center a) :=
          .across (by rw [←es,←ed]; exact adjacent G e.val)
        exact ⟨es ▸ (high cut).1,(Relation.ReflTransGen.single ⟨step,es ▸ (high cut).1,ih.1⟩).trans ih.2⟩
  intro e cross v inc
  obtain ⟨l,u⟩ := bond_boundary_connected s ct cf aCut e cross
  have path : Via D (center v) (corner d.peaks.bPeak) :=
    inc.elim (fun eq => eq.symm ▸ along l) (fun eq => eq.symm ▸ along u)
  have band : d.f v = i.val ∨ d.f v = (i.val+1 : ℕ) :=
    inc.elim (fun eq => eq.symm ▸ (levels e cross).1) (fun eq => eq.symm ▸ (levels e cross).2)
  have same := d.peaks.inward_fixed_on_B_component P r part ac bc cc qa qb qc ra sq saddle none
    d.uses d.fixed path
  rw [same,initial] at band
  exact ⟨band.imp (fun eq => by exact_mod_cast eq) (fun eq => by exact_mod_cast eq),path⟩

/-- On a strict upper missed bond, the repaired port pair is precisely
the pair of old selected crossings. Both edges belong to the actual
cutoff layer and lie in the B component. -/
theorem PureIntegerRoute.upper_missed_port_pair
    (d : PureIntegerRoute P r t A B)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (saddle : 2 ≤ arity P r t)
    (none : ∀ v, ¬Critical P r (center v))
    (p : IntegerBackbone d.orientation (supp P d.f) r d.peaks.bPeak (d.top+1))
    (removed : p.removed = d.route.removed)
    {s : Face G → Bool} (closed : ∀ e ∈ p.edgeSet, s (tail d.orientation e) = true →
      s (head d.orientation e) = true)
    (ct : ConnectedSide (fun g => s g = true)) (cf : ConnectedSide (fun g => s g = false))
    {i : Fin (d.top+1)} (upper : height P r (corner t) < 6*(i.val+1))
    (outT : s (tail d.orientation (p.removed i)) = true)
    (outH : s (head d.orientation (p.removed i)) = false) :
    ∃ back : Edge G, back ≠ p.removed i ∧
      s (tail d.orientation back) = false ∧ s (head d.orientation back) = true ∧
      (∀ e : Edge G, BondEdge s e ∧ selected P r e ↔ e = p.removed i ∨ e = back) ∧
      ∀ e : Edge G, e = p.removed i ∨ e = back →
        0 < load P (layerPotential P r (i.val+1)) e ∧
        ∀ g ∈ sides e, height P r (corner g) = 6*(i.val+1) ∧
          Via (fun z => height P r (corner t) < height P r z) (corner g) (corner d.peaks.bPeak) := by
  obtain ⟨v,w,vw,low,_,_⟩ := no_fractional_integer_kind P r part ac bc cc qa qb qc ra sq none saddle
  have heightPos : 0 < height P r (corner t)/6 := by
    have lt := low.2.2.1
    have hm := height_mod P r (corner t)
    simp [phase] at hm
    omega
  have sections (j : Fin (d.top+1)) :
      0 < load P (integerSection d.f (j.val+1)) (p.removed j) := by
    rw [removed]
    exact (d.route.port j).2.2
  obtain ⟨back,ne,bt,bh,hit,ports⟩ := p.missed_ports d.compatible d.binary
    (repaired_natural d heightPos) sections closed outT outH
  have boundary := d.upper_missed_bond part ac bc cc qa qb qc ra sq saddle none p
    removed closed ct cf upper outT outH
  have same {e : Edge G} (cut : BondEdge s e) {v : Fin n} (ve : atVertex v e) :
      d.f v = initial P r v :=
    d.peaks.inward_fixed_on_B_component P r part ac bc cc qa qb qc ra sq saddle none
      d.uses d.fixed (boundary e cut v ve).2
  have old {e : Edge G} (cut : BondEdge s e) : e ∈ supp P d.f ↔ selected P r e := by
    have loadEq : load P d.f e = load P (initial P r) e := by
      unfold load
      rw [same cut (.inl rfl),same cut (.inr rfl)]
    simp only [supp,Finset.mem_filter,Finset.mem_univ,true_and,loadEq]
    unfold initial
    rw [height_load]
    split_ifs with h <;> simp [h]
  refine ⟨back,ne,bt,bh,fun e => ?_,?_⟩
  · exact ⟨fun ⟨cut,es⟩ => (ports e).mp ⟨cut,(old cut).mpr es⟩,fun port => by
      obtain ⟨cut,es⟩ := (ports e).mpr port
      exact ⟨cut,(old cut).mp es⟩⟩
  · intro e port
    have cut := ((ports e).mpr port).1
    have repaired := port.elim (fun eq => eq.symm ▸ sections i) (fun eq => eq.symm ▸ hit)
    have positive : 0 < load P (layerPotential P r (i.val+1)) e := by
      have point {v : Fin n} (ve : atVertex v e) :
          integerSection d.f (i.val+1) v = layerPotential P r (i.val+1) v := by
        simp only [integerSection,indicator,decide_eq_true_eq,layerPotential,same cut ve,initial]
        norm_cast
      unfold load at repaired ⊢
      rw [point (.inl rfl),point (.inr rfl)] at repaired
      exact repaired
    refine ⟨positive,fun g side => ?_⟩
    have level := positive_arc_layer P r _ positive g side
    have gHigh : height P r (corner t) < height P r (corner g) := level ▸ upper
    have xB := (boundary e cut (src G e) (.inl rfl)).2
    exact ⟨level,⟨gHigh,(Relation.ReflTransGen.single
      ⟨Spoke.out (side_contains side).1,gHigh,xB.1⟩).trans xB.2⟩⟩

/-- Every vertex affected by the inward repair is on the strict A
side of the saddle. Thus the exceptional vertices of a saddle cut
are attached to the A component. -/
theorem PureIntegerRoute.changed_in_A_component
    (d : PureIntegerRoute P r t A B)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (saddle : 2 ≤ arity P r t)
    (none : ∀ v, ¬Critical P r (center v))
    {v : Fin n} (changed : d.f v ≠ initial P r v) :
    Via (fun z => height P r (corner t) < height P r z) (center v) (corner d.peaks.aPeak) := by
  have hi : height P r (corner t)/6 ≤ level P r v :=
    Nat.le_of_not_gt (fun low => changed (d.fixed v low))
  exact (d.peaks.cover _ (rim_at_or_above_saddle hi)).resolve_right (fun bPath =>
    changed (d.peaks.inward_fixed_on_B_component P r part ac bc cc qa qb qc ra sq
      saddle none d.uses d.fixed bPath))

/-- A cut through the saddle section has only the two crossed support
ports and at most four boundary vertices changed by the repair. The
vertices at the highest possible old level all occur among these four. -/
theorem PureIntegerRoute.saddle_missed_ports
    (d : PureIntegerRoute P r t A B)
    (p : IntegerBackbone d.orientation (supp P d.f) r d.peaks.bPeak (d.top+1))
    (removed : p.removed = d.route.removed)
    {s : Face G → Bool} (closed : ∀ e ∈ p.edgeSet, s (tail d.orientation e) = true →
      s (head d.orientation e) = true)
    (ct : ConnectedSide (fun g => s g = true)) (cf : ConnectedSide (fun g => s g = false))
    {i : Fin (d.top+1)} (atSaddle : 6*(i.val+1) = height P r (corner t))
    (outT : s (tail d.orientation (p.removed i)) = true)
    (outH : s (head d.orientation (p.removed i)) = false) :
    ∃ (back : Edge G) (moves : Finset (Fin n)), back ≠ p.removed i ∧ moves.card ≤ 4 ∧
      s (tail d.orientation back) = false ∧ s (head d.orientation back) = true ∧
      (∀ v ∈ moves, d.f v ≠ initial P r v) ∧
      (∀ e : Edge G, BondEdge s e ∧ e ∈ supp P d.f ↔ e = p.removed i ∨ e = back) ∧
      ∀ (e : Edge G), BondEdge s e → ∀ v, atVertex v e →
        i.val ≤ level P r v ∧ level P r v ≤ i.val+2 ∧
        (d.f v ≠ initial P r v → v ∈ moves) ∧ (level P r v = i.val+2 → v ∈ moves) := by
  classical
  have ht : height P r (corner t)/6 = i.val+1 := by omega
  have natural := repaired_natural d (by omega)
  have sections (j : Fin (d.top+1)) :
      0 < load P (integerSection d.f (j.val+1)) (p.removed j) := by
    rw [removed]
    exact (d.route.port j).2.2
  obtain ⟨back,ne,bt,bh,_,ports⟩ := p.missed_ports d.compatible d.binary natural
    sections closed outT outH
  have levels := p.missed_port_levels d.compatible d.binary natural sections closed ct cf outT outH
  obtain ⟨a,x,y,_,first⟩ := d.first
  obtain ⟨next,wide,fromNext⟩ :
      ∃ next : Finset (Fin n), next.card ≤ 2 ∧
        ∀ v, level P r v = i.val+2 → d.f v ≠ initial P r v → v ∈ next := by
    rcases d.bands (i.val+2) with keep|⟨q,z,b,w,_,_,_,values⟩
    · exact ⟨∅,by simp,fun v level ne => (ne (keep v level)).elim⟩
    · refine ⟨{b,w},?_,?_⟩
      · exact (Finset.card_insert_le b {w}).trans (by simp)
      · intro v level ne
        by_contra outside
        simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at outside
        exact ne (by simp [values v level,outside.1,outside.2])
  let possible : Finset (Fin n) := {x,y} ∪ next
  let moves := possible.filter (fun v => d.f v ≠ initial P r v)
  have firstCard : ({x,y} : Finset (Fin n)).card ≤ 2 :=
    (Finset.card_insert_le x {y}).trans (by simp)
  have wideMoves : moves.card ≤ 4 :=
    (Finset.card_filter_le _ _).trans ((Finset.card_union_le _ _).trans (by omega))
  refine ⟨back,moves,ne,wideMoves,bt,bh,fun _ v => (Finset.mem_filter.mp v).2,ports,?_⟩
  intro e cross v incident
  have band : d.f v = i.val ∨ d.f v = (i.val+1 : ℕ) :=
    incident.elim (fun eq => eq.symm ▸ (levels e cross).1) (fun eq => eq.symm ▸ (levels e cross).2)
  obtain ⟨lower,upper⟩ : i.val ≤ level P r v ∧ level P r v ≤ i.val+2 := by
    have estimates : (i.val : ℚ) ≤ level P r v ∧ (level P r v : ℚ) ≤ (i.val : ℚ)+2 := by
      rcases band with lo|hi <;> rcases d.bands.range P r v with same|minus <;>
        simp only [initial,Nat.cast_add,Nat.cast_one] at * <;> constructor <;> linarith
    exact ⟨by exact_mod_cast estimates.1,by exact_mod_cast estimates.2⟩
  have changed (hv : d.f v ≠ initial P r v) : v ∈ moves := by
    apply Finset.mem_filter.mpr
    refine ⟨?_,hv⟩
    have bound : i.val+1 ≤ level P r v :=
      Nat.le_of_not_gt (fun low => hv (d.fixed v (by omega)))
    by_cases nextBand : level P r v = i.val+2
    · exact Finset.mem_union_right _ (fromNext v nextBand hv)
    · have firstBand : level P r v = height P r (corner t)/6 := by omega
      apply Finset.mem_union_left
      by_contra outside
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at outside
      exact hv (by simp [first v firstBand,outside.1,outside.2])
  refine ⟨lower,upper,changed,fun top => changed ?_⟩
  intro old
  simp only [initial,top,Nat.cast_add,Nat.cast_ofNat] at old
  rcases band with h|h <;> push_cast at h <;> linarith

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.PureIntegerRoute.upper_ports_in_B_component

#print axioms HeZhang.FacialMap.Sphere.Branch330.PureIntegerRoute.upper_missed_bond

#print axioms HeZhang.FacialMap.Sphere.Branch330.PureIntegerRoute.saddle_missed_ports

#print axioms HeZhang.FacialMap.Sphere.Branch330.PureIntegerRoute.upper_missed_port_pair

#print axioms HeZhang.FacialMap.Sphere.Branch330.PureIntegerRoute.changed_in_A_component
