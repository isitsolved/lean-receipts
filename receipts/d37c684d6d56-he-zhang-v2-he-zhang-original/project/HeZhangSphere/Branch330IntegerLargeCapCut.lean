import HeZhangSphere.Split330IntegerHighShore
import HeZhangSphere.Branch330IntegerCapped

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
open private strict_higher_spoke from HeZhangSphere.Branch330IntegerLargeCap
open private repaired_natural from HeZhangSphere.Split330IntegerHighComponent
open private BoundaryFree shore_of_clear_path clear_path from HeZhangSphere.Split330IntegerHighShore
variable {n : ℕ} {G : Map n} {P : Bipartition G} {r t : Face G}
variable {A B C : List (List (Fin n))}

private theorem cap_boundary_values {d : PureIntegerRoute P r t A B}
    (p : PureIntegerCapped d) {s : Face G → Bool} (closed : p.path.Closed s)
    (ct : ConnectedSide (fun g => s g = true)) (cf : ConnectedSide (fun g => s g = false))
    {i : Fin (d.top+1)} (below : 6*(i.val+1) < height P r (corner t))
    (outT : s (tail d.orientation (p.path.removed i)) = true)
    (outH : s (head d.orientation (p.path.removed i)) = false) :
    ∀ e : Edge G, BondEdge s e → ∀ v, atVertex v e →
      (d.f v = i.val ∨ d.f v = (i.val+1 : ℕ)) := by
  have ht : 0 < height P r (corner t)/6 := by omega
  have sections (j : Fin (d.top+1)) :
      0 < load P (integerSection d.f (j.val+1)) (p.path.removed j) := by
    rw [p.sameRemoved]
    exact (d.route.port j).2.2
  have levels := p.path.missed_port_levels d.compatible d.binary (repaired_natural d ht)
    sections closed ct cf outT outH
  intro e hit v hv
  obtain ⟨l,r'⟩ := levels e hit
  rcases hv with hs|ht
  · exact hs ▸ l
  · exact ht ▸ r'

private theorem cap_boundary_old_range {d : PureIntegerRoute P r t A B}
    {v : Fin n} {i : ℕ} (val : d.f v = i ∨ d.f v = (i+1 : ℕ)) :
    i ≤ level P r v ∧ level P r v ≤ i+2 := by
  obtain ⟨l,u⟩ : (i : ℚ) ≤ d.f v ∧ d.f v ≤ ((i+1 : ℕ) : ℚ) := by
    rcases val with v|v
    · rw [v]; push_cast; constructor <;> linarith
    · rw [v]; push_cast; constructor <;> linarith
  have bound : (i : ℚ) ≤ (level P r v : ℚ) ∧
      (level P r v : ℚ) ≤ ((i+2 : ℕ) : ℚ) := by
    rcases d.bands.range P r v with use|moved
    · unfold initial at use
      rw [use] at l u
      push_cast at u ⊢
      exact ⟨l,by linarith⟩
    · unfold initial at moved
      rw [moved] at l u
      push_cast at u ⊢
      constructor <;> linarith
  exact ⟨by exact_mod_cast bound.1,by exact_mod_cast bound.2⟩

private theorem cap_boundary_old_values {d : PureIntegerRoute P r t A B}
    {v : Fin n} {i : ℕ} (gap : 6*(i+2) < height P r (corner t))
    (val : d.f v = i ∨ d.f v = (i+1 : ℕ)) :
    level P r v = i ∨ level P r v = i+1 := by
  have tm := height_mod P r (corner t)
  simp [phase] at tm
  have upper := (cap_boundary_old_range val).2
  have stable := d.fixed v (by omega)
  rw [stable,initial] at val
  exact val.imp (fun eq => by exact_mod_cast eq) (fun eq => by exact_mod_cast eq)

private theorem IntegerBackbone.root_false_peak_true {Q : Bipartition G}
    {S : Finset (Edge G)} {q : Face G} {m : ℕ} (p : IntegerBackbone Q S r q m)
    {s : Face G → Bool} (closed : p.Closed s) {i : Fin m}
    (outT : s (tail Q (p.removed i)) = true) (outH : s (head Q (p.removed i)) = false) :
    s r = false ∧ s q = true := by
  have negative : s r = false := by
    cases sr : s r
    · rfl
    · exact (Bool.false_ne_true (outH.symm.trans (p.follow s closed (p.from_root i) sr))).elim
  exact ⟨negative,p.follow s closed (p.to_peak i) outT⟩

/-- Below the saddle's final incoming band, a missed cut has precisely the
ordinary strict height sides away from its cutoff layer. Both high caps
are on the B peak side because the saddle rim connects them above the cut. -/
theorem PureIntegerCapped.lower_missed_shores {d : PureIntegerRoute P r t A B}
    (p : PureIntegerCapped d)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4)
    (none : ∀ v, ¬Critical P r (center v))
    {s : Face G → Bool} (closed : p.path.Closed s)
    (ct : ConnectedSide (fun g => s g = true)) (cf : ConnectedSide (fun g => s g = false))
    {i : Fin (d.top+1)} (gap : 6*(i.val+2) < height P r (corner t))
    (outT : s (tail d.orientation (p.path.removed i)) = true)
    (outH : s (head d.orientation (p.path.removed i)) = false) :
    s r = false ∧ s d.peaks.bPeak = true ∧
      (∀ g, height P r (corner g) < 6*(i.val+1) → s g = false) ∧
      (∀ g, 6*(i.val+1) < height P r (corner g) → s g = true) := by
  have vals := cap_boundary_values p closed ct cf (by omega : 6*(i.val+1) < _) outT outH
  have ranks (e : Edge G) (hit : BondEdge s e) (v : Fin n) (ve : atVertex v e) :
      level P r v = i.val ∨ level P r v = i.val+1 :=
    cap_boundary_old_values gap (vals e hit v ve)
  obtain ⟨rootF,peakT⟩ := p.path.root_false_peak_true closed outT outH
  have safeLow (z : Site G) (lt : height P r z < 6*i.val+2) : BoundaryFree s z := by
    cases z with
    | corner _ => trivial
    | center v =>
      intro e ve hit
      have hm := height_mod P r (center v)
      have rank := ranks e hit v ve
      unfold level at rank
      cases co : P.part v <;> simp [phase,co] at hm <;> omega
  have safeHigh (z : Site G) (gt : 6*(i.val+1)+4 < height P r z) : BoundaryFree s z := by
    cases z with
    | corner _ => trivial
    | center v =>
      intro e ve hit
      have hm := height_mod P r (center v)
      have rank := ranks e hit v ve
      unfold level at rank
      cases co : P.part v <;> simp [phase,co] at hm <;> omega
  have low (g : Face G) (gh : height P r (corner g) < 6*(i.val+1)) : s g = false := by
    have gm := height_mod P r (corner g)
    simp [phase] at gm
    have gLow : height P r (corner g) < 6*i.val+2 := by omega
    have rLow : height P r (corner r) < 6*i.val+2 := by rw [root_height]; omega
    have route := spoke_low_connected P r gLow rLow
    exact (shore_of_clear_path (clear_path route safeLow)).trans rootF
  let D (z : Site G) := height P r (corner t) < height P r z
  have upperClear (z : Site G) (hi : D z) : BoundaryFree s z := by
    apply safeHigh
    change height P r (corner t) < height P r z at hi
    omega
  obtain ⟨a,wa,aPath⟩ := d.peaks.aRim
  obtain ⟨b,bt,bPath⟩ := d.peaks.bRim
  have toSaddle {x : Fin n} (xt : x ∈ t.val) {q : Face G} (path : Via D (center x) (corner q)) :
      s t = s q := by
    have ray := clear_path path upperClear
    exact shore_of_clear_path ⟨trivial,(Relation.ReflTransGen.single
      ⟨Spoke.out xt,trivial,ray.1⟩).trans ray.2⟩
  have aTrue : s d.peaks.aPeak = true :=
    (toSaddle wa.onFace aPath).symm.trans ((toSaddle bt bPath).trans peakT)
  have noPeak := no_fractional_center_peak P r part ac bc cc qa qb qc ra sq none
  refine ⟨rootF,peakT,low,?_⟩
  intro g gh
  have gm := height_mod P r (corner g)
  simp [phase] at gm
  have high : 6*(i.val+1)+4 < height P r (corner g) := by omega
  obtain ⟨q,qr,zero,_,route⟩ := via_up_to_positive_integer_peak P r noPeak high
  have same := shore_of_clear_path (clear_path route safeHigh)
  rcases ((d.peaks.vacancies q).mp zero).resolve_left qr with qa'|qb'
  · exact same.trans (qa'.symm ▸ aTrue)
  · exact same.trans (qb'.symm ▸ peakT)

private theorem path_stays_in_component {D : Site G → Prop} {x y p : Site G}
    (path : Via D x y) (fromX : Via D x p) :
    Via (fun z => Via D z p) x y := by
  let E (z : Site G) := Via D z p
  have walk : Relation.ReflTransGen (fun u v => Spoke u v ∧ E u ∧ E v) x y := by
    obtain ⟨_,route⟩ := path
    induction route with
    | refl => exact .refl
    | @tail b c _ last ih =>
      have current : E b := by
        have old : Via D x b := ⟨fromX.1,ih.mono (fun _ _ e => ⟨e.1,e.2.1.1,e.2.2.1⟩)⟩
        exact ⟨(via_symm old).1,(via_symm old).2.trans fromX.2⟩
      have jump := via_symm (show Via D b c from ⟨last.2.1,.single last⟩)
      exact ih.tail ⟨last.1,current,⟨jump.1,jump.2.trans current.2⟩⟩
  exact ⟨fromX,walk⟩

/-- In the band immediately below the saddle the B cap and the saddle
are on the high shore. The entire strict A cap has the shore of its
own peak, which may differ from the B cap. -/
theorem PureIntegerCapped.last_lower_missed_shores {d : PureIntegerRoute P r t A B}
    (p : PureIntegerCapped d)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (saddle : 2 ≤ arity P r t)
    (none : ∀ v, ¬Critical P r (center v))
    {s : Face G → Bool} (closed : p.path.Closed s)
    (ct : ConnectedSide (fun g => s g = true)) (cf : ConnectedSide (fun g => s g = false))
    {i : Fin (d.top+1)} (last : 6*(i.val+2) = height P r (corner t))
    (outT : s (tail d.orientation (p.path.removed i)) = true)
    (outH : s (head d.orientation (p.path.removed i)) = false) :
    s r = false ∧ s d.peaks.bPeak = true ∧ s t = true ∧
      (∀ g, height P r (corner g) < 6*(i.val+1) → s g = false) ∧
      (∀ g, Via (fun z => height P r (corner t) < height P r z) (corner g) (corner d.peaks.aPeak) →
        s g = s d.peaks.aPeak) ∧
      (∀ g, Via (fun z => height P r (corner t) < height P r z) (corner g) (corner d.peaks.bPeak) →
        s g = true) := by
  have vals := cap_boundary_values p closed ct cf (by omega : 6*(i.val+1) < _) outT outH
  have ranks (e : Edge G) (hit : BondEdge s e) (v : Fin n) (ve : atVertex v e) :
      i.val ≤ level P r v ∧ level P r v ≤ i.val+2 := cap_boundary_old_range (vals e hit v ve)
  obtain ⟨rootF,peakT⟩ := p.path.root_false_peak_true closed outT outH
  have low (g : Face G) (gh : height P r (corner g) < 6*(i.val+1)) : s g = false := by
    have gm := height_mod P r (corner g)
    simp [phase] at gm
    have gLow : height P r (corner g) < 6*i.val+2 := by omega
    have rLow : height P r (corner r) < 6*i.val+2 := by rw [root_height]; omega
    have safe (z : Site G) (lt : height P r z < 6*i.val+2) : BoundaryFree s z := by
      cases z with
      | corner _ => trivial
      | center v =>
        intro e ve hit
        have hm := height_mod P r (center v)
        have rank := (ranks e hit v ve).1
        unfold level at rank
        cases co : P.part v <;> simp [phase,co] at hm <;> omega
    exact (shore_of_clear_path (clear_path (spoke_low_connected P r gLow rLow) safe)).trans rootF
  let D (z : Site G) := height P r (corner t) < height P r z
  have bSafe (z : Site G) (toB : Via D z (corner d.peaks.bPeak)) : BoundaryFree s z := by
    cases z with
    | corner _ => trivial
    | center v =>
      intro e ve hit
      have atH : D (center v) := toB.1
      change height P r (corner t) < height P r (center v) at atH
      have vl : i.val+2 ≤ level P r v := by unfold level; omega
      have fixed := d.peaks.inward_fixed_on_B_component P r part ac bc cc qa qb qc ra sq
        saddle none d.uses d.fixed toB
      have bad := vals e hit v ve
      rw [fixed,initial] at bad
      rcases bad with eq|eq
      · have eq' : level P r v = i.val := by exact_mod_cast eq
        omega
      · have eq' : level P r v = i.val+1 := by exact_mod_cast eq
        omega
  have bClear {x y : Site G} (fromX : Via D x (corner d.peaks.bPeak)) (xy : Via D x y) :
      Via (BoundaryFree s) x y :=
    clear_path (path_stays_in_component xy fromX) bSafe
  obtain ⟨u,ut,uB⟩ := d.peaks.bRim
  have tB : Via (BoundaryFree s) (corner t) (corner d.peaks.bPeak) :=
    ⟨trivial,(Relation.ReflTransGen.single ⟨Spoke.out ut,trivial,bSafe _ uB⟩).trans
      (bClear uB uB).2⟩
  have tHigh := (shore_of_clear_path tB).trans peakT
  have noPeak := no_fractional_center_peak P r part ac bc cc qa qb qc ra sq none
  refine ⟨rootF,peakT,tHigh,low,?_,fun g gB => (shore_of_clear_path (bClear gB gB)).trans peakT⟩
  intro g gA
  let K := 6*(i.val+2)+4
  have gm := height_mod P r (corner g)
  simp [phase] at gm
  have gh : D (corner g) := gA.1
  have high : K < height P r (corner g) := by
    change height P r (corner t) < height P r (corner g) at gh
    unfold K
    omega
  obtain ⟨q,qr,zero,_,route⟩ := via_up_to_positive_integer_peak P r noPeak high
  have asA : q = d.peaks.aPeak := ((d.peaks.vacancies q).mp zero).resolve_left qr |>.resolve_right
    (fun eq => by
      have weaken {z : Site G} (hi : K < height P r z) : D z := by
        unfold K at hi
        change height P r (corner t) < height P r z
        omega
      have weak : Via D (corner g) (corner q) :=
        ⟨weaken route.1,route.2.mono (fun _ _ e => ⟨e.1,weaken e.2.1,weaken e.2.2⟩)⟩
      exact d.peaks.separate (eq ▸ (show Via D (corner d.peaks.aPeak) (corner q)
        from ⟨(via_symm gA).1,(via_symm gA).2.trans weak.2⟩)))
  have safe (z : Site G) (gt : K < height P r z) : BoundaryFree s z := by
    cases z with
    | corner _ => trivial
    | center v =>
      intro e ve hit
      have hm := height_mod P r (center v)
      have rank := (ranks e hit v ve).2
      unfold K at gt
      unfold level at rank
      cases co : P.part v <;> simp [phase,co] at hm <;> omega
  exact (shore_of_clear_path (clear_path route safe)).trans (congrArg s asA)

/-- At the height of the saddle, every other corner has an unchanged
high black rim centroid. If the corner meets the moved black centroid,
the actual first rhombus supplies its other black neighbor. -/
private theorem at_saddle_has_safe_black {d : PureIntegerRoute P r t A B}
    {a g : Face G} {b w : Fin n} (mv : Inward P r t a b w)
    (gh : height P r (corner g) = height P r (corner t)) (gt : g ≠ t)
    (tPos : 0 < height P r (corner t)) :
    ∃ x ∈ g.val, P.part x = false ∧ height P r (corner t) < height P r (center x) ∧ x ≠ b ∧ x ≠ w := by
  have regular : 0 < arity P r g := by
    apply Nat.pos_of_ne_zero
    intro zero
    rcases (d.peaks.vacancies g).mp zero with eq|eq|eq
    · rw [eq,root_height] at gh
      omega
    · exact (Nat.ne_of_gt d.peaks.aAbove) (eq ▸ gh)
    · exact (Nat.ne_of_gt d.peaks.bAbove) (eq ▸ gh)
  by_cases bg : b ∈ g.val
  · have wg : w ∈ g.val := by
      by_contra no
      exact gt ((mv.tips P r g).1.mp ⟨bg,no⟩)
    have wb := G.symmetric _ _ mv.across
    obtain ⟨x,y,xy,wx,wy⟩ := two_neighbors (List.mem_toFinset.mp g.property) wg
    obtain ⟨v,vb,touch⟩ : ∃ v, v ≠ b ∧ Touch g.val w v := by
      by_cases eq : x = b
      · exact ⟨y,eq ▸ xy.symm,wy⟩
      · exact ⟨x,eq,wx⟩
    have vw := touch_adj (List.mem_toFinset.mp g.property) touch
    have black : P.part v = false := by simp [P.cross _ _ vw,mv.white]
    have level := mv.whiteLegs _ vw vb
    have on := (mv.band P r).2.1
    have mod := height_mod P r (corner t)
    simp [phase] at mod
    have res := height_mod P r (center v)
    simp [phase,black] at res
    unfold Sphere.level at level on
    exact ⟨v,(touch_ends touch).2,black,by omega,vb,fun eq => by rw [eq,mv.white] at black; contradiction⟩
  · have cap := (caps P r g).1
    have pos : 0 < (highs P r g false).length := by unfold arity at regular; omega
    obtain ⟨x,xg⟩ := List.exists_mem_of_length_pos pos
    obtain ⟨xg,black,hi⟩ := (high_mem P r).mp xg
    exact ⟨x,xg,black,gh ▸ hi,fun e => bg (e ▸ xg),fun e => by rw [e,mv.white] at black; contradiction⟩

private theorem PureIntegerCapped.last_lower_saddle_band_reaches_clear_peak {d : PureIntegerRoute P r t A B}
    (p : PureIntegerCapped d)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4)
    (none : ∀ v, ¬Critical P r (center v))
    {s : Face G → Bool} (closed : p.path.Closed s)
    (ct : ConnectedSide (fun g => s g = true)) (cf : ConnectedSide (fun g => s g = false))
    {i : Fin (d.top+1)} (last : 6*(i.val+2) = height P r (corner t))
    (outT : s (tail d.orientation (p.path.removed i)) = true)
    (outH : s (head d.orientation (p.path.removed i)) = false)
    {g : Face G} (gh : height P r (corner g) = height P r (corner t)) (gt : g ≠ t) :
    ∃ (x : Fin n) (v : Face G), x ∈ g.val ∧
      (v = d.peaks.aPeak ∨ v = d.peaks.bPeak) ∧
      Via (fun z => height P r (corner t) < height P r z) (center x) (corner v) ∧ s g = s v := by
  classical
  have vals := cap_boundary_values p closed ct cf (by omega : 6*(i.val+1) < _) outT outH
  obtain ⟨z,b,w,mv,first⟩ := d.first
  let H := height P r (corner t)
  let K := H+4
  let D (v : Site G) := H < height P r v
  have safe_high (q : Site G) (gt : K < height P r q) : BoundaryFree s q := by
    cases q with
    | corner _ => trivial
    | center v =>
      intro e ve hit
      have hm := height_mod P r (center v)
      have rank := (cap_boundary_old_range (vals e hit v ve)).2
      unfold K H at gt
      unfold level at rank
      cases co : P.part v <;> simp [phase,co] at hm <;> omega
  have safe_rim {x : Fin n} (xH : H < height P r (center x)) (xb : x ≠ b) (xw : x ≠ w) :
      BoundaryFree s (center x) := by
    intro e xe hit
    have v := vals e hit x xe
    have rank := (cap_boundary_old_range v).2
    have large : i.val+2 ≤ level P r x := by unfold level; unfold H at xH; omega
    have eq : level P r x = height P r (corner t)/6 := by omega
    have keep : d.f x = initial P r x := by rw [first x eq]; simp [xb,xw]
    rw [keep,initial] at v
    rcases v with eq|eq
    · have eq' : level P r x = i.val := by exact_mod_cast eq
      omega
    · have eq' : level P r x = i.val+1 := by exact_mod_cast eq
      omega
  have noPeak := no_fractional_center_peak P r part ac bc cc qa qb qc ra sq none
  have through {g : Face G} {x : Fin n} (gx : x ∈ g.val) (xH : height P r (center x) = H+2)
      (black : P.part x = false) (xb : x ≠ b) (xw : x ≠ w) :
      ∃ q : Site G, K < height P r q ∧ Via (BoundaryFree s) (corner g) q ∧ Via D (center x) q := by
    have xHi : H < height P r (center x) := by omega
    have xFree := safe_rim xHi xb xw
    have beginPath : Via (BoundaryFree s) (corner g) (center x) :=
      ⟨trivial,.single ⟨Spoke.out gx,trivial,xFree⟩⟩
    obtain ⟨q,adj,up⟩ := strict_higher_spoke P r (z := center x)
      (fun _ eq => (Site.noConfusion eq : False).elim) noPeak
    cases adj with
    | @back a _ xa =>
      have hm := height_mod P r (corner a)
      have tm := height_mod P r (corner t)
      simp [phase] at hm tm
      have gt : K < height P r (corner a) := by unfold K H at *; omega
      exact ⟨_,gt,⟨trivial,beginPath.2.tail ⟨Spoke.back xa,xFree,trivial⟩⟩,
        ⟨xHi,.single ⟨Spoke.back xa,xHi,xHi.trans up⟩⟩⟩
    | @across _ y xy =>
      have rise := centroid_gap r xy black
      have yw : P.part y = true := by simp [P.cross _ _ xy,black]
      have yH : height P r (center y) = K := by unfold K; omega
      by_cases eq : y = w
      · subst y
        have xz := (touch_ends (Branch411.external_touch mv.target (G.symmetric _ _ mv.across)
          ((mv.tips P r z).2.mpr rfl).2 (G.symmetric _ _ xy) xb)).2
        have zHi : K < height P r (corner z) := by have := mv.rise; unfold K H; omega
        have zh : D (corner z) := by unfold D K at *; omega
        exact ⟨_,zHi,⟨trivial,beginPath.2.tail ⟨Spoke.back xz,xFree,trivial⟩⟩,
          ⟨xHi,.single ⟨Spoke.back xz,xHi,zh⟩⟩⟩
      · have yFree : BoundaryFree s (center y) := safe_rim (by unfold K at yH; omega)
          (fun e => by rw [e,mv.start.black] at yw; contradiction) eq
        obtain ⟨q,up',strict⟩ := strict_higher_spoke P r (z := center y)
          (fun _ eq => (Site.noConfusion eq : False).elim) noPeak
        have qHi : K < height P r q := by omega
        exact ⟨q,qHi,⟨trivial,(beginPath.2.tail ⟨Spoke.across xy,xFree,yFree⟩).tail
          ⟨up',yFree,safe_high _ qHi⟩⟩,⟨xHi,(Relation.ReflTransGen.single
            ⟨Spoke.across xy,xHi,xHi.trans up⟩).tail ⟨up',xHi.trans up,(xHi.trans up).trans strict⟩⟩⟩
  have tPos : 0 < height P r (corner t) := by omega
  obtain ⟨x,xg,black,hi,xb,xw⟩ := at_saddle_has_safe_black (d := d) mv gh gt tPos
  have rad := height_of_radius P r xg
  simp [phase,black] at rad
  have xH : height P r (center x) = H+2 := by omega
  obtain ⟨q,qHigh,path,xTo⟩ := through xg xH black xb xw
  obtain ⟨v,vr,vArity,_,toPeak⟩ := via_up_to_positive_integer_peak P r noPeak qHigh
  have clearPeak := clear_path toPeak safe_high
  have weaken {u : Site G} (hi : K < height P r u) : D u := by unfold K D at *; omega
  have toPeak' : Via D q (corner v) :=
    ⟨weaken toPeak.1,toPeak.2.mono (fun _ _ e => ⟨e.1,weaken e.2.1,weaken e.2.2⟩)⟩
  have same := shore_of_clear_path (show Via (BoundaryFree s) (corner g) (corner v)
    from ⟨path.1,path.2.trans clearPeak.2⟩)
  exact ⟨x,v,xg,((d.peaks.vacancies v).1 vArity).resolve_left vr,⟨xTo.1,xTo.2.trans toPeak'.2⟩,same⟩

/-- On the saddle's height in the last incoming band, every non-saddle
corner has the shore of the peak reached by any of its high rim
centroids. The actual saddle is on the B peak shore. -/
theorem PureIntegerCapped.last_lower_saddle_band_shores {d : PureIntegerRoute P r t A B}
    (p : PureIntegerCapped d)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (saddle : 2 ≤ arity P r t)
    (none : ∀ v, ¬Critical P r (center v))
    {s : Face G → Bool} (closed : p.path.Closed s)
    (ct : ConnectedSide (fun g => s g = true)) (cf : ConnectedSide (fun g => s g = false))
    {i : Fin (d.top+1)} (last : 6*(i.val+2) = height P r (corner t))
    (outT : s (tail d.orientation (p.path.removed i)) = true)
    (outH : s (head d.orientation (p.path.removed i)) = false)
    {g : Face G} (gh : height P r (corner g) = height P r (corner t)) (gt : g ≠ t)
    {v : Fin n} (vg : v ∈ g.val) :
    (Via (fun z => height P r (corner t) < height P r z) (center v) (corner d.peaks.aPeak) →
      s g = s d.peaks.aPeak) ∧
    (Via (fun z => height P r (corner t) < height P r z) (center v) (corner d.peaks.bPeak) →
      s g = true) := by
  obtain ⟨x,q,xg,qPeak,xTo,same⟩ :=
    p.last_lower_saddle_band_reaches_clear_peak part ac bc cc qa qb qc ra sq none
      closed ct cf last outT outH gh gt
  obtain ⟨_,bTrue,_,_,_,_⟩ :=
    p.last_lower_missed_shores part ac bc cc qa qb qc ra sq saddle none closed ct cf last outT outH
  rcases qPeak with rfl|rfl
  · exact ⟨fun _ => same,fun toB => (d.peaks.high_rim_not_split P r gt xg vg xTo toB).elim⟩
  · exact ⟨fun toA => (d.peaks.high_rim_not_split P r gt vg xg toA xTo).elim,fun _ => same.trans bTrue⟩

/-- In the last band below the saddle, a strictly higher corner lies
on the shore of one of the two peaks. This includes corners at the
saddle's own height, even with the first inward rhombus changed. -/
theorem PureIntegerCapped.last_lower_all_high_of_A_peak {d : PureIntegerRoute P r t A B}
    (p : PureIntegerCapped d)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (saddle : 2 ≤ arity P r t)
    (none : ∀ v, ¬Critical P r (center v))
    {s : Face G → Bool} (closed : p.path.Closed s)
    (ct : ConnectedSide (fun g => s g = true)) (cf : ConnectedSide (fun g => s g = false))
    {i : Fin (d.top+1)} (last : 6*(i.val+2) = height P r (corner t))
    (outT : s (tail d.orientation (p.path.removed i)) = true)
    (outH : s (head d.orientation (p.path.removed i)) = false)
    (aTrue : s d.peaks.aPeak = true) :
    ∀ g, 6*(i.val+1) < height P r (corner g) → s g = true := by
  classical
  obtain ⟨_,bTrue,tTrue,_,highA,highB⟩ :=
    p.last_lower_missed_shores part ac bc cc qa qb qc ra sq saddle none closed ct cf last outT outH
  intro g gh
  have gmod := height_mod P r (corner g)
  simp [phase] at gmod
  have atOrAbove : height P r (corner t) ≤ height P r (corner g) := by omega
  rcases eq_or_lt_of_le atOrAbove with eq|high
  · by_cases gt : g = t
    · exact gt.symm ▸ tTrue
    obtain ⟨x,q,_,qPeak,_,same⟩ :=
      p.last_lower_saddle_band_reaches_clear_peak part ac bc cc qa qb qc ra sq none
        closed ct cf last outT outH eq.symm gt
    rcases qPeak with rfl|rfl
    · exact same.trans aTrue
    · exact same.trans bTrue
  · exact (d.peaks.cover (corner g) high).elim (fun gA => (highA g gA).trans aTrue) (highB g)

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.PureIntegerCapped.lower_missed_shores
#print axioms HeZhang.FacialMap.Sphere.Branch330.PureIntegerCapped.last_lower_missed_shores
#print axioms HeZhang.FacialMap.Sphere.Branch330.PureIntegerCapped.last_lower_all_high_of_A_peak
#print axioms HeZhang.FacialMap.Sphere.Branch330.PureIntegerCapped.last_lower_saddle_band_shores
