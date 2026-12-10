import HeZhangSphere.Takeover330IntegerSaddleShore
import HeZhangSphere.Branch330MainPathCCharge
import HeZhangSphere.Branch330IntegerLowCharge

namespace HeZhang.FacialMap.Sphere.Branch330

open Site Fold Branch600
open scoped Classical BigOperators
open private incident_to_other from HeZhangSphere.Branch330MainPathRhombus
open private section_straddles crosses_iff from HeZhangSphere.Split330IntegerHighPorts
open private repaired_natural from HeZhangSphere.Split330IntegerHighComponent
open private height_level_high_iff from HeZhangSphere.Branch330IntegerLowCharge

variable {n : ℕ} {G : Map n} {P : Bipartition G} {r t : Face G}
variable {A B C : List (List (Fin n))}

set_option maxHeartbeats 800000 in
/-- If the released port leaves the original saddle, both support
crossings have their high black endpoint in the B component. Thus
a repaired support arc attached to the A component stays on one shore. -/
theorem PureIntegerCapped.saddle_support_crossings_in_B
    {d : PureIntegerRoute P r t A B} (p : PureIntegerCapped d)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (saddle : 2 ≤ arity P r t)
    (none : ∀ v, ¬Critical P r (center v))
    {s : Face G → Bool} (closed : p.path.Closed s)
    {i : Fin (d.top+1)} (atSaddle : 6*(i.val+1) = height P r (corner t))
    (tailSaddle : tail d.orientation (p.path.removed i) = t)
    (outT : s (tail d.orientation (p.path.removed i)) = true)
    (outH : s (head d.orientation (p.path.removed i)) = false) :
    ∀ e : Edge G, BondEdge s e → e ∈ supp P d.f → ∀ v, atVertex v e → P.part v = false →
      Via (fun z => height P r (corner t) < height P r z) (center v) (corner d.peaks.bPeak) := by
  classical
  let Q := d.orientation
  let a := p.path.removed i
  let h := i.val+1
  let D (z : Site G) := height P r (corner t) < height P r z
  have integral := repaired_natural d (by omega)
  have sections (j : Fin (d.top+1)) :
      0 < load P (integerSection d.f (j.val+1)) (p.path.removed j) := by
    rw [p.sameRemoved]
    exact (d.route.port j).2.2
  have side_at {v : Fin n} {e : Edge G} {g : Face G}
      (ve : atVertex v e) (ge : g ∈ sides e) : v ∈ g.val :=
    ve.elim (fun eq => eq ▸ (side_contains ge).1) (fun eq => eq ▸ (side_contains ge).2)
  have atBlack (e : Edge G) (hit : 0 < load P (integerSection d.f h) e) :
      ∃ x, atVertex x e ∧ P.part x = false ∧ d.f x = h ∧ D (center x) := by
    have band := section_straddles d.binary integral (by unfold h; omega) hit
    have bin := d.binary e
    have flip : P.part (dst G e) = !P.part (src G e) := P.cross _ _ (adjacent G e.val)
    have top {x : Fin n} (eq : d.f x = h) : D (center x) := by
      have le : (h : ℚ) ≤ (level P r x : ℚ) := by
        rcases d.bands.range P r x with val|val <;> simp only [initial,eq] at val <;> linarith
      have lev : h ≤ level P r x := by exact_mod_cast le
      change height P r (corner t) < _
      rw [←atSaddle]
      exact (height_level_high_iff P r h x).mpr lev
    have prev : ((h-1 : ℕ) : ℚ) < (h : ℚ) := by exact_mod_cast (show h-1 < h by unfold h; omega)
    cases co : P.part (src G e)
    · have hi := band.resolve_left (fun ⟨lo,hi⟩ => by simp [load,co,lo,hi] at bin; rcases bin with eq|eq <;> linarith only [prev,eq])
      exact ⟨_,.inl rfl,co,hi.1,top hi.1⟩
    · have hi := band.resolve_right (fun ⟨hi,lo⟩ => by simp [load,co,lo,hi] at bin; rcases bin with eq|eq <;> linarith only [prev,eq])
      exact ⟨_,.inr rfl,by simp [flip,co],hi.2,top hi.2⟩
  have aB : ∃ x, atVertex x a ∧ P.part x = false ∧ Via D (center x) (corner d.peaks.bPeak) := by
    obtain ⟨x,xa,black,xF,xH⟩ := atBlack a (sections i)
    obtain ⟨q,b,w,mv,first⟩ := d.first
    have bLevel := (mv.band P r).1
    have bw : b ≠ w := unequal G (dartOf G mv.across)
    have bLow : d.f b = (i.val : ℚ) := by
      have bAt : level P r b = h := by unfold h; omega
      have co : (h : ℚ)-1 = (i.val : ℚ) := by unfold h; push_cast; ring
      rw [first b bLevel]
      simpa [initial,bAt,bw] using co
    have xNe : b ≠ x := by
      intro eq
      rw [eq,xF] at bLow
      unfold h at bLow
      push_cast at bLow
      linarith
    have bMoved : d.f b ≠ initial P r b := by
      rw [bLow,initial]
      have bAt : level P r b = i.val+1 := by omega
      rw [bAt]
      push_cast
      linarith
    have bA := d.changed_in_A_component part ac bc cc qa qb qc ra sq saddle none bMoved
    have xt : x ∈ t.val := side_at xa (tailSaddle ▸ main_tail_side Q a)
    have apart := inward_wedge_separated_from_high_rim P r mv.start xt xH xNe
    refine ⟨x,xa,black,(d.peaks.cover _ xH).resolve_left (fun xA => ?_)⟩
    exact apart ⟨bA.1,bA.2.trans (via_symm xA).2⟩
  obtain ⟨back,_,_,_,_,ports⟩ :=
    p.path.missed_ports d.compatible d.binary integral sections closed outT outH
  let InB (g : Face G) := ∃ x ∈ g.val, Via D (center x) (corner d.peaks.bPeak)
  let BEdge (e : Edge G) := ∃ x, atVertex x e ∧ P.part x = false ∧
    Via D (center x) (corner d.peaks.bPeak)
  have hside (e : Edge G) : head Q e ∈ sides e := by rw [main_sides Q]; simp
  have hB : InB (head Q a) := by
    obtain ⟨x,xa,_,xb⟩ := aB
    exact ⟨x,side_at xa (hside a),xb⟩
  let Step (u v : Face G) := ∃ e : Edge G, e ≠ a ∧
    0 < load P (integerSection d.f h) e ∧ tail Q e = u ∧ head Q e = v
  have loop : Relation.ReflTransGen Step (head Q a) (tail Q a) := by
    have hit : 0 < load P (indicator (fun x => decide (((h : ℕ) : ℤ) ≤ d.f x))) a := by
      simpa [integerSection,h] using sections i
    simpa [Step,integerSection] using
      (return_path_in_integer_section P Q d.compatible d.binary (h : ℤ) hit)
  have propagate {g : Face G} (walk : Relation.ReflTransGen Step (head Q a) g) :
      BEdge back ∨ (s g = false ∧ InB g) := by
    induction walk with
    | refl => exact .inr ⟨outH,hB⟩
    | @tail u v _ next ih =>
      rcases ih with done|⟨uFalse,uB⟩
      · exact .inl done
      obtain ⟨e,ne,hit,et,eh⟩ := next
      obtain ⟨x,xe,black,_,xH⟩ := atBlack e hit
      obtain ⟨y,yu,yB⟩ := uB
      have ut : u ≠ t := fun eq => Bool.false_ne_true (uFalse.symm.trans (eq ▸ (tailSaddle ▸ outT)))
      have xu : x ∈ u.val := side_at xe (et ▸ main_tail_side Q e)
      have xB : Via D (center x) (corner d.peaks.bPeak) :=
        (d.peaks.cover _ xH).resolve_left (fun xA => d.peaks.high_rim_not_split P r ut xu yu xA yB)
      cases vSide : s v
      · exact .inr ⟨rfl,x,side_at xe (eh ▸ hside e),xB⟩
      · have diff : s (tail Q e) ≠ s (head Q e) := by simp [et,eh,uFalse,vSide]
        have hitBond := (crosses_iff (Q := Q) e).mpr diff
        have eq := ((ports e).mp ⟨hitBond,integer_section_retains P d.binary hit⟩).resolve_left ne
        exact .inl (eq ▸ (show BEdge e from ⟨x,xe,black,xB⟩))
  have bB := (propagate loop).resolve_right (fun bad => Bool.false_ne_true (bad.1.symm.trans outT))
  intro e cross supp v ve vBlack
  have eB : BEdge e := ((ports e).mp ⟨cross,supp⟩).elim (fun eq => eq.symm ▸ aB) (fun eq => eq.symm ▸ bB)
  obtain ⟨x,xe,xBlack,xB⟩ := eB
  have col : P.part (dst G e) = !P.part (src G e) := P.cross _ _ (adjacent G e.val)
  have vx : v = x := by
    rcases ve with ve|ve <;> rcases xe with xe|xe
    · exact ve.symm.trans xe
    · simp [ve,xe,vBlack,xBlack] at col
    · simp [ve,xe,vBlack,xBlack] at col
    · exact ve.symm.trans xe
  exact vx.symm ▸ xB

/-- The first moved white centroid is strictly on the shore of its
target. The nonsaddle corners at its paired black centroid share this
shore, even when the bond crosses the original saddle section. -/
theorem PureIntegerCapped.saddle_first_move_shore
    {d : PureIntegerRoute P r t A B} (p : PureIntegerCapped d)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (saddle : 2 ≤ arity P r t)
    (none : ∀ v, ¬Critical P r (center v))
    {g : Face G} {b w : Fin n} (mv : Inward P r t g b w)
    (first : ∀ v, level P r v = height P r (corner t)/6 →
      d.f v = initial P r v - (if v = b then 1 else 0) - (if v = w then 1 else 0))
    {s : Face G → Bool} (closed : p.path.Closed s)
    {i : Fin (d.top+1)} (atSaddle : 6*(i.val+1) = height P r (corner t))
    (tailSaddle : tail d.orientation (p.path.removed i) = t)
    (outT : s (tail d.orientation (p.path.removed i)) = true)
    (outH : s (head d.orientation (p.path.removed i)) = false) :
    Strict s (s g) w ∧ (∀ q, b ∈ q.val → q ≠ t → s q = s g) := by
  classical
  let h := i.val+1
  have band := (mv.band P r).2.1
  have wAt : level P r w = h := by unfold h; omega
  have wb : w ≠ b := fun eq => by have := mv.white; rw [eq,mv.start.black] at this; contradiction
  have wF : d.f w = (h : ℚ)-1 := by rw [first w band]; simp [initial,wAt,wb]
  have wMoved : d.f w ≠ initial P r w := by rw [wF,initial,wAt]; linarith
  have wA := d.changed_in_A_component part ac bc cc qa qb qc ra sq saddle none wMoved
  have crossB := p.saddle_support_crossings_in_B part ac bc cc qa qb qc ra sq saddle none
    closed atSaddle tailSaddle outT outH
  have pure : Strict s (s g) w := by
    intro q wq
    by_cases qg : q = g
    · exact congrArg s qg
    obtain ⟨e,we,sidesEq⟩ := incident_dual_edge wq mv.target qg
    obtain ⟨x,wx,ends⟩ := incident_to_other we
    have xg : x ∈ g.val := by
      have side : g ∈ sides e := by rw [sidesEq]; simp
      obtain ⟨src,dst⟩ := side_contains side
      exact ends.elim (fun pair => pair.2 ▸ dst) (fun pair => pair.1 ▸ src)
    have xb : x ≠ b := fun eq => ((mv.tips P r g).2.mpr rfl).2 (eq ▸ xg)
    have black : P.part x = false := by simp [P.cross _ _ wx,mv.white]
    have xw : x ≠ w := fun eq => by rw [eq,mv.white] at black; contradiction
    have xl := mv.whiteLegs x wx xb
    have xF : d.f x = h := by
      rw [first x (xl.trans band)]
      simp [initial,xl,wAt,xb,xw]
    have gap : ¬ (h : ℚ) ≤ (h : ℚ)-1 := by linarith
    have pos : 0 < load P (integerSection d.f h) e := by
      rcases ends with ⟨we,xe⟩|⟨xe,we⟩
      · norm_num [load,integerSection,indicator,we,xe,xF,wF,mv.white,gap]
      · norm_num [load,integerSection,indicator,we,xe,xF,wF,black,gap]
    have xHi : height P r (corner t) < height P r (center x) := by
      rw [←atSaddle]
      exact (height_level_high_iff P r h x).mpr (xl.trans wAt).ge
    have xA : Via (fun z => height P r (corner t) < height P r z)
        (center x) (corner d.peaks.aPeak) :=
      ⟨xHi,(Relation.ReflTransGen.single ⟨Spoke.across (G.symmetric _ _ wx),xHi,wA.1⟩).trans wA.2⟩
    have xAt : atVertex x e := ends.elim (fun eq => .inr eq.2) (fun eq => .inl eq.1)
    have flat : s (left G e) = s (right G e) := by
      by_contra hit
      have xB := crossB e hit (integer_section_retains P d.binary pos) x xAt black
      exact d.peaks.separate ⟨(via_symm xA).1,(via_symm xA).2.trans xB.2⟩
    have agree (u : Face G) (side : u ∈ sides e) : s u = s (right G e) := by
      rcases Finset.mem_insert.mp side with eq|mem
      · exact (congrArg s eq).trans flat
      · exact congrArg s (Finset.mem_singleton.mp mem)
    exact (agree q (by rw [sidesEq]; simp)).trans (agree g (by rw [sidesEq]; simp)).symm
  refine ⟨pure,fun q bq qt => pure q ?_⟩
  by_contra wq'
  exact qt ((mv.tips P r q).1.mp ⟨bq,wq'⟩)

/-- The first two moved centroids contribute zero net charge: both
are strict exactly when the inward target lies on the peak shore. -/
theorem PureIntegerCapped.saddle_first_move_charge_zero
    {d : PureIntegerRoute P r t A B} (p : PureIntegerCapped d)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (saddle : 2 ≤ arity P r t)
    (none : ∀ v, ¬Critical P r (center v))
    {g : Face G} {b w : Fin n} (mv : Inward P r t g b w)
    (first : ∀ v, level P r v = height P r (corner t)/6 →
      d.f v = initial P r v - (if v = b then 1 else 0) - (if v = w then 1 else 0))
    {s : Face G → Bool} (closed : p.path.Closed s)
    {i : Fin (d.top+1)} (atSaddle : 6*(i.val+1) = height P r (corner t))
    (tailSaddle : tail d.orientation (p.path.removed i) = t)
    (outT : s (tail d.orientation (p.path.removed i)) = true)
    (outH : s (head d.orientation (p.path.removed i)) = false) :
    highChargeAt P s b + highChargeAt P s w = 0 := by
  classical
  obtain ⟨wStrict,bSide⟩ := p.saddle_first_move_shore part ac bc cc qa qb qc ra sq saddle none
    mv first closed atSaddle tailSaddle outT outH
  have tTrue : s t = true := by simpa only [tailSaddle] using outT
  have noW : w ∉ t.val := ((mv.tips P r t).1.mpr rfl).2
  obtain ⟨q,_,_,bq,wq,_,_⟩ := edge_faces mv.across
  have qt : q ≠ t := fun eq => noW (eq ▸ wq)
  have wIff : Strict s true w ↔ s g = true := by
    exact ⟨fun pure => pure g mv.target,fun gt => gt ▸ wStrict⟩
  have bIff : Strict s true b ↔ s g = true := by
    refine ⟨fun pure => (bSide q bq qt).symm.trans (pure q bq),?_⟩
    intro gTrue a ba
    by_cases atT : a = t
    · exact atT.symm ▸ tTrue
    · exact (bSide a ba atT).trans gTrue
  by_cases gt : s g = true <;> simp [highChargeAt,bIff,wIff,gt,mv.start.black,mv.white]

/-- The next move can contribute one unit precisely when its target is
kept and its source is omitted. Every edge used to identify the moved
white vertex with the target lies in the next section. -/
theorem PureIntegerCapped.saddle_next_move_charge
    {d : PureIntegerRoute P r t A B} (p : PureIntegerCapped d)
    {q g : Face G} {b w : Fin n} (mv : Inward P r q g b w)
    {s : Face G → Bool} (closed : p.path.Closed s)
    {i : Fin (d.top+1)} (atSaddle : 6*(i.val+1) = height P r (corner t))
    (wAt : level P r w = i.val+2)
    (values : ∀ v, level P r v = i.val+2 →
      d.f v = initial P r v - (if v = b then 1 else 0) - (if v = w then 1 else 0))
    (outT : s (tail d.orientation (p.path.removed i)) = true)
    (outH : s (head d.orientation (p.path.removed i)) = false) :
    highChargeAt P s b + highChargeAt P s w =
      if s g = true ∧ s q = false then 1 else 0 := by
  classical
  let k := i.val+2
  have sections (j : Fin (d.top+1)) :
      0 < load P (integerSection d.f (j.val+1)) (p.path.removed j) := by
    rw [p.sameRemoved]
    exact (d.route.port j).2.2
  obtain ⟨back,_,_,_,backHit,ports⟩ :=
    p.path.missed_ports d.compatible d.binary (repaired_natural d (by omega)) sections closed outT outH
  have clear {e : Edge G} (hit : 0 < load P (integerSection d.f k) e) : ¬ BondEdge s e := by
    intro cross
    have other := ((ports e).mp ⟨cross,integer_section_retains P d.binary hit⟩).elim
      (fun eq => eq.symm ▸ sections i) (fun eq => eq.symm ▸ backHit)
    have eq := integer_section_levels P d.binary hit other
    unfold k at eq
    omega
  have wb : w ≠ b := fun eq => by have := mv.white; rw [eq,mv.start.black] at this; contradiction
  have wF : d.f w = (k : ℚ)-1 := by rw [values w wAt]; simp [initial,k,wAt,wb]
  have pure : Strict s (s g) w := by
    intro a wa
    by_cases ag : a = g
    · exact congrArg s ag
    obtain ⟨e,we,sidesEq⟩ := incident_dual_edge wa mv.target ag
    obtain ⟨x,wx,ends⟩ := incident_to_other we
    have xg : x ∈ g.val := by
      have side : g ∈ sides e := by rw [sidesEq]; simp
      obtain ⟨src,dst⟩ := side_contains side
      exact ends.elim (fun pair => pair.2 ▸ dst) (fun pair => pair.1 ▸ src)
    have xb : x ≠ b := fun eq => ((mv.tips P r g).2.mpr rfl).2 (eq ▸ xg)
    have black : P.part x = false := by simp [P.cross _ _ wx,mv.white]
    have xw : x ≠ w := fun eq => by rw [eq,mv.white] at black; contradiction
    have xl := (mv.whiteLegs x wx xb).trans wAt
    have xF : d.f x = k := by rw [values x xl]; simp [initial,k,xl,xb,xw]
    have gap : ¬ (k : ℚ) ≤ (k : ℚ)-1 := by linarith
    have pos : 0 < load P (integerSection d.f k) e := by
      rcases ends with ⟨we,xe⟩|⟨xe,we⟩
      · norm_num [load,integerSection,indicator,we,xe,xF,wF,mv.white,gap]
      · norm_num [load,integerSection,indicator,we,xe,xF,wF,black,gap]
    have flat : s (left G e) = s (right G e) := Classical.not_not.mp (clear pos)
    have agree (u : Face G) (side : u ∈ sides e) : s u = s (right G e) := by
      rcases Finset.mem_insert.mp side with eq|mem
      · exact (congrArg s eq).trans flat
      · exact congrArg s (Finset.mem_singleton.mp mem)
    exact (agree a (by rw [sidesEq]; simp)).trans (agree g (by rw [sidesEq]; simp)).symm
  have bSide (a : Face G) (ba : b ∈ a.val) (aq : a ≠ q) : s a = s g := by
    have wa : w ∈ a.val := Classical.byContradiction (fun no => aq ((mv.tips P r a).1.mp ⟨ba,no⟩))
    exact pure a wa
  have noW : w ∉ q.val := ((mv.tips P r q).1.mpr rfl).2
  obtain ⟨a,_,_,ba,wa,_,_⟩ := edge_faces mv.across
  have aq : a ≠ q := fun eq => noW (eq ▸ wa)
  have wIff : Strict s true w ↔ s g = true := ⟨fun yes => yes g mv.target,fun gt => gt ▸ pure⟩
  have bIff : Strict s true b ↔ s g = true ∧ s q = true := by
    refine ⟨fun yes => ⟨(bSide a ba aq).symm.trans (yes a ba),yes q mv.start.onFace⟩,?_⟩
    intro ⟨gt,qt⟩ a ba
    by_cases eq : a = q
    · exact eq.symm ▸ qt
    · exact (bSide a ba eq).trans gt
  cases gt : s g <;> cases qt : s q <;>
    norm_num [highChargeAt,bIff,wIff,gt,qt,mv.start.black,mv.white]

/-- All changed vertices in the two possible old boundary bands
together contribute either zero or one unit of peak-side charge. -/
theorem PureIntegerCapped.saddle_interface_move_charge
    {d : PureIntegerRoute P r t A B} (p : PureIntegerCapped d)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (saddle : 2 ≤ arity P r t)
    (none : ∀ v, ¬Critical P r (center v))
    {s : Face G → Bool} (closed : p.path.Closed s)
    {i : Fin (d.top+1)} (atSaddle : 6*(i.val+1) = height P r (corner t))
    (tailSaddle : tail d.orientation (p.path.removed i) = t)
    (outT : s (tail d.orientation (p.path.removed i)) = true)
    (outH : s (head d.orientation (p.path.removed i)) = false) :
    let moved := Finset.univ.filter (fun v : Fin n => d.f v ≠ initial P r v ∧
      (level P r v = i.val+1 ∨ level P r v = i.val+2))
    (∑ v ∈ moved, highChargeAt P s v) = 0 ∨
      (∑ v ∈ moved, highChargeAt P s v) = 1 := by
  classical
  let moved (k : ℕ) := Finset.univ.filter (fun v : Fin n =>
    d.f v ≠ initial P r v ∧ level P r v = k)
  have pair {k : ℕ} {b w : Fin n} (bw : b ≠ w) (bAt : level P r b = k)
      (wAt : level P r w = k)
      (val : ∀ v, level P r v = k →
        d.f v = initial P r v - (if v = b then 1 else 0) - (if v = w then 1 else 0)) :
      moved k = {b,w} := by
    ext v
    simp only [moved,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · intro ⟨ne,lv⟩
      by_contra! off
      exact ne (by rw [val v lv]; simp [off.1,off.2])
    · rintro (rfl|rfl)
      · refine ⟨?_,bAt⟩
        intro eq
        rw [val v bAt] at eq
        simp [bw] at eq
      · refine ⟨?_,wAt⟩
        intro eq
        rw [val v wAt] at eq
        simp [bw.symm] at eq
  obtain ⟨g,b,w,mv,first⟩ := d.first
  have bw : b ≠ w := unequal G (dartOf G mv.across)
  have bAt : level P r b = i.val+1 := by have := (mv.band P r).1; omega
  have wAt : level P r w = i.val+1 := by have := (mv.band P r).2.1; omega
  have firstPair := pair bw bAt wAt (fun v lv => first v (by omega))
  have firstZero : (∑ v ∈ moved (i.val+1), highChargeAt P s v) = 0 := by
    simpa [firstPair,bw] using p.saddle_first_move_charge_zero part ac bc cc qa qb qc ra sq
      saddle none mv first closed atSaddle tailSaddle outT outH
  have union : (Finset.univ.filter (fun v : Fin n => d.f v ≠ initial P r v ∧
      (level P r v = i.val+1 ∨ level P r v = i.val+2))) =
      moved (i.val+1) ∪ moved (i.val+2) := by
    ext v
    simp [moved,and_or_left]
  have separate : Disjoint (moved (i.val+1)) (moved (i.val+2)) := by
    refine Finset.disjoint_left.mpr (fun v lo hi => ?_)
    have l := (Finset.mem_filter.mp lo).2.2
    have h := (Finset.mem_filter.mp hi).2.2
    omega
  dsimp only
  rw [union,Finset.sum_union separate,firstZero,zero_add]
  rcases d.bands (i.val+2) with fixed|⟨q,g',b',w',next,b'At,w'At,values⟩
  · left
    have empty : moved (i.val+2) = ∅ := Finset.eq_empty_iff_forall_not_mem.mpr
      (fun v hv => (Finset.mem_filter.mp hv).2.1 (fixed v (Finset.mem_filter.mp hv).2.2))
    simp [empty]
  · have bw' : b' ≠ w' := unequal G (dartOf G next.across)
    have nextPair := pair bw' b'At w'At values
    have formula : (∑ v ∈ moved (i.val+2), highChargeAt P s v) =
        if s g' = true ∧ s q = false then 1 else 0 := by
      simpa [nextPair,bw'] using p.saddle_next_move_charge next closed atSaddle w'At values outT outH
    rw [formula]
    split <;> simp

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.PureIntegerCapped.saddle_support_crossings_in_B

#print axioms HeZhang.FacialMap.Sphere.Branch330.PureIntegerCapped.saddle_first_move_shore

#print axioms HeZhang.FacialMap.Sphere.Branch330.PureIntegerCapped.saddle_first_move_charge_zero

#print axioms HeZhang.FacialMap.Sphere.Branch330.PureIntegerCapped.saddle_next_move_charge

#print axioms HeZhang.FacialMap.Sphere.Branch330.PureIntegerCapped.saddle_interface_move_charge
