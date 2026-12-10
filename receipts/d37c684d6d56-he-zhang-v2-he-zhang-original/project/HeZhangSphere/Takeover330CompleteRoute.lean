import HeZhangSphere.Branch330IntegerAugment
import HeZhangSphere.Takeover330CompleteEntrance

namespace HeZhang.FacialMap.Sphere.Branch330

open Site Fold Branch600
open private RayPorts.snoc follows_has_arrival arm_height from HeZhangSphere.Branch330MainPathRayPorts

variable {n : ℕ} {G : Map n}
variable {P Q : Bipartition G} {r : Face G}
variable {A B C : List (List (Fin n))}

private theorem ray_ports_with_fans (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (ra : r.val ∈ A) (orient : Q = P ∨ Q = reverseMainOrientation P)
    (step : ∀ e : Edge G, classColor A B (head Q e) = classColor A B (tail Q e)+1)
    {k h : ℕ}
    (regular : ∀ (q : Face G) (i : ℕ), 0 < i → i ≤ k →
      height P r (corner q) = 6*i → arity P r q = 1)
    {d : Face G} {v : Fin n}
    (dA : d.val ∈ A) (lev : height P r (corner d) = 6*(h+1)) (hk : h+1 ≤ k)
    (wedge : LowWedge P r d v) (dFan : ∃ b, Fan P r d b) :
    ∃ path : RayPorts P Q r A B h d, ∀ j, ∃ b, Fan P r (tail Q (path.removed j)) b := by
  have proper := classColor_proper part ac bc cc
  have fanA {q : Face G} {b : Fin n} (fan : Fan P r q b) : q.val ∈ A :=
    main_class_A_iff.mp ((fan_root_color P r (classColor A B) proper fan).trans
      (main_class_A_iff.mpr ra))
  have route {base i a b} (arm : Arm P r base i a b) :
      ∀ {g : Face G} {w : Fin n}, g.val ∈ A → Arrival P r a b g w →
        i+1 ≤ k → (∃ z, Fan P r g z) →
        ∃ path : RayPorts P Q r A B i g, ∀ j, ∃ z, Fan P r (tail Q (path.removed j)) z := by
    induction arm with
    | start fan =>
      intro g w gA arrive hBound gFan
      have zero := root_height P r
      have gLevel : height P r (corner g) = 6*(0+1) := by rw [arrive.unitRise,zero]
      obtain ⟨e,b,bB,hit,eg,eb,_,link⟩ :=
        arrival_main_path_step part orient step (h := 0) ra gA
          (regular g 1 (by decide) hBound gLevel) (by simpa using zero) fan arrive
      refine ⟨⟨fun _ => e,?_,?_,fun i hi => by omega,eg⟩,?_⟩
      · intro j
        have val : j.val = 0 := by have := j.isLt; omega
        exact ⟨eg.symm ▸ gA,eb.symm ▸ bB,by simpa only [val] using hit⟩
      · simpa only [eb] using link
      · intro j; simpa only [eg] using gFan

    | @step j a₀ b₀ a₁ b₁ before follow fan ih =>
      intro g w gA arrive hBound gFan
      have aHeight := arm_height (before.step follow fan)
      have gLevel : height P r (corner g) = 6*(j+2) := by rw [arrive.unitRise,aHeight]; omega
      obtain ⟨z,prev⟩ := follows_has_arrival fan follow
      obtain ⟨old,fans⟩ := ih (fanA fan) prev (by omega) ⟨_,fan⟩
      obtain ⟨e,b,bB,hit,eg,eb,_,link⟩ := arrival_main_path_step part orient step (fanA fan) gA
        (regular g (j+2) (by omega) hBound gLevel) aHeight fan arrive
      let next := RayPorts.snoc old e gA (eb.symm ▸ bB) hit eg (eb.symm ▸ link)
      refine ⟨next,?_⟩
      intro slot
      refine Fin.lastCases ?_ (fun i => ?_) slot
      · change ∃ b, Fan P r (tail Q (Fin.snoc (α := fun _ : Fin (j + 2) => Edge G)
          old.removed e (Fin.last (j+1)))) b
        rw [Fin.snoc_last,eg]
        exact gFan
      · change ∃ b, Fan P r (tail Q (Fin.snoc (α := fun _ : Fin (j + 2) => Edge G)
          old.removed e i.castSucc)) b
        rw [Fin.snoc_castSucc]
        exact fans i
  obtain ⟨a,b,fan,arrival⟩ := low_wedge_predecessor P r wedge
  obtain ⟨base,i,arm,iHeight⟩ := every_fan_on_arm P r fan
  have hi := arrival.unitRise
  have eq : i = h := by omega
  subst i
  exact route arm dA arrival hk dFan


variable (P Q : Bipartition G) (r : Face G)

private theorem IntegerPeakPair.extend_route_keeps_prefix {t : Face G} (peaks : IntegerPeakPair P r t A B)
    (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4)
    (integer : 2 ≤ arity P r t) (none : ∀ x : Fin n, ¬Critical P r (center x))
    (orient : Q = P ∨ Q = reverseMainOrientation P)
    (step : ∀ e : Edge G, classColor A B (head Q e) = classColor A B (tail Q e)+1)
    {f : Fin n → ℚ} (uses : InwardUses P r t f)
    (fixed : ∀ x, level P r x < height P r (corner t)/6 → f x = initial P r x)
    {h : ℕ} {a b : Face G} (route : IntegerRoute P Q r A B f h a)
    (ah : height P r (corner a) = 6*(h+1))
    (allowed : a = t ∨ Via (fun s => height P r (corner t) < height P r s) (corner a) (corner peaks.bPeak))
    (rise : MainArc Q a b) (bB : b.val ∈ B) (bh : height P r (corner b) = 6*(h+2))
    (pathB : Via (fun s => height P r (corner t) < height P r s) (corner b) (corner peaks.bPeak)) :
    ∃ (j : ℕ) (a' : Face G), ∃ (out : IntegerRoute P Q r A B f j a'),
      (∀ (i : Fin (h+1)), ∃ k : Fin (j+1), k.val = i.val ∧ out.removed k = route.removed i) ∧
      height P r (corner a') = 6*(j+1) ∧ height P r (corner peaks.bPeak) = 6*(j+2) ∧
      (a' = t ∨ Via (fun s => height P r (corner t) < height P r s) (corner a') (corner peaks.bPeak)) ∧
      MainArc Q a' peaks.bPeak := by
  let Target := ∃ (j : ℕ) (a' : Face G), ∃ (out : IntegerRoute P Q r A B f j a'),
      (∀ (i : Fin (h+1)), ∃ k : Fin (j+1), k.val = i.val ∧ out.removed k = route.removed i) ∧
    height P r (corner a') = 6*(j+1) ∧ height P r (corner peaks.bPeak) = 6*(j+2) ∧
    (a' = t ∨ Via (fun s => height P r (corner t) < height P r s) (corner a') (corner peaks.bPeak)) ∧
    MainArc Q a' peaks.bPeak
  have go (remaining : ℕ) : ∀ (i : ℕ) (a b : Face G),
      height P r (corner peaks.bPeak) - height P r (corner b) = remaining →
      ∀ (pre : IntegerRoute P Q r A B f i a),
      (∀ (j : Fin (h+1)), ∃ k : Fin (i+1), k.val = j.val ∧ pre.removed k = route.removed j) →
      height P r (corner a) = 6*(i+1) →
      (a = t ∨ Via (fun s => height P r (corner t) < height P r s) (corner a) (corner peaks.bPeak)) →
      MainArc Q a b → b.val ∈ B → height P r (corner b) = 6*(i+2) →
      Via (fun s => height P r (corner t) < height P r s) (corner b) (corner peaks.bPeak) → Target := by
    induction remaining using Nat.strong_induction_on with
    | h remaining ih =>
      intro i a b rem prior keep aLev allowed rise bB bLev bToPeak
      by_cases ends : b = peaks.bPeak
      · subst b
        exact ⟨i,a,prior,keep,aLev,bLev,allowed,rise⟩
      have strict := (peaks.bPeak_strict_bound P r
        (no_fractional_center_peak P r part ac bc cc qa qb qc ra sq none) bToPeak).resolve_left
        (fun eq => ends (Site.corner.inj eq))
      obtain ⟨e,d,a',b',ep,ea,eb,a'A,b'B,da,db,b'Lev,b'Path⟩ :=
        peaks.upper_AB_step P Q r part ac bc cc qa qb qc ra sq integer none orient step bB bLev ends bToPeak
      have eS : sides e = {a',b} := by rw [main_sides Q e,ea,eb]
      have bSide : b ∈ sides e := by rw [eS]; simp
      have aSide : a' ∈ sides e := by rw [eS]; simp
      have a'H := positive_arc_layer P r (i+2) ep a' aSide
      have rel : height P r (corner a') = 6*(i+1+1) := a'H
      have a'B : Via (fun s => height P r (corner t) < height P r s) (corner a') (corner peaks.bPeak) := by
        have av := (side_contains aSide).1
        have bv := (side_contains bSide).1
        have hi : height P r (corner t) < height P r (corner a') := by rw [a'H,←bLev]; exact bToPeak.1
        have rim := peaks.rim_in_B_component P r bToPeak bv
        exact ⟨hi,(Relation.ReflTransGen.single ⟨Spoke.out av,hi,rim.1⟩).trans rim.2⟩
      have fixedOn (v) (vb : v ∈ b.val) : f v = initial P r v :=
        peaks.inward_fixed_on_B_component P r part ac bc cc qa qb qc ra sq integer none uses fixed
          (peaks.rim_in_B_component P r bToPeak vb)
      have newHit : 0 < load P (integerSection f (i+2)) e := by
        rwa [integer_section_unchanged P r fixedOn bSide]
      let newRoute := prior.snoc e a'A (eb.symm ▸ bB) newHit ea (eb.symm ▸ rise)
      have newLev : height P r (corner b') = 6*(i+1+2) := b'Lev
      have decreasing : height P r (corner peaks.bPeak) - height P r (corner b') < remaining := by
        omega
      have retain (j : Fin (h+1)) :
          ∃ k : Fin (i+1+1), k.val = j.val ∧ newRoute.removed k = route.removed j := by
        obtain ⟨k,rank,same⟩ := keep j
        refine ⟨k.castSucc,rank,?_⟩
        change (Fin.snoc (α := fun _ : Fin (i+2) => Edge G) prior.removed e k.castSucc) = route.removed j
        rwa [Fin.snoc_castSucc]
      exact ih _ decreasing (i+1) a' b' rfl newRoute retain rel (.inr a'B) ⟨d,da,db⟩ b'B newLev b'Path
  exact go _ h a b rfl route (fun i => ⟨i,rfl,rfl⟩) ah allowed rise bB bh pathB


/-- The actual fan and B contact at the final lower port of the route. -/
def LastSaddleEntrance {t : Face G} (d : PureIntegerRoute P r t A B) (e : Edge G) : Prop :=
  ∃ (q : Face G) (u v : Fin n) (p : Face G) (b w z : Fin n),
    Inward P r t p b w ∧ Fan P r (tail d.orientation e) u ∧
    Arrival P r (tail d.orientation e) u t v ∧ q.val ∈ B ∧
    height P r (corner q) = height P r (corner t) ∧ u ∈ q.val ∧ v ∈ q.val ∧
    z ∈ q.val ∧ z ∈ t.val ∧ height P r (corner t) < height P r (center z) ∧
    Via (fun s => height P r (corner t) < height P r s) (center z) (corner d.peaks.bPeak)

/-- Choose the repaired route together with its lower fans and its arrival at the saddle. -/
theorem pure_integer_route_with_full_trace
    (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (sep : ¬Disk.AdjacentSquares G)
    {t : Face G} (integer : 2 ≤ arity P r t) (none : ∀ x : Fin n, ¬Critical P r (center x)) :
    ∃ d : PureIntegerRoute P r t A B,
      (∀ i, 6*(i.val+1) < height P r (corner t) → ∃ b, Fan P r (tail d.orientation (d.route.removed i)) b) ∧
      (∀ i, 6*(i.val+1) = height P r (corner t) → tail d.orientation (d.route.removed i) = t) ∧
      (∀ i, 6*(i.val+2) = height P r (corner t) → LastSaddleEntrance P r d (d.route.removed i)) := by
  obtain ⟨peaks⟩ := pure_integer_peak_components P r part ac bc cc qa qb qc ra sq integer none
  obtain ⟨p,a,f,pB,pr,p0,aA,tall,bin,cost,fixed,bands,uses,strand,first,occ⟩ :=
    integer_only_banded_occupancy P r part ac bc cc qa qb qc ra sq integer none
  have pEq : p = peaks.bPeak := by
    rcases (peaks.vacancies p |>.mp p0).resolve_left pr with eq|eq
    · exact (main_A_not_B part peaks.aColor (eq ▸ pB)).elim
    · exact eq
  have a0 := (strand.endpoint P r (classColor A B) (classColor_proper part ac bc cc)).2
  have ar : a ≠ r := by intro eq; rw [eq,root_height] at tall; omega
  have aEq : a = peaks.aPeak := by
    rcases (peaks.vacancies a |>.mp a0).resolve_left ar with eq|eq
    · exact eq
    · exact (main_A_not_B part aA (eq.symm ▸ peaks.bColor)).elim
  rw [aEq] at strand
  rw [pEq] at occ
  obtain ⟨Q,orient,step⟩ := increasing_main_orientation P (classColor A B) (classColor_proper part ac bc cc)
  have after := pure_integer_saddle_after_first P r part ac bc cc qa qb qc ra sq sep none integer
  have tm := height_mod P r (corner t)
  simp [phase] at tm
  let k := height P r (corner t)/6-2
  have tLev : height P r (corner t) = 6*(k+2) := by dsimp [k]; omega
  have ht : height P r (corner t)/6 = k+2 := by omega
  obtain ⟨d,b,w,mv,values⟩ := first
  have low (x) (hx : level P r x < (k+1)+1) : f x = initial P r x := fixed x (by omega)
  have initialBand (x) (hx : level P r x = (k+1)+1) :
    f x = initial P r x - (if x = b then 1 else 0) - (if x = w then 1 else 0) :=
    values x (by omega)
  obtain ⟨a₀,q,u,v,z,e,a₀A,qB,fan,arr,a₀H,aq,et,eq,_,zq,zt,zHigh,zToB,qHeight,kept,uq,vq⟩ :=
    integer_large_saddle_entry_with_arrival_contacts P Q r part ac bc cc qa qb qc ra sq step none tLev integer mv
      peaks low initialBand
  have regular (g : Face G) (i : ℕ) (i0 : 0 < i) (ik : i ≤ k+1)
      (gh : height P r (corner g) = 6*i) : arity P r g = 1 := by
    obtain ⟨_,_,_,_,_,only⟩ := no_fractional_integer_kind P r part ac bc cc qa qb qc ra sq none integer
    have nz : arity P r g ≠ 0 := by
      intro hz
      rcases (peaks.vacancies g).mp hz with eq|eq|eq
      · rw [eq,root_height] at gh
        omega
      · rw [eq] at gh
        have := peaks.aAbove
        omega
      · rw [eq] at gh
        have := peaks.bAbove
        omega
    have lt : ¬2 ≤ arity P r g := by
      intro many
      rw [only g many,tLev] at gh
      omega
    omega
  have ar₀ : a₀ ≠ r := by intro eq; rw [eq,root_height] at a₀H; omega
  obtain ⟨a₁,b₁,_,prior⟩ := fan_predecessor P r fan ar₀
  obtain ⟨w₀,arrive⟩ := follows_has_arrival fan prior
  obtain ⟨ray,fans⟩ := ray_ports_with_fans part ac bc cc ra orient step regular a₀A a₀H
    le_rfl arrive.wedge ⟨_,fan⟩
  have retained (i : Fin (k+1)) : 0 < load P (integerSection f (i.val+1)) (ray.removed i) := by
    have side : tail Q (ray.removed i) ∈ sides (ray.removed i) := by rw [main_sides Q]; simp
    have positive := (ray.port i).2.2
    have gh := positive_arc_layer P r _ positive _ side
    have rim (x) (hx : x ∈ (tail Q (ray.removed i)).val) : f x = initial P r x :=
      low x (by have := integral_corner_rim_level_le P r gh hx; have := i.isLt; omega)
    rwa [integer_section_unchanged P r rim side]
  have tA := main_class_A_iff.mp ((saddle_root_color P r (classColor A B)
    (classColor_proper part ac bc cc) integer).trans (main_class_A_iff.mpr ra))
  let atT : IntegerRoute P Q r A B f (k+1) t :=
    (ray.integerRoute retained).snoc e tA (eq.symm ▸ qB) kept et
      (eq.symm ▸ aq)
  obtain ⟨x,b₀,re,xt,xW,xH,b₀B,xb₀,_,reSides,b₀H⟩ :=
    pure_integer_saddle_rising_AB P r part ac bc cc qa qb qc ra sq integer none
  obtain ⟨rst,rsb⟩ := main_oriented_edge Q step reSides (main_class_A_iff.mpr tA)
    (by simpa using main_class_B part b₀B)
  have b₀high : height P r (corner t) < height P r (corner b₀) := by omega
  have b₀path := peaks.bViaOfIncident P r xb₀ b₀high (peaks.highWhiteToB x xt xW xH)
  have b₀level : height P r (corner b₀) = 6*(k+1+2) := by omega
  obtain ⟨j,a',route,retain,a'H,pH,available,terminal⟩ :=
    peaks.extend_route_keeps_prefix P Q r part ac bc cc qa qb qc ra sq integer none orient step uses fixed
      atT tLev (.inl rfl) ⟨re,rst,rsb⟩ b₀B b₀level b₀path
  let result : PureIntegerRoute P r t A B :=
    ⟨peaks,f,bin,cost,fixed,bands,uses,strand,⟨d,b,w,mv,values⟩,occ,Q,orient,step,j,a',route,
      a'H,pH,available,terminal⟩
  refine ⟨result,?_,?_,?_⟩
  · intro i lower
    have small : i.val < k+1 := by omega
    let u : Fin (k+1) := ⟨i.val,small⟩
    obtain ⟨v,rank,eq⟩ := retain u.castSucc
    have vi : v = i := Fin.ext rank
    have old : atT.removed u.castSucc = ray.removed u := by
      change Fin.snoc (α := fun _ : Fin (k+2) => Edge G) (ray.integerRoute retained).removed e u.castSucc = _
      rw [Fin.snoc_castSucc]
      rfl
    change ∃ b, Fan P r (tail Q (route.removed i)) b
    rw [←vi,eq,old]
    exact fans u
  · intro i same
    obtain ⟨v,rank,eq⟩ := retain (Fin.last (k+1))
    have vi : v = i := Fin.ext (by simp at rank; omega)
    change tail Q (route.removed i) = t
    rw [←vi,eq,atT.arrive]

  · intro i last
    obtain ⟨j,rank,portEq⟩ := retain (Fin.last k).castSucc
    have ji : j = i := Fin.ext (by simp at rank; omega)
    have prev : atT.removed (Fin.last k).castSucc = ray.removed (Fin.last k) := by
      change Fin.snoc (α := fun _ : Fin (k+2) => Edge G) (ray.integerRoute retained).removed
        e (Fin.last k).castSucc = _
      rw [Fin.snoc_castSucc]
      rfl
    have tailEq : tail Q (route.removed i) = a₀ := by
      rw [←ji,portEq,prev]
      exact ray.arrive
    refine ⟨q,u,v,d,b,w,z,mv,?_,?_,qB,qHeight.trans tLev.symm,uq,vq,zq,zt,zHigh,zToB⟩
    · change Fan P r (tail Q (route.removed i)) u
      rwa [tailEq]
    · change Arrival P r (tail Q (route.removed i)) u t v
      rwa [tailEq]

theorem pure_integer_route_with_trace
    (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (sep : ¬Disk.AdjacentSquares G)
    {t : Face G} (integer : 2 ≤ arity P r t) (none : ∀ x, ¬Critical P r (center x)) :
    ∃ d : PureIntegerRoute P r t A B,
      (∀ i, 6*(i.val+1) < height P r (corner t) → ∃ b, Fan P r (tail d.orientation (d.route.removed i)) b) ∧
      (∀ i, 6*(i.val+1) = height P r (corner t) → tail d.orientation (d.route.removed i) = t) := by
  obtain ⟨d,low,same,_⟩ := pure_integer_route_with_full_trace P r part ac bc cc qa qb qc ra sq sep integer none
  exact ⟨d,low,same⟩

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.pure_integer_route_with_full_trace

#print axioms HeZhang.FacialMap.Sphere.Branch330.pure_integer_route_with_trace
