import HeZhangSphere.Branch330IntegerLargeCapSplit
import HeZhangSphere.Branch330IntegerABRise
import HeZhangSphere.Branch330Mixed
import HeZhangSphere.Branch330IntegerKind

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
open private mixed_slots from HeZhangSphere.Branch330Mixed
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)
variable {A B C : List (List (Fin n))}

private theorem strict_higher_spoke {z : Site G}
    (positive : ∀ g : Face G, z = corner g → 0 < arity P r g)
    (noPeak : ∀ v, ¬CenterPeak P r v) :
    ∃ z', Spoke z z' ∧ height P r z < height P r z' := by
  classical
  cases z with
  | center v =>
    apply Classical.byContradiction
    intro blocked
    apply noPeak v
    constructor
    · intro g vg
      exact lt_of_le_of_ne (le_of_not_gt (fun lt => blocked ⟨_,.back vg,lt⟩))
        (radial_ne P r vg).symm
    · intro w adj
      refine lt_of_le_of_ne (le_of_not_gt (fun h => blocked ⟨_,.across adj,h⟩)) ?_
      have part := P.cross _ _ adj
      have hv := height_mod P r (center v)
      have hw := height_mod P r (center w)
      cases col : P.part v <;> simp [phase,col,part] at hv hw <;> omega
  | corner g =>
    have pos := positive g rfl
    have cap := (caps P r g).1
    have has : 0 < (highs P r g false).length := by unfold arity at pos; omega
    obtain ⟨x,hx⟩ := List.exists_mem_of_length_pos has
    obtain ⟨xg,_,up⟩ := (high_mem P r).mp hx
    exact ⟨center x,.out xg,up⟩

private theorem strict_upper_reaches_peak {H : ℕ} {a p : Face G}
    (slots : ∀ g, arity P r g = 0 ↔ g = r ∨ g = a ∨ g = p)
    (noPeak : ∀ v, ¬CenterPeak P r v) {z : Site G} (hi : H < height P r z) :
    Via (fun v => H < height P r v) z (corner a) ∨
      Via (fun v => H < height P r v) z (corner p) := by
  classical
  let cap := (Finset.univ : Finset (Face G)).sup (fun q => height P r (corner q)) +
    (Finset.univ : Finset (Fin n)).sup (fun x => height P r (center x))
  have ub (v : Site G) : height P r v ≤ cap := by
    cases v with
    | corner q =>
      have le := Finset.le_sup (f := fun q => height P r (corner q)) (Finset.mem_univ q)
      exact le.trans (Nat.le_add_right _ _)
    | center x =>
      have le := Finset.le_sup (f := fun x => height P r (center x)) (Finset.mem_univ x)
      exact le.trans (Nat.le_add_left _ _)
  have go (d : ℕ) : ∀ v, cap-height P r v = d → H < height P r v →
      Via (fun v => H < height P r v) v (corner a) ∨
        Via (fun v => H < height P r v) v (corner p) := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro v vd hv
      by_cases va : v = corner a
      · subst v; exact Or.inl ⟨hv,.refl⟩
      by_cases vp : v = corner p
      · subst v; exact Or.inr ⟨hv,.refl⟩
      have positive (g : Face G) (vg : v = corner g) : 0 < arity P r g := by
        rw [vg] at hv va vp
        have gr : g ≠ r := fun e => by rw [e,root_height] at hv; omega
        exact Nat.pos_of_ne_zero (fun zero => by
          rcases (slots g).1 zero with e|e|e
          · exact gr e
          · exact va (congrArg corner e)
          · exact vp (congrArg corner e))
      obtain ⟨w,vw,up⟩ := strict_higher_spoke P r positive noPeak
      have shorter : cap-height P r w < d := by have := ub w; omega
      have hw := hv.trans up
      have join {s : Site G} (path : Via (fun v => H < height P r v) w s) :
          Via (fun v => H < height P r v) v s :=
        ⟨hv,(Relation.ReflTransGen.single ⟨vw,hv,hw⟩).trans path.2⟩
      exact (ih _ shorter w rfl hw).imp join join
  exact go _ z rfl hi

/-- The two actual peaks above the double saddle, and their distinct
strict upper components. -/
structure IntegerPeakPair (P : Bipartition G) (r t : Face G) (A B : List (List (Fin n))) where
  aPeak : Face G
  bPeak : Face G
  aColor : aPeak.val ∈ A
  bColor : bPeak.val ∈ B
  vacancies : ∀ g, arity P r g = 0 ↔ g = r ∨ g = aPeak ∨ g = bPeak
  aAbove : height P r (corner t) < height P r (corner aPeak)
  bAbove : height P r (corner t) < height P r (corner bPeak)
  separate : ¬Via (fun v => height P r (corner t) < height P r v) (corner aPeak) (corner bPeak)
  aRim : ∃ v, HighWedge P r t v ∧
    Via (fun z => height P r (corner t) < height P r z) (center v) (corner aPeak)
  bRim : ∃ v ∈ t.val,
    Via (fun z => height P r (corner t) < height P r z) (center v) (corner bPeak)
  highWhiteToB : ∀ v ∈ t.val, P.part v = true → height P r (corner t) < height P r (center v) →
    Via (fun z => height P r (corner t) < height P r z) (center v) (corner bPeak)
  cover : ∀ z, height P r (corner t) < height P r z →
    Via (fun v => height P r (corner t) < height P r v) z (corner aPeak) ∨
    Via (fun v => height P r (corner t) < height P r v) z (corner bPeak)

/-- A pure integer source with a saddle has one A peak and one B peak,
in distinct components of the strict upper region. Every strict high
site reaches one of these two peaks. -/
theorem pure_integer_peak_components
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) {t : Face G}
    (saddle : 2 ≤ arity P r t) (none : ∀ v : Fin n, ¬Critical P r (center v)) :
    Nonempty (IntegerPeakPair P r t A B) := by
  classical
  have noPeak := no_fractional_center_peak P r part ac bc cc qa qb qc ra sq none
  obtain ⟨w,_,_,wedge,_,unique⟩ := no_fractional_integer_kind P r part ac bc cc qa qb qc ra sq none saddle
  obtain ⟨u,highU⟩ := saddle_high_wedge P r saddle
  obtain ⟨endp,land⟩ := Track.lands P r (Track.start saddle highU)
  cases endp with
  | fractional v => exact False.elim (noPeak v (land.peak P r))
  | integer a w' =>
    obtain ⟨ar,a0,aclr⟩ := land.integer_data P r (classColor A B) (classColor_proper part ac bc cc)
    have aA := (main_class_A_iff (B := B)).mp (aclr.trans (main_class_A_iff.mpr ra))
    obtain ⟨p,_,pB,pr,p0,_⟩ := integer_only_occupancy P r part ac bc cc qa qb qc ra sq saddle none
    have ap : a ≠ p := fun e => main_A_not_B part aA (e.symm ▸ pB)
    have profile := mixed_slots P r part ac bc cc qa qb qc ra sq unique ar pr ap a0 p0
    have slots (g : Face G) : arity P r g = 0 ↔ g = r ∨ g = a ∨ g = p := by
      refine ⟨fun zero => ?_,?_⟩
      · by_contra! dis
        have gt : g ≠ t := fun e => by rw [e] at zero; omega
        have eq := profile g
        simp [zero,dis.1,dis.2.1,dis.2.2,gt] at eq
      · rintro (rfl|rfl|rfl)
        · simp [arity,lows,below,root_height]
        · exact a0
        · exact p0
    let H := height P r (corner t)
    let D (v : Site G) := H < height P r v
    have uA : Via D (center u) (corner a) := Branch222.landing_above P r land
    have cover (z : Site G) (hz : D z) : Via D z (corner a) ∨ Via D z (corner p) :=
      strict_upper_reaches_peak P r slots noPeak hz
    obtain ⟨i,j,ij,wi,wj⟩ := two_neighbors (List.mem_toFinset.mp t.property) wedge.1
    obtain ⟨v,vNe,vt,hiV⟩ : ∃ v : Fin n, u ≠ v ∧ v ∈ t.val ∧ D (center v) := by
      by_cases eq : u = i
      · exact ⟨j,eq ▸ ij,(touch_ends wj).2,wedge.2.2.2 j wj⟩
      · exact ⟨i,eq,(touch_ends wi).2,wedge.2.2.2 i wi⟩
    have split := inward_wedge_separated_from_high_rim P r highU vt hiV vNe
    have vP : Via D (center v) (corner p) := (cover _ hiV).resolve_left (fun vA =>
      split ⟨uA.1,uA.2.trans (via_symm vA).2⟩)
    have noJoin : ¬Via D (corner a) (corner p) :=
      fun joined => split ⟨uA.1,uA.2.trans (joined.2.trans (via_symm vP).2)⟩
    have whiteToB (x : Fin n) (xt : x ∈ t.val) (white : P.part x = true)
        (hi : D (center x)) : Via D (center x) (corner p) := by
      have ne : u ≠ x := fun e => by rw [←e,highU.black] at white; contradiction
      have bar := inward_wedge_separated_from_high_rim P r highU xt hi ne
      exact (cover _ hi).resolve_left (fun xA => bar ⟨uA.1,uA.2.trans (via_symm xA).2⟩)
    exact ⟨⟨a,p,aA,pB,slots,(via_symm uA).1,(via_symm vP).1,noJoin,
      ⟨u,highU,uA⟩,⟨v,vt,vP⟩,whiteToB,cover⟩⟩

/-- Any corner incident to a strict high site of the B component can
join it as long as the corner itself is strictly above the saddle. -/
theorem IntegerPeakPair.bViaOfIncident {t b : Face G} (peaks : IntegerPeakPair P r t A B)
    {v : Fin n} (vb : v ∈ b.val) (hb : height P r (corner t) < height P r (corner b))
    (V : Via (fun z => height P r (corner t) < height P r z) (center v) (corner peaks.bPeak)) :
    Via (fun z => height P r (corner t) < height P r z) (corner b) (corner peaks.bPeak) :=
  ⟨hb,(Relation.ReflTransGen.single ⟨Spoke.out vb,hb,V.1⟩).trans V.2⟩

/-- Every A corner in the strict B component has an actual higher white
centroid and an A-to-B rise along its incident edge. The higher B corner
stays in the same strict upper component. -/
theorem IntegerPeakPair.AB_rise_in_B_component {t : Face G}
    (peaks : IntegerPeakPair P r t A B)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4)
    (none : ∀ v : Fin n, ¬Critical P r (center v))
    {a : Face G} (aA : a.val ∈ A)
    (aToB : Via (fun v => height P r (corner t) < height P r v) (corner a) (corner peaks.bPeak)) :
    ∃ (b : Face G) (e : Edge G), b.val ∈ B ∧ sides e = {a,b} ∧
      height P r (corner b) = height P r (corner a)+6 ∧
      Via (fun v => height P r (corner t) < height P r v) (corner b) (corner peaks.bPeak) := by
  classical
  let H := height P r (corner t)
  let D (v : Site G) := H < height P r v
  have aHigh : D (corner a) := aToB.1
  have ar : a ≠ r := fun e => by rw [e] at aHigh; simp [D,H,root_height] at aHigh
  have ap : a ≠ peaks.bPeak := fun e => main_A_not_B part aA (e.symm ▸ peaks.bColor)
  have aa : a ≠ peaks.aPeak := fun e => peaks.separate (e ▸ aToB)
  have positive : 0 < arity P r a :=
    Nat.pos_of_ne_zero (fun zero => ((peaks.vacancies a).1 zero).elim ar (Or.elim · aa ap))
  have noPeak := no_fractional_center_peak P r part ac bc cc qa qb qc ra sq none
  have whiteHigh : ∃ w ∈ a.val, P.part w = true ∧
      height P r (corner a) < height P r (center w) := by
    apply Classical.byContradiction
    intro blocked
    have cap := (caps P r a).1
    have has : 0 < (highs P r a false).length := by unfold arity at positive; omega
    obtain ⟨v,hv⟩ := List.exists_mem_of_length_pos has
    obtain ⟨va,vb,vh⟩ := (high_mem P r).mp hv
    have wedge : HighWedge P r a v := by
      refine ⟨vb,va,vh,?_⟩
      intro w touch
      have wa := (touch_ends touch).2
      have white : P.part w = true := by
        simp [P.cross _ _ (touch_adj (List.mem_toFinset.mp a.property) touch),vb]
      exact lt_of_le_of_ne (le_of_not_gt (fun h => blocked ⟨w,wa,white,h⟩)) (radial_ne P r wa)
    obtain ⟨z,strand⟩ := wedge_strand P r wedge
    have endpoint := strand.endpoint P r (classColor A B) (classColor_proper part ac bc cc)
    cases z with
    | center v => exact noPeak v endpoint
    | corner g =>
      have toG := via_symm (strand_above P r strand aHigh)
      have gA : g.val ∈ A := (main_class_A_iff (B := B)).mp
        (endpoint.1.trans (main_class_A_iff.mpr aA))
      rcases (peaks.vacancies g).1 endpoint.2 with gr|ga|gp
      · have hi : D (corner g) := toG.1
        rw [gr] at hi
        simp [D,H,root_height] at hi
      · exact peaks.separate (ga ▸ (show Via D (corner g) (corner peaks.bPeak) from
          ⟨toG.1,toG.2.trans aToB.2⟩))
      · exact main_A_not_B part gA (gp.symm ▸ peaks.bColor)
  obtain ⟨w,wa,ww,high⟩ := whiteHigh
  obtain ⟨b,e,bB,wb,_,es,rise⟩ :=
    AB_rise_at_white_of_no_fractional P r part ac bc cc qa qb qc ra sq none aA wa ww high
  have wHigh : D (center w) := aHigh.trans high
  have bHigh : D (corner b) := by unfold D; change H < height P r (corner a) at aHigh; omega
  have wToB : Via D (center w) (corner peaks.bPeak) :=
    ⟨wHigh,(Relation.ReflTransGen.single ⟨Spoke.back wa,wHigh,aHigh⟩).trans aToB.2⟩
  exact ⟨b,e,bB,es,rise,peaks.bViaOfIncident P r wb bHigh wToB⟩

/-- The B peak is strictly higher than every other corner in its own
strict upper component. This does not compare peaks in different components. -/
theorem IntegerPeakPair.b_component_strict_maximum {t g : Face G}
    (peaks : IntegerPeakPair P r t A B) (noPeak : ∀ v, ¬CenterPeak P r v)
    (other : g ≠ peaks.bPeak)
    (gToB : Via (fun z => height P r (corner t) < height P r z) (corner g) (corner peaks.bPeak)) :
    height P r (corner g) < height P r (corner peaks.bPeak) := by
  by_contra! tooHigh
  let D (z : Site G) := height P r (corner t) < height P r z
  have positive (q : Face G) (eq : corner g = corner q) : 0 < arity P r q := by
    cases Site.corner.inj eq
    exact Nat.pos_of_ne_zero (fun zero => by
      rcases (peaks.vacancies g).1 zero with gr|ga|gp
      · have hi : D (corner g) := gToB.1
        rw [gr] at hi
        simp [D,root_height] at hi
      · exact peaks.separate (ga ▸ gToB)
      · exact other gp)
  obtain ⟨z,adj,high⟩ := strict_higher_spoke P r positive noPeak
  have zAbove : height P r (corner peaks.bPeak) < height P r z := tooHigh.trans_lt high
  have zToA := (strict_upper_reaches_peak P r peaks.vacancies noPeak zAbove).resolve_right
    (fun h => (Nat.lt_irrefl _) (via_symm h).1)
  have zToA' : Via D z (corner peaks.aPeak) :=
    ⟨peaks.bAbove.trans zToA.1,zToA.2.mono (fun _ _ h =>
      ⟨h.1,peaks.bAbove.trans h.2.1,peaks.bAbove.trans h.2.2⟩)⟩
  have gToA : Via D (corner g) (corner peaks.aPeak) :=
    ⟨gToB.1,(Relation.ReflTransGen.single ⟨adj,gToB.1,zToA'.1⟩).trans zToA'.2⟩
  exact peaks.separate ⟨(via_symm gToA).1,(via_symm gToA).2.trans gToB.2⟩

/-- Away from the saddle itself, any two high rim centroids of the
same corner belong to one strict upper component. -/
theorem IntegerPeakPair.high_rim_not_split {t g : Face G} (peaks : IntegerPeakPair P r t A B)
    (gt : g ≠ t) {x y : Fin n} (xg : x ∈ g.val) (yg : y ∈ g.val)
    (xA : Via (fun z => height P r (corner t) < height P r z) (center x) (corner peaks.aPeak))
    (yB : Via (fun z => height P r (corner t) < height P r z) (center y) (corner peaks.bPeak)) :
    False := by
  let D (z : Site G) := height P r (corner t) < height P r z
  let E (z : Site G) : Prop := match z with
    | center v => D (center v)
    | corner q => q ≠ t
  have weaker (z : Site G) (hz : D z) : E z := by
    cases z with
    | center v => exact hz
    | corner q => exact fun eq => (Nat.lt_irrefl _) (eq ▸ hz)
  have lift {u v : Site G} (p : Via D u v) : Via E u v :=
    ⟨weaker _ p.1,p.2.mono (fun _ _ e => ⟨e.1,weaker _ e.2.1,weaker _ e.2.2⟩)⟩
  obtain ⟨a,aw,aA⟩ := peaks.aRim
  obtain ⟨b,bt,bB⟩ := peaks.bRim
  have ab : a ≠ b := fun eq => peaks.separate
    ⟨(via_symm aA).1,(via_symm aA).2.trans (eq.symm ▸ bB).2⟩
  have apart := inward_wedge_separated_through_corners P r aw bt bB.1 ab
  have xy : Relation.ReflTransGen (fun z u => Spoke z u ∧ E z ∧ E u) (center x) (center y) :=
    (Relation.ReflTransGen.single ⟨Spoke.back xg,xA.1,gt⟩).tail ⟨Spoke.out yg,gt,yB.1⟩
  exact apart ⟨aA.1,(lift aA).2.trans ((lift (via_symm xA)).2.trans
    (xy.trans ((lift yB).2.trans (lift (via_symm bB)).2)))⟩

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.pure_integer_peak_components
#print axioms HeZhang.FacialMap.Sphere.Branch330.IntegerPeakPair.bViaOfIncident
#print axioms HeZhang.FacialMap.Sphere.Branch330.IntegerPeakPair.AB_rise_in_B_component
#print axioms HeZhang.FacialMap.Sphere.Branch330.IntegerPeakPair.b_component_strict_maximum
#print axioms HeZhang.FacialMap.Sphere.Branch330.IntegerPeakPair.high_rim_not_split
