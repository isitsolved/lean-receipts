import HeZhangSphere.Takeover222CompleteHighProvenance
import HeZhangSphere.EarProfile

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Seam Branch600 Branch330

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem mixed_stopped_base {u w : Fin n} {p : Face G} (m : MixedExit P r u p w) :
    ∃ b ∈ r.val, P.part b = false ∧ StopsAt P r b (center u) ∧
      ∀ k ≥ level P r u, ∀ q a, Arm P r b k q a → ∀ x ∈ G.neighbors a, x ∉ q.val →
        ∃ f : Face G, x ∈ f.val ∧ height P r (corner f) ≤ 6*k := by
  cases m.port with
  | @third v w p g L k a d ka kd ad h xi xout ap shared =>
    obtain ⟨b,z,br,bb,_,j,q,y,arm,arr,_⟩ := third_terminal P r h
    have clock := (third_base_levels P r L k h).1
    have rise := arr.unitRise
    have qh := arm_height P r arm
    have floor : level P r u = j+1 := by omega
    refine ⟨b,br,bb,⟨_,_,_,arm,.third arr h⟩,?_⟩
    intro l hl t z live
    have cap := stopped_arm_max_index P r arm (.third arr h) live
    omega
  | @twoThirds b v w q t g d p h gd bg vg bd vd ap arm =>
    obtain ⟨base,j,stem,qh,vh⟩ := two_thirds_trace P r h
    have foot := stem.base_fan P r
    have floor : level P r u = j := by unfold level; omega
    refine ⟨base,foot.2.1,foot.1,⟨_,_,_,stem,.twoThirds h⟩,?_⟩
    intro l hl a z live x xz xa
    have cap := stopped_arm_max_index P r stem (.twoThirds h) live
    obtain rfl : l = j := by omega
    obtain ⟨rfl,rfl⟩ := stem.deterministic P r live
    obtain rfl := next_white_unique h.fan.2.1 h.across xz h.outside xa
    have low := h.low
    exact ⟨t,h.opposite,by omega⟩

/-- Once both actual fractional source rays have stopped, no full old
ear survives even at the integer band of the later saddle. -/
theorem no_full_ear_after_both_mixed_saddles (sq : r.val.length = 4)
    {u v w : Fin n} {p t : Face G} (uv : u ≠ v)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    {k : ℕ} (late : max (level P r u) (level P r v) ≤ k) :
    fullEars P r (k+1) = ∅ := by
  classical
  obtain ⟨a,ar,ab,as',noA⟩ := mixed_stopped_base P r first
  obtain ⟨d,dr,db,ds',noD⟩ := mixed_stopped_base P r second
  have ad : a ≠ d := by
    intro eq
    have h := single_stop P r as' (eq.symm ▸ ds')
    exact uv (by cases h; rfl)
  let roots := r.val.filter (fun x => !P.part x)
  have member {x} (xr : x ∈ r.val) (xb : P.part x = false) : x ∈ roots := by simp [roots,xr,xb]
  have length : roots.length = 2 := by
    have sum := (List.filter_append_perm P.part r.val).length_eq
    simp only [List.length_append] at sum
    have whites := face_whites P r
    dsimp [roots]
    omega
  refine Finset.eq_empty_of_forall_not_mem ?_
  intro x hx
  obtain ⟨white,xh,full⟩ := (mem_fullEars P r).mp hx
  obtain ⟨q,b,fan,qh,xb,xOutside⟩ := fan_of_low_white P r white
    (show height P r (center x) = 6*k+4 by omega) (fun g xg => by have := full g xg; omega)
  obtain ⟨base,i,arm,hq⟩ := every_fan_on_arm P r fan
  have idx : i = k := by omega
  subst i
  have foot := arm.base_fan P r
  have baseMem := member foot.2.1 foot.1
  have eq : base = a ∨ base = d := by
    by_contra! ne
    have count := packing_length [a,d,base] roots (by simp [ad,ne.1.symm,ne.2.symm])
      (by simp [member ar ab,member dr db,baseMem])
    simp [length] at count
  have small : ∃ f : Face G, x ∈ f.val ∧ height P r (corner f) ≤ 6*k := by
    rcases eq with rfl|rfl
    · exact noA k ((le_max_left _ _).trans late) q b arm x xb xOutside
    · exact noD k ((le_max_right _ _).trans late) q b arm x xb xOutside
  obtain ⟨f,xf,low⟩ := small
  have := full f xf
  omega

/-- If the preceding full ear set is empty, every strict nonroot
vertex lies in or above the first old crossed layer. -/
theorem RelayBond.nonroot_strict_level_of_no_ear
    {A B C : List (List (Fin n))} {F : Fin n → ℚ}
    {ab bt ca : List (Edge G)} {floor : ℕ}
    (bond : RelayBond P r A B C F ab bt ca floor)
    (noEar : fullEars P r bond.firstLayer = ∅)
    {x : Fin n} (pure : Strict bond.shore (!bond.shore r) x) :
    bond.firstLayer ≤ level P r x := by
  have allHigh (g : Face G) (xg : x ∈ g.val) : 6*bond.firstLayer ≤ height P r (corner g) := by
    by_contra! low
    have eq := (bond.root_shore_below_first_layer P r low).symm.trans (pure g xg)
    cases root : bond.shore r <;> simp [root] at eq
  by_contra! low
  have hx : height P r (center x) < 6*bond.firstLayer := by unfold level at low; omega
  cases col : P.part x
  · obtain ⟨g,xg,lg⟩ := black_has_low_corner P r col
    have := allHigh g xg
    omega
  · have hm := height_mod P r (center x)
    simp [phase,col] at hm
    obtain ⟨L⟩ := link_exists (G := G) x
    have rad := height_of_radius P r (L.incident 0)
    simp [phase,col] at rad
    have h := allHigh _ (L.incident 0)
    have ear := (mem_fullEars P r (w := x) (h := bond.firstLayer)).mpr ⟨col,by omega,fun q xq => by
      have rad := height_of_radius P r xq
      simp [phase,col] at rad
      have qh := allHigh q xq
      omega⟩
    simp [noEar] at ear

#print axioms no_full_ear_after_both_mixed_saddles
#print axioms RelayBond.nonroot_strict_level_of_no_ear

end HeZhang.FacialMap.Sphere.Branch222
