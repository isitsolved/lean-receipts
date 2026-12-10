import HeZhangSphere.Takeover222CompleteUpperEars
import HeZhangSphere.Takeover222CompleteUpperCoarea

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Seam Branch600 Branch330
open private spoke_shore_constant from HeZhangSphere.Branch222RelayLowerShore
open private high_peak_partition from HeZhangSphere.Takeover222CompleteHighShore

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem flat_white_is_peak {k : ℕ} {x : Fin n} (white : P.part x = true)
    (atK : level P r x = k) (flat : ∀ g : Face G, x ∈ g.val → height P r (corner g) ≤ 6*k) :
    CenterPeak P r x := by
  have rem := height_mod P r (center x)
  simp [phase,white] at rem
  have xh : height P r (center x) = 6*k+4 := by unfold level at atK; omega
  refine ⟨fun g xg => (flat g xg).trans_lt (by omega),?_⟩
  intro y xy
  have black : P.part y = false := by simp [P.cross _ _ xy,white]
  have step := level_step r (G.symmetric _ _ xy) black
  obtain ⟨g,_,_,xg,yg,_,_⟩ := edge_faces xy
  have rad := height_of_radius P r yg
  simp [phase,black] at rad
  have bound := flat g xg
  unfold level at step
  omega

private theorem via_strict_of_bounded
    {s : Face G → Bool} {k : ℕ}
    (bounded : ∀ e : Edge G, s (left G e) ≠ s (right G e) →
      level P r (src G e) ≤ k ∧ level P r (dst G e) ≤ k)
    {a p : Face G} (route : Via (fun z => 6*k+4 < height P r z) (corner a) (corner p)) :
    s a = s p := by
  let mask (x : Fin n) := if level P r x ≤ k then 0 else 1
  have cut : BoundaryAt s mask 0 := fun e cross => ⟨if_pos (bounded e cross).1,if_pos (bounded e cross).2⟩
  apply spoke_shore_constant (D := fun z => 6*k+4 < height P r z) _ route
  intro x hx g xg
  have mod := height_mod P r (center x)
  have outside : ¬level P r x ≤ k := by
    unfold level
    cases col : P.part x <;> simp [phase,col] at mod <;> omega
  exact strict_off_level cut (by change (if level P r x ≤ k then 0 else 1) ≠ 0; simp [outside]) xg

/-- In a bounded omission, the high part of the nonroot component
propagates to its anchor. The first-layer white vertices touching that
component have a strictly higher nonroot corner. -/
theorem RelayBond.bounded_component_white_supply_at
    {A B C : List (List (Fin n))} {F : Fin n → ℚ}
    {ab bt ca : List (Edge G)} {floor H : ℕ} {p : Face G} {dest : Site G}
    (bond : RelayBond P r A B C F ab bt ca floor)
    (unit : ∀ g, occupancyQ P F g = 1)
    (noEar : fullEars P r bond.firstLayer = ∅)
    (near : H < 6*bond.firstLayer)
    (bounded : ∀ e : Edge G, bond.shore (left G e) ≠ bond.shore (right G e) →
      level P r (src G e) ≤ bond.firstLayer ∧ level P r (dst G e) ≤ bond.firstLayer)
    (component : ∀ q, bond.shore q = !bond.shore r →
      Via (fun z => H < height P r z) (corner q) dest)
    (exclude : ∀ x, P.part x = true → level P r x = bond.firstLayer → CenterPeak P r x →
      ¬Via (fun z => H < height P r z) (center x) dest)
    (anchor : Via (fun z => 6*bond.firstLayer+4 < height P r z) (corner p) dest)
    (rises : ∀ q, 6*bond.firstLayer < height P r (corner q) →
      Via (fun z => H < height P r z) (corner q) dest →
      Via (fun z => 6*bond.firstLayer+4 < height P r z) (corner q) dest) :
    let k := bond.firstLayer
    let s := bond.shore
    s p = !s r ∧ ∀ x, P.part x = true → level P r x = k →
      (∃ q : Face G, x ∈ q.val ∧ s q = !s r) →
      ∃ q : Face G, x ∈ q.val ∧ 6*k < height P r (corner q) ∧ s q = !s r := by
  dsimp only
  let k := bond.firstLayer
  let s := bond.shore
  let D (z : Site G) := H < height P r z
  have whiteRoute {x : Fin n} (levelX : k ≤ level P r x)
      {g : Face G} (xg : x ∈ g.val) (gn : s g = !s r) : Via D (center x) dest := by
    have high : D (center x) := by dsimp [D]; unfold level at levelX; omega
    have route := component g gn
    exact ⟨high,route.2.head ⟨Spoke.back xg,high,route.1⟩⟩
  have highFace {x : Fin n} (white : P.part x = true) (atK : level P r x = k)
      (route : Via D (center x) dest) :
      ∃ q : Face G, x ∈ q.val ∧ 6*k < height P r (corner q) := by
    apply Classical.byContradiction
    intro all
    have peak := flat_white_is_peak P r white atK (fun g xg => by
      by_contra! h
      exact all ⟨g,xg,h⟩)
    exact exclude x white atK peak route
  obtain ⟨g,gn⟩ : ∃ g, s g = !s r := by
    cases h : s r
    · simpa [h,s] using bond.nonempty
    · simpa [h,s] using bond.proper
  obtain ⟨x,xg,pure,_⟩ := occupied_strict P bond.flat g (by rw [unit]; norm_num)
  have xPure : Strict s (!s r) x := gn ▸ pure
  obtain ⟨y,yWhite,yPure⟩ : ∃ y, P.part y = true ∧ Strict s (!s r) y := by
    cases color : P.part x
    · exact ⟨bond.matching.mate x,by simp [P.cross _ _ (bond.matching.adjacent x),color],bond.paired _ x xPure⟩
    · exact ⟨x,color,xPure⟩
  obtain ⟨L⟩ := link_exists (G := G) y
  have yLevel : k ≤ level P r y := bond.nonroot_strict_level_of_no_ear P r noEar yPure
  have yRoute := whiteRoute yLevel (L.incident 0) (yPure _ (L.incident 0))
  obtain ⟨a,ya,highA⟩ : ∃ a : Face G, y ∈ a.val ∧ 6*k < height P r (corner a) := by
    rcases eq_or_lt_of_le yLevel with same|larger
    · exact highFace yWhite same.symm yRoute
    · have bound := lower_relay_corner_height_ge_layer P r (rfl : level P r y = level P r y) (L.incident 0)
      exact ⟨_,L.incident 0,by omega⟩
  have joinAnchor (a : Face G) (path : Via (fun z => 6*k+4 < height P r z) (corner a) dest) :
      Via (fun z => 6*k+4 < height P r z) (corner a) (corner p) :=
    ⟨path.1,path.2.trans (via_symm anchor).2⟩
  have pn : s p = !s r := by
    have ar := rises a highA (component a (yPure a ya))
    exact (via_strict_of_bounded P r bounded (joinAnchor _ ar)).symm.trans (yPure a ya)
  refine ⟨pn,?_⟩
  rintro x white atK ⟨g,xg,gn⟩
  have xr := whiteRoute atK.ge xg gn
  obtain ⟨a,xa,high⟩ := highFace white atK xr
  have ha : D (corner a) := by dsimp [D]; omega
  have ar : Via D (corner a) dest := ⟨ha,xr.2.head ⟨Spoke.out xa,ha,xr.1⟩⟩
  exact ⟨a,xa,high,(via_strict_of_bounded P r bounded (joinAnchor _ (rises a high ar))).trans pn⟩

theorem RelayBond.bounded_component_white_supply
    {A B C : List (List (Fin n))} {F : Fin n → ℚ}
    {ab bt ca : List (Edge G)} {floor H : ℕ} {p : Face G} {dest : Site G}
    (bond : RelayBond P r A B C F ab bt ca floor)
    (unit : ∀ g, occupancyQ P F g = 1)
    (noEar : fullEars P r bond.firstLayer = ∅)
    (near : H+2 < 6*bond.firstLayer)
    (bounded : ∀ e : Edge G, bond.shore (left G e) ≠ bond.shore (right G e) →
      level P r (src G e) ≤ bond.firstLayer ∧ level P r (dst G e) ≤ bond.firstLayer)
    (component : ∀ q, bond.shore q = !bond.shore r →
      Via (fun z => H < height P r z) (corner q) dest)
    (exclude : ∀ x, P.part x = true → level P r x = bond.firstLayer → CenterPeak P r x →
      ¬Via (fun z => H < height P r z) (center x) dest)
    (anchor : Via (fun z => 6*bond.firstLayer+4 < height P r z) (corner p) dest)
    (rises : ∀ q, 6*bond.firstLayer < height P r (corner q) →
      Via (fun z => H < height P r z) (corner q) dest →
      Via (fun z => 6*bond.firstLayer+4 < height P r z) (corner q) dest) :
    let k := bond.firstLayer
    let s := bond.shore
    s p = !s r ∧ ∀ x, P.part x = true → level P r x = k →
      (∃ q : Face G, x ∈ q.val ∧ s q = !s r) →
      ∃ q : Face G, x ∈ q.val ∧ 6*k < height P r (corner q) ∧ s q = !s r := by
  exact bond.bounded_component_white_supply_at P r unit noEar (by omega) bounded component exclude anchor rises


/-- In a bounded omission confined to an integer peak component, every
white centroid of the first crossed layer touching the nonroot shore
also touches a strictly higher nonroot corner. -/
theorem RelayBond.bounded_integer_peak_white_supply_at
    {A B C : List (List (Fin n))} {F : Fin n → ℚ}
    {ab bt ca : List (Edge G)} {floor H : ℕ} {p : Face G} {w : Fin n}
    (bond : RelayBond P r A B C F ab bt ca floor)
    (unit : ∀ g, occupancyQ P F g = 1)
    (noEar : fullEars P r bond.firstLayer = ∅)
    (near : H < 6*bond.firstLayer)
    (bounded : ∀ e : Edge G, bond.shore (left G e) ≠ bond.shore (right G e) →
      level P r (src G e) ≤ bond.firstLayer ∧ level P r (dst G e) ≤ bond.firstLayer)
    (component : ∀ q, bond.shore q = !bond.shore r →
      Via (fun z => H < height P r z) (corner q) (corner p))
    (noShared : ¬Via (fun z => H < height P r z) (center w) (corner p))
    (uniquePeak : ∀ x, CenterPeak P r x → x = w)
    (anchorHeight : 6*bond.firstLayer+4 < height P r (corner p))
    (rises : ∀ q, 6*bond.firstLayer < height P r (corner q) →
      Via (fun z => H < height P r z) (corner q) (corner p) →
      Via (fun z => 6*bond.firstLayer+4 < height P r z) (corner q) (corner p)) :
    let k := bond.firstLayer
    let s := bond.shore
    s p = !s r ∧ ∀ x, P.part x = true → level P r x = k →
      (∃ q : Face G, x ∈ q.val ∧ s q = !s r) →
      ∃ q : Face G, x ∈ q.val ∧ 6*k < height P r (corner q) ∧ s q = !s r := by
  exact bond.bounded_component_white_supply_at P r unit noEar near bounded component
    (fun x _ _ peak path => noShared (uniquePeak x peak ▸ path)) ⟨anchorHeight,.refl⟩ rises
theorem RelayBond.bounded_integer_peak_white_supply
    {A B C : List (List (Fin n))} {F : Fin n → ℚ}
    {ab bt ca : List (Edge G)} {floor H : ℕ} {p : Face G} {w : Fin n}
    (bond : RelayBond P r A B C F ab bt ca floor)
    (unit : ∀ g, occupancyQ P F g = 1)
    (noEar : fullEars P r bond.firstLayer = ∅)
    (near : H+2 < 6*bond.firstLayer)
    (bounded : ∀ e : Edge G, bond.shore (left G e) ≠ bond.shore (right G e) →
      level P r (src G e) ≤ bond.firstLayer ∧ level P r (dst G e) ≤ bond.firstLayer)
    (component : ∀ q, bond.shore q = !bond.shore r →
      Via (fun z => H < height P r z) (corner q) (corner p))
    (noShared : ¬Via (fun z => H < height P r z) (center w) (corner p))
    (uniquePeak : ∀ x, CenterPeak P r x → x = w)
    (anchorHeight : 6*bond.firstLayer+4 < height P r (corner p))
    (rises : ∀ q, 6*bond.firstLayer < height P r (corner q) →
      Via (fun z => H < height P r z) (corner q) (corner p) →
      Via (fun z => 6*bond.firstLayer+4 < height P r z) (corner q) (corner p)) :
    let k := bond.firstLayer
    let s := bond.shore
    s p = !s r ∧ ∀ x, P.part x = true → level P r x = k →
      (∃ q : Face G, x ∈ q.val ∧ s q = !s r) →
      ∃ q : Face G, x ∈ q.val ∧ 6*k < height P r (corner q) ∧ s q = !s r := by
  exact bond.bounded_integer_peak_white_supply_at P r unit noEar (by omega) bounded component noShared uniquePeak anchorHeight rises


#print axioms RelayBond.bounded_integer_peak_white_supply

end HeZhang.FacialMap.Sphere.Branch222
