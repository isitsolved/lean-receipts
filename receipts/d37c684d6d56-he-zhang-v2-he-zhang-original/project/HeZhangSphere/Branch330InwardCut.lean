import HeZhangSphere.Branch330Inward
import HeZhangSphere.Branch411Width
import HeZhangSphere.ShortBoundary

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- Cutting on a level of an inward repair keeps each strictly lower
centroid on the root shore. The only new lower centroids are the adjacent
pair from one band. Their low corner attaches them to the root shore. -/
theorem InwardBands.low_shore {f : Fin n → ℚ} (bands : InwardBands P r f)
    {s : Face G → Bool} {k : ℕ}
    (cut : ∀ e : Edge G, s (left G e) ≠ s (right G e) → f (src G e) = (k : ℚ) ∧ f (dst G e) = (k : ℚ)) :
    ∀ x, f x < (k : ℚ) → Strict s (s r) x := by
  classical
  let mask (x : Fin n) : ℕ := if f x = (k : ℚ) then 1 else 0
  have boundary : BoundaryAt s mask 1 := fun e diff => by simp [mask,(cut e diff).1,(cut e diff).2]
  have off {x} (h : f x ≠ (k : ℚ)) {g : Face G} (xg : x ∈ g.val) : Strict s (s g) x :=
    strict_off_level boundary (show mask x ≠ 1 by simp [mask,h]) xg
  have below (x) (hx : level P r x < k) : Strict s (s r) x := by
    refine short_path_root_side_of_low P r (a := center x) (k := k) (s := s) ?_ (height_path P r _) ?_
    · intro v lv g vg
      have lt : (level P r v : ℚ) < k := by exact_mod_cast lv
      apply off _ vg
      rcases bands.range P r v with h|h <;> unfold initial at h <;> linarith
    · unfold level at hx; omega
  have lowCorner {g : Face G} (hg : height P r (corner g) ≤ 6*k) : s g = s r := by
    by_cases eq : g = r
    · rw [eq]
    obtain ⟨v,vg,lt⟩ := lower_incident_center P r eq
    exact below v (by unfold level; omega) g vg
  intro x fx
  by_cases old : level P r x < k
  · exact below x old
  have atBand : level P r x = k := by
    have le : (k : ℚ) ≤ (level P r x : ℚ) := by exact_mod_cast (Nat.le_of_not_gt old)
    rcases bands.range P r x with h|h
    · unfold initial at h; linarith
    have lt : (level P r x : ℚ) < (k : ℚ)+1 := by unfold initial at h; linarith
    have z : level P r x < k+1 := by exact_mod_cast lt
    omega
  rcases bands k with fixed|⟨q,t,b,w,mv,lb,lw,values⟩
  · rw [fixed x atBand,initial,atBand] at fx
    exact False.elim (lt_irrefl _ fx)
  have bw : b ≠ w := unequal G (dartOf G mv.across)
  have black : f b ≠ (k : ℚ) := by simp [values b lb,bw,initial,lb]
  have white : f w ≠ (k : ℚ) := by simp [values w lw,bw.symm,initial,lw]
  have qh : height P r (corner q) = 6*k := by
    have a := (mv.band P r).1
    have d := height_mod P r (corner q)
    simp [phase] at d
    omega
  have qb : Strict s (s r) b := lowCorner qh.le ▸ off black mv.start.onFace
  by_cases xb : x = b
  · exact xb ▸ qb
  by_cases xw : x = w
  · obtain ⟨a,_,_,ba,wa,_,_⟩ := edge_faces mv.across
    exact xw ▸ ((qb a ba) ▸ off white wa)
  rw [values x atBand] at fx
  simp [xb,xw,initial,atBand] at fx

set_option maxHeartbeats 800000 in
/-- The inward width estimate with the exact charge term. Besides
ordinary ears, the only possible strict white plateau vertex is the
white end of the actual next-band move. -/
theorem InwardBands.width_of_charge {f : Fin n → ℚ} (bands : InwardBands P r f)
    (bin : Binary P f) (fixedZero : ∀ x, level P r x = 0 → f x = 0)
    {s : Face G → Bool} {k : ℕ}
    (cut : ∀ e : Edge G, s (left G e) ≠ s (right G e) → f (src G e) = (k : ℚ) ∧ f (dst G e) = (k : ℚ)) :
    ∃ p : Fin n → ℕ, (∀ x, (p x : ℚ) = f x) ∧
      3 ∣ boundaryLength (G := G) (highPart p s (!s r) k) ∧
      (boundaryLength (G := G) (highPart p s (!s r) k) : ℤ) ≤
        -3*charge P s (!s r) + 3*((Branch411.ordinaryEars P r s k).card+1) ∧
      ((∀ v, level P r v = k+1 → f v = initial P r v) →
        (boundaryLength (G := G) (highPart p s (!s r) k) : ℤ) ≤
          -3*charge P s (!s r) + 3*(Branch411.ordinaryEars P r s k).card) ∧
      (boundaryLength (G := G) (highPart p s (!s r) k) : ℤ) ≤
        -3*charge P s (!s r) + 3*(plateauWhites P p s (!s r) k).card ∧
      (∀ v ∈ plateauWhites P p s (!s r) k,
        v ∈ Branch411.ordinaryEars P r s k ∨
          level P r v = k+1 ∧ f v ≠ initial P r v) := by
  classical
  have nat (v) : ∃ j : ℕ, (j : ℚ) = f v := by
    by_cases e : level P r v = 0
    · exact ⟨0,by simp [fixedZero v e]⟩
    rcases bands.range P r v with a|a
    · exact ⟨_,a.symm⟩
    · exact ⟨level P r v-1,by rw [Nat.cast_sub (by omega)]; exact a.symm⟩
  choose p eq using nat
  let b := !s r
  have bd : BoundaryAt s p k := fun e diff => ⟨by exact_mod_cast ((eq _).trans (cut e diff).1),
    by exact_mod_cast ((eq _).trans (cut e diff).2)⟩
  have mono (x y) (xy : y ∈ G.neighbors x) (black : P.part x = false) : p y ≤ p x := by
    let e := undirected (dartOf G xy)
    have l : load P f e = f x - f y := by
      have wb := P.cross _ _ xy
      unfold load src dst
      rw [show e.val.val = edge x y from edge_pair _]
      unfold edge
      split <;> simp [black,wb]
    have le : f y ≤ f x := by rcases bin e with z|z <;> linarith
    rw [←eq,←eq] at le
    exact_mod_cast le
  have ge (v) (pure : Strict s b v) : k ≤ p v := by
    by_contra! lt
    obtain ⟨L⟩ := link_exists (G := G) v
    have fLt : f v < (k : ℚ) := by rw [←eq]; exact_mod_cast lt
    have sg := (bands.low_shore P r cut _ fLt (L.face 0) (L.incident 0)).symm.trans (pure _ (L.incident 0))
    cases h : s r <;> simp [b,h] at sg
  have bound := plateau_charge_bound P p mono bd ge
  let W := plateauWhites P p s b k
  let E := Branch411.ordinaryEars P r s k
  have lowCorner {g : Face G} (hg : height P r (corner g) ≤ 6*k) : s g = s r := by
    by_cases h : g = r
    · rw [h]
    obtain ⟨v,vg,lv⟩ := lower_incident_center P r h
    have old : level P r v < k := by unfold level; omega
    have lt : (level P r v : ℚ) < k := by exact_mod_cast old
    have fLt : f v < (k : ℚ) := by
      rcases bands.range P r v with a|a <;> unfold initial at a <;> linarith
    exact bands.low_shore P r cut _ fLt g vg
  have ordinary {v : Fin n} (vW : v ∈ W) (vK : level P r v = k) : v ∈ E := by
    obtain ⟨white,_,pure⟩ := (Finset.mem_filter.mp vW).2
    unfold E Branch411.ordinaryEars
    refine Finset.mem_filter.mpr ⟨?_,?_⟩
    · exact Finset.mem_filter.mpr ⟨by simp,pure,vK.le,white⟩
    change ∀ g : Face G, v ∈ g.val → 6*k < height P r (corner g)
    intro g vg
    by_contra! bad
    have opposite := (lowCorner bad).symm.trans (pure g vg)
    cases h : s r <;> simp [b,h] at opposite
  have old {v : Fin n} (vW : v ∈ W) : level P r v = k ∨ level P r v = k+1 := by
    have vk := (Finset.mem_filter.mp vW).2.2.1
    have fv : f v = (k : ℚ) := (eq v).symm.trans (by rw [vk])
    rcases bands.range P r v with a|a <;> unfold initial at a
    · left; exact_mod_cast a.symm.trans fv
    · right; exact_mod_cast (show (level P r v : ℚ) = (k : ℚ)+1 by linarith)
  have flatCard (flat : ∀ v, level P r v = k+1 → f v = initial P r v) : W.card ≤ E.card := by
    apply Finset.card_le_card
    intro v vW
    rcases old vW with h|h
    · exact ordinary vW h
    have vk := (Finset.mem_filter.mp vW).2.2.1
    have fv : f v = (k : ℚ) := (eq v).symm.trans (by rw [vk])
    rw [flat v h,initial,h] at fv
    push_cast at fv
    linarith
  have count : W.card ≤ E.card+1 := by
    rcases bands (k+1) with flat|⟨q,t,u,w,mv,lu,lw,values⟩
    · exact (flatCard flat).trans (by omega)
    have sub : W ⊆ insert w E := by
      intro v vW
      rcases old vW with h|h
      · exact Finset.mem_insert.mpr (.inr (ordinary vW h))
      have white := (Finset.mem_filter.mp vW).2.1
      have vu : v ≠ u := fun i => by simp [i,mv.start.black] at white
      have vw : v = w := by
        by_contra ne
        have vk := (Finset.mem_filter.mp vW).2.2.1
        have fv : f v = (k : ℚ) := (eq v).symm.trans (by rw [vk])
        rw [values v h] at fv
        simp [vu,ne,initial,h] at fv
      exact Finset.mem_insert.mpr (.inl vw)
    exact (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
  have divisible : 3 ∣ boundaryLength (G := G) (highPart p s b k) := by
    let R := highPart p s b k
    have closed (x y) (hx : R x = true) (xy : y ∈ G.neighbors x) (hy : k+1 ≤ p y) : R y = true := by
      obtain ⟨g,gm,d⟩ := dart_iff.mp xy
      let q : Face G := ⟨g,List.mem_toFinset.mpr gm⟩
      obtain ⟨xq,yq⟩ := dart_ends d
      have sg := (of_decide_eq_true hx).2 q xq
      exact decide_eq_true ⟨hy,sg ▸ strict_off_level bd (show p y ≠ k by omega) yq⟩
    have total := component_mass_of_order P p mono (k+1) R (fun _ hx => (of_decide_eq_true hx).1) closed
    let m : ℤ := ∑ x : Fin n, if R x then spin P x else 0
    change 3*m = (boundaryLength (G := G) R : ℤ) at total
    have nonneg : 0 ≤ m := by omega
    exact ⟨m.toNat,by change boundaryLength (G := G) R = 3*m.toNat; omega⟩
  change (boundaryLength (G := G) (highPart p s b k) : ℤ) ≤
    -3*charge P s b + 3*(W.card : ℤ) at bound
  refine ⟨p,eq,divisible,?_,?_,bound,?_⟩
  · change (boundaryLength (G := G) (highPart p s b k) : ℤ) ≤
      -3*charge P s b + 3*((E.card : ℤ)+1)
    omega
  · intro flat
    have exactCount := flatCard flat
    change (boundaryLength (G := G) (highPart p s b k) : ℤ) ≤
      -3*charge P s b + 3*E.card
    omega
  · intro v hv
    rcases old hv with h|h
    · exact .inl (ordinary hv h)
    · refine .inr ⟨h,?_⟩
      intro fixed
      have pv := (Finset.mem_filter.mp hv).2.2.1
      have fv := (eq v).symm.trans (congrArg Nat.cast pv)
      rw [fixed,initial,h,Nat.cast_add,Nat.cast_one] at fv
      linarith

/-- A balanced cut of an inward repair has at most one additional white
plateau vertex besides the ordinary ears of the original distance. -/
theorem InwardBands.width {f : Fin n → ℚ} (bands : InwardBands P r f)
    (bin : Binary P f) (fixedZero : ∀ x, level P r x = 0 → f x = 0)
    {s : Face G → Bool} {k : ℕ}
    (cut : ∀ e : Edge G, s (left G e) ≠ s (right G e) → f (src G e) = (k : ℚ) ∧ f (dst G e) = (k : ℚ))
    (zero : charge P s (!s r) = 0) :
    ∃ p : Fin n → ℕ, (∀ x, (p x : ℚ) = f x) ∧
      3 ∣ boundaryLength (G := G) (highPart p s (!s r) k) ∧
      boundaryLength (G := G) (highPart p s (!s r) k) ≤
        3*((Branch411.ordinaryEars P r s k).card+1) ∧
      ((∀ v, level P r v = k+1 → f v = initial P r v) →
        boundaryLength (G := G) (highPart p s (!s r) k) ≤ 3*(Branch411.ordinaryEars P r s k).card) := by
  obtain ⟨p,cast,div,cap,flatCap,_,_⟩ := bands.width_of_charge P r bin fixedZero cut
  rw [zero,mul_zero,zero_add] at cap
  refine ⟨p,cast,div,by exact_mod_cast cap,?_⟩
  intro flat
  have bound := flatCap flat
  rw [zero,mul_zero,zero_add] at bound
  exact_mod_cast bound

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.InwardBands.low_shore
#print axioms HeZhang.FacialMap.Sphere.Branch330.InwardBands.width

#print axioms HeZhang.FacialMap.Sphere.Branch330.InwardBands.width_of_charge
