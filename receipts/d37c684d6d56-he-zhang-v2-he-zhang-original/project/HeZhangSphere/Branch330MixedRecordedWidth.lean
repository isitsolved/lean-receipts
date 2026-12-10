import HeZhangSphere.Branch330MixedRecordedChain
import HeZhangSphere.Branch330FractionalBondsUpper
import HeZhangSphere.Branch222DoubleCut

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600 Seam
open private repaired_color from HeZhangSphere.Branch330MixedRecorded
open private inward_nat_mono from HeZhangSphere.Branch330FractionalBondsUpper
open private lowPure exposed from HeZhangSphere.Branch411Width

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- The projected cut before the first integer move has no far vertices
below its level. Every strict white plateau vertex is either the lowered
white or an old level-k white incident to an old low far corner. -/
theorem mixed_first_gate_high_data
    {s t u : Face G} {b y w x : Fin n} {f h z F : Fin n → ℚ}
    (rep : MixedRepairs P r s u f h z)
    (c : Face G → ZMod 3) (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e))
    (sq : r.val.length = 4) (saddle : 2 ≤ arity P r s)
    (frac : Critical P r (center w)) (uRegular : arity P r u ≤ 1)
    (anchor : level P r x = height P r (corner u)/6)
    (xu : x ∈ u.val) (xs : x ∉ s.val)
    (join : F = anchorPotential P (Branch222.combine (initial P r) f
      (Branch222.combine (initial P r) h z)) x)
    (full : ∀ e, atVertex x e → load P F e = 1)
    (occ : ∀ q, 0 < occupancyQ P F q)
    (mv : Inward P r s t b y) {k : ℕ} (pos : 0 < k) (below : k < level P r x)
    (bk : level P r b = k+1)
    (values : ∀ v, level P r v = k+1 →
      h v = initial P r v - (if v = b then 1 else 0) - (if v = y then 1 else 0))
    {d : Face G → Bool} (cut : MixedLevelCut F d (k : ℚ))
    (strict : Strict d (d t) y) (split : d s ≠ d t) :
    let H := Branch222.combine (initial P r) f h
    ∃ p : Fin n → ℕ, (∀ v, (p v : ℚ) = H v) ∧
      BoundaryAt d p k ∧ (∀ v, p v < k → Strict d (d r) v) ∧
      (∀ v, Strict d (!d r) v → k ≤ p v) ∧
      (∀ q, d q = !d r ↔ ∃ v ∈ q.val, highPart p d (!d r) k v = true) ∧
      ∀ v ∈ plateauWhites P p d (!d r) k, v = y ∨ level P r v = k ∧
        ∃ q : Face G, v ∈ q.val ∧ height P r (corner q) ≤ 6*k ∧ d q ≠ d r := by
  classical
  let H := Branch222.combine (initial P r) f h
  obtain ⟨_,ray⟩ := rep.source
  have before : k < height P r (corner u)/6 := anchor ▸ below
  have proj : MixedLevelCut H d (k : ℚ) :=
    (rep.boundary_reductions (join ▸ full) (join ▸ cut)).1
      (by exact_mod_cast before)
  have band := mv.band P r
  have sBand : height P r (corner s)/6 = k+1 := band.1.symm.trans bk
  have yk : level P r y = k+1 := mv.flat.symm.trans bk
  have bv : x ≠ b := fun eq => xs (eq ▸ mv.start.onFace)
  have yv : x ≠ y := by
    intro eq
    have uCol := repaired_color P r c proper ray
    have tCol := (mv.same_color P r c proper).symm.trans (saddle_root_color P r c proper saddle)
    have tu := around_distinct G c proper mv.target (eq ▸ xu) (tCol.trans uCol.symm)
    have ht := band.2.2
    rw [tu,←anchor,eq,yk,sBand] at ht
    omega
  have range (v : Fin n) : H v = initial P r v-1 ∨ H v = initial P r v ∨
      H v = initial P r v+1 := by
    rcases mixed_vertex_disjoint P r ray rep.aBands v with base|base
    · rcases rep.aBands.range P r v with h0|h1
      · exact .inr (.inl (by simp [H,Branch222.combine,base,h0]))
      · exact .inl (by simp [H,Branch222.combine,base,h1])
    · rcases ray.range P r v with f0|f1
      · exact .inr (.inl (by simpa [H,Branch222.combine,base,Branch411.initial,initial] using f0))
      · exact .inr (.inr (by simpa [H,Branch222.combine,base,Branch411.initial,initial] using f1))
  have toNat (v : Fin n) : ∃ j : ℕ, (j : ℚ) = H v := by
    rcases range v with down|same|up
    · have lv : 0 < level P r v := by
        by_cases h0 : level P r v = 0
        · have flat := rep.aLow v (by omega : level P r v < height P r (corner s)/6)
          rcases ray.range P r v with f0|f1 <;>
            simp only [H,Branch222.combine,flat,add_sub_cancel_right] at down <;>
            unfold Branch411.initial initial at * <;> linarith
        · omega
      exact ⟨level P r v-1,by rw [Nat.cast_sub lv]; exact down.symm⟩
    · exact ⟨level P r v,same.symm⟩
    · exact ⟨level P r v+1,by unfold initial at up; push_cast; exact up.symm⟩
  choose p cast using toNat
  have bd : BoundaryAt d p k := fun e diff =>
    ⟨by exact_mod_cast ((cast _).trans (proj e diff).1),
     by exact_mod_cast ((cast _).trans (proj e diff).2)⟩
  have subOne : (↑(k-1) : ℚ)+1 = (k : ℚ) := by rw [Nat.cast_sub pos]; ring
  have belowRoot (v : Fin n) (lt : H v < (k : ℚ)) : Strict d (d r) v := by
    apply mixed_source_inward_low_shore P r ray rep.aBands (k := k-1)
    · simpa only [subOne] using proj
    · simpa only [subOne] using lt
  have ge (v : Fin n) (pure : Strict d (!d r) v) : k ≤ p v := by
    apply le_of_not_gt
    intro lt
    obtain ⟨L⟩ := link_exists (G := G) v
    have q : H v < (k : ℚ) := by rw [←cast]; exact_mod_cast lt
    have root := belowRoot v q
    have clash := (root _ (L.incident 0)).symm.trans (pure _ (L.incident 0))
    cases v : d r <;> simp [v] at clash
  have anchorHigh : (k : ℚ) < H x := by
    by_cases tie : level P r x = k+1
    · have hx : h x = initial P r x := by simpa [bv,yv] using values x tie
      rcases ray.range P r x with fx|fx <;>
        simp only [H,Branch222.combine,hx,add_sub_cancel_right,fx,Branch411.initial,tie] <;>
        push_cast <;> linarith
    · have rise : (k : ℚ)+1 < (level P r x : ℚ) := by
        exact_mod_cast (show k+1 < level P r x by omega)
      rcases range x with lo|eq|hi <;> unfold initial at * <;> linarith
  let R := highPart p d (!d r) k
  have faces (q : Face G) : d q = !d r ↔ ∃ v ∈ q.val, R v = true := by
    constructor
    · intro side
      obtain ⟨v,vq,pure,off⟩ := occupied_strict P cut q (occ q)
      refine ⟨v,vq,decide_eq_true ⟨?_,side ▸ pure⟩⟩
      have lo := ge v (side ▸ pure)
      refine lt_of_le_of_ne lo (fun eq => ?_)
      have Hk : H v = (k : ℚ) := by rw [←cast,←eq]
      have vx : v ≠ x := fun e => by subst v; linarith
      have vBound : level P r v ≤ k+1 := by
        have lvq : (level P r v : ℚ) ≤ (k : ℚ)+1 := by
          rcases range v with a|a|a <;> unfold initial at a <;> linarith
        exact_mod_cast lvq
      have zFix : z v = initial P r v := rep.bLow v (by omega)
      have same : F v = H v := by simp [join,H,anchorPotential,vx,Branch222.combine,zFix]
      exact off (same.trans Hk)
    · rintro ⟨v,vq,high⟩
      exact (of_decide_eq_true high).2 q vq
  refine ⟨p,cast,bd,(fun v lt => belowRoot v (by rw [←cast]; exact_mod_cast lt)),ge,faces,?_⟩
  intro v vW
  obtain ⟨white,flat,pure⟩ := (Finset.mem_filter.mp vW).2
  have vf : H v = (k : ℚ) := by rw [←cast,flat]
  rcases range v with down|same|up
  · have step : (level P r v : ℚ) = (k : ℚ)+1 := by unfold initial at down; linarith
    have vk : level P r v = k+1 := by exact_mod_cast step
    have vB : v ≠ b := fun eq => by simp [eq,mv.start.black] at white
    left
    apply Classical.byContradiction
    intro vY
    have h0 : h v = initial P r v := by simpa [vB,vY] using values v vk
    rcases ray.range P r v with fv|fv <;>
      simp only [H,Branch222.combine,h0,add_sub_cancel_right,fv,Branch411.initial,vk] at vf <;>
      push_cast at vf <;> linarith
  · have vk : level P r v = k := by
      exact_mod_cast (show (level P r v : ℚ) = k from same.symm.trans vf)
    by_cases witness : ∃ q : Face G, v ∈ q.val ∧
        height P r (corner q) ≤ 6*k ∧ d q ≠ d r
    · exact .inr ⟨vk,witness⟩
    exfalso
    have ear : v ∈ Branch411.ordinaryEars P r d k := by
      unfold Branch411.ordinaryEars
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨by simp,pure,vk.le,white⟩,?_⟩
      intro a va
      apply lt_of_not_ge
      intro hLow
      have clash : d a ≠ d r := by
        have hFar := pure a va
        cases e : d r <;> simp [e] at hFar ⊢ <;> exact hFar
      exact witness ⟨a,va,hLow,clash⟩
    have raise := mixed_integer_previous_band_ordinary_ear_raised P r sq saddle frac mv
      ray uRegular before sBand strict split ear
    have hf : h v = initial P r v := rep.aLow v (by omega)
    simp only [H,Branch222.combine,hf,add_sub_cancel_right,raise,initial,vk] at vf
    linarith
  · exfalso
    have vk : level P r v+1 = k := by
      have q : (level P r v : ℚ)+1 = (k : ℚ) := by unfold initial at up; linarith
      exact_mod_cast q
    have hf := rep.aLow v (show level P r v < height P r (corner s)/6 by omega)
    have raised : f v ≠ initial P r v := by
      simp only [H,Branch222.combine,hf,add_sub_cancel_right] at up
      intro same
      linarith
    rcases ray.band P r (level P r v) with fixed|⟨a,g,j,l,fan,arrival,jk,lk,val⟩
    · exact (raised (fixed v rfl)).elim
    have vj : v ≠ j := fun e => by simp [e,fan.1] at white
    have vl : v = l := Classical.byContradiction (fun ne =>
      raised (by simpa [vj,ne,Branch411.initial,initial] using val v rfl))
    have oldBlackRoot (a' : Face G) (ja : j ∈ a'.val) : d a' = d r := by
      obtain ⟨e,ea,ea'⟩ := common_edge_at_vertex (List.mem_toFinset.mp a.property)
        (List.mem_toFinset.mp a'.property) fan.2.1 ja
      have ej : e ≠ j := by
        intro eq
        have adj := touch_adj (List.mem_toFinset.mp a.property) ea
        rw [eq] at adj
        exact (G.simple j).2 adj
      have el : e ≠ l := fun eq => arrival.leftOld (eq ▸ (touch_ends ea).2)
      have lv := Branch411.arrival_levels P r fan arrival
      have eLevel : level P r e = level P r v := by
        have step := lv.2.2.1 e (touch_adj (List.mem_toFinset.mp a.property) ea) el
        omega
      have ef := val e eLevel
      have eh := rep.aLow e (show level P r e < height P r (corner s)/6 by omega)
      have lowE : H e < (k : ℚ) := by
        have lvq : (level P r e : ℚ)+1 = (k : ℚ) := by
          exact_mod_cast (show level P r e+1 = k by omega)
        simp only [H,Branch222.combine,eh,add_sub_cancel_right,ef,ej,el,
          if_false,false_or,sub_zero,add_zero,Branch411.initial]
        linarith
      exact belowRoot e lowE a' (touch_ends ea').2
    obtain ⟨g',_,_,jg',lg',_,_⟩ := edge_faces arrival.across
    have clash := (oldBlackRoot g' jg').symm.trans (pure g' (vl.symm ▸ lg'))
    cases e : d r <;> simp [e] at clash

/-- With all old low corners on the root shore, the first integer gate
admits only one strict plateau white and cannot be crossed by a balanced
omission. -/
theorem mixed_first_gate_requires_low_corner
    {s t u : Face G} {b y w x : Fin n} {f h z F : Fin n → ℚ}
    (rep : MixedRepairs P r s u f h z)
    (c : Face G → ZMod 3) (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e))
    (sq : r.val.length = 4) (saddle : 2 ≤ arity P r s)
    (frac : Critical P r (center w)) (uRegular : arity P r u ≤ 1)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun v => !R v))
    (anchor : level P r x = height P r (corner u)/6)
    (xu : x ∈ u.val) (xs : x ∉ s.val)
    (join : F = anchorPotential P (Branch222.combine (initial P r) f
      (Branch222.combine (initial P r) h z)) x)
    (full : ∀ e, atVertex x e → load P F e = 1)
    (occ : ∀ q, 0 < occupancyQ P F q)
    (mv : Inward P r s t b y) {k : ℕ} (pos : 0 < k) (below : k < level P r x)
    (bk : level P r b = k+1)
    (values : ∀ v, level P r v = k+1 →
      h v = initial P r v - (if v = b then 1 else 0) - (if v = y then 1 else 0))
    {d : Face G → Bool} (cut : MixedLevelCut F d (k : ℚ))
    (strict : Strict d (d t) y) (split : d s ≠ d t)
    (yes : ∃ g, d g = true) (no : ∃ g, d g = false)
    (zero : charge P d (!d r) = 0) :
    ∃ q : Face G, height P r (corner q) ≤ 6*k ∧ d q ≠ d r := by
  classical
  by_contra! low
  obtain ⟨p,cast,bd,_,ge,faces,plateau⟩ :=
    mixed_first_gate_high_data P r rep c proper sq saddle frac uRegular anchor xu xs join full
      occ mv pos below bk values cut strict split
  let R := highPart p d (!d r) k
  have whiteAt (v : Fin n) (vW : v ∈ plateauWhites P p d (!d r) k) : v = y := by
    rcases plateau v vW with eq|⟨_,q,_,qh,qs⟩
    · exact eq
    · exact (qs (low q qh)).elim
  have count : (plateauWhites P p d (!d r) k).card ≤ 1 := by
    have sub : plateauWhites P p d (!d r) k ⊆ {y} := fun v hv =>
      Finset.mem_singleton.mpr (whiteAt v hv)
    simpa using Finset.card_le_card sub
  have width := plateau_charge_bound P p (inward_nat_mono P cast rep.sourceInteger) bd ge
  rw [zero] at width
  obtain ⟨large,outside,lo⟩ := Branch222.high_shores P r sq yes no zero faces
  change (boundaryLength (G := G) R : ℤ) ≤ _ at width
  change 3 ≤ boundaryLength (G := G) R at lo
  have three : boundaryLength (G := G) R = 3 := by omega
  exact noThree ⟨R,three,large,outside⟩

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.mixed_first_gate_requires_low_corner

#print axioms HeZhang.FacialMap.Sphere.Branch330.mixed_first_gate_high_data
