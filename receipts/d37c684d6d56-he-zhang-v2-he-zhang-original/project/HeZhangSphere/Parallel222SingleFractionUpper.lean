import HeZhangSphere.Branch222CommonUpper
import HeZhangSphere.Branch330FractionalBondsShrink
import HeZhangSphere.Branch330ThirdSplit

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600 Branch330
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- A per-band history determines a binary potential even when other
inward strands are discarded. -/
theorem inward_history_binary {f : Fin n → ℚ} (bands : InwardBands P r f) : Binary P f := by
  classical
  have oriented (x y : Fin n) (xy : y ∈ G.neighbors x) (black : P.part x = false) :
      f x - f y = 0 ∨ f x - f y = 1 := by
    have white : P.part y = true := by simp [P.cross _ _ xy,black]
    have xy' := G.symmetric _ _ xy
    have sameBand (eq : level P r x = level P r y) :
        f x - f y = 0 ∨ f x - f y = 1 := by
      rcases bands (level P r x) with unchanged|⟨q,p,b,w,mv,lb,lw,values⟩
      · left; rw [unchanged x rfl,unchanged y eq.symm,initial,initial,eq,sub_self]
      have xb : x ≠ w := fun h => by simp [h,mv.white] at black
      have yb : y ≠ b := fun h => by simp [h,mv.start.black] at white
      rw [values x rfl,values y eq.symm,initial,initial,eq,if_neg xb,if_neg yb]
      by_cases ex : x = b
      · subst x
        have ey : y = w := Classical.byContradiction (fun ne => by have := mv.blackLegs y xy ne; omega)
        simp [ey,xb,yb]
      · by_cases ey : y = w <;> simp [ex,ey]
    have nextBand (step : level P r x = level P r y + 1) :
        f x - f y = 0 ∨ f x - f y = 1 := by
      have fy : f y = initial P r y := by
        rcases bands (level P r y) with unchanged|⟨q,p,b,w,mv,lb,lw,values⟩
        · exact unchanged y rfl
        have yb : y ≠ b := fun h => by simp [h,mv.start.black] at white
        have yw : y ≠ w := by
          rintro rfl
          by_cases xb : x = b
          · rw [xb,mv.flat] at step
            omega
          · have := mv.whiteLegs x xy' xb; omega
        simpa [yb,yw] using values y rfl
      rw [fy]
      rcases bands.range P r x with fixed|lowered
      · right; rw [fixed,initial,initial,step,Nat.cast_add,Nat.cast_one]; ring
      · left; rw [lowered,initial,initial,step,Nat.cast_add,Nat.cast_one]; ring
    rcases level_step r xy black with eq|eq
    · exact sameBand (by omega)
    · exact nextBand (by omega)
  intro e
  have a : dst G e ∈ G.neighbors (src G e) := adjacent G e.val
  cases c : P.part (src G e)
  · simpa [load,c] using oriented _ _ a c
  · have c' : P.part (dst G e) = false := by simp [P.cross _ _ a,c]
    simpa [load,c] using oriented _ _ (G.symmetric _ _ a) c'


/-- If the other inward history is flat at all cut endpoints in the next original layer,
every upper missed cut would already be an impossible one-strand six
cut. Changes by that history in any other layer cannot affect this
cut's strictly high region. -/
theorem no_common_upper_of_unchanged_crossing_trace
    (c : Face G → ZMod 3) (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e))
    {i j : Face G} (ij : c i ≠ c j) (ir : c i ≠ c r)
    {f g F : Fin n → ℚ} (fi : InwardBands P r f) (gj : InwardBands P r g)
    (fc : InwardUses P r i f) (gc : InwardUses P r j g)
    {s : Face G → Bool} {k l : ℕ} (stop : EndedRay P r l) (above : l ≤ k)
    (sq : r.val.length = 4) (positive : 0 < k) (unit : ∀ a, occupancyQ P F a = 1)
    (fixedZero : ∀ v, level P r v = 0 → combine (initial P r) f g v = 0)
    (flat : ∀ e : Edge G, s (left G e) ≠ s (right G e) → ∀ v, atVertex v e →
      level P r v = k+1 → g v = initial P r v)
    (cut : ∀ e : Edge G, s (left G e) ≠ s (right G e) →
      combine (initial P r) f g (src G e) = (k : ℚ) ∧
      combine (initial P r) f g (dst G e) = (k : ℚ))
    (transfer : ∀ (q : Face G), s q = !s r → ∀ v ∈ q.val,
      combine (initial P r) f g v = (k : ℚ) → F v = (k : ℚ))
    (zero : charge P s (!s r) = 0) (hi : ∃ a, s a = true) (lo : ∃ a, s a = false)
    (separated : ¬Disk.AdjacentSquares G)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x)) : False := by
  classical
  let H := combine (initial P r) f g

  have fCut : ∀ e : Edge G, s (left G e) ≠ s (right G e) →
      f (src G e) = (k : ℚ) ∧ f (dst G e) = (k : ℚ) := by
    intro e he
    have atK (v : Fin n) (on : atVertex v e) (hv : H v = (k : ℚ)) : f v = (k : ℚ) := by
      rcases gj.range P r v with old|new
      · simpa [H,combine,old] using hv
      have fOld := (PairBands.disjoint P r c proper ij fc gc v).resolve_right (by linarith)
      have eq : (level P r v : ℚ) = (k : ℚ)+1 := by
        simp [H,combine,fOld,new,initial] at hv
        linarith
      have lev : level P r v = k+1 := by exact_mod_cast eq
      exact False.elim (by linarith [flat e he v on lev])
    exact ⟨atK _ (.inl rfl) (cut e he).1,atK _ (.inr rfl) (cut e he).2⟩
  have initZero (v : Fin n) (lv : level P r v = 0) : f v = 0 := by
    rcases fi.range P r v with keep|changed
    · simpa [initial,lv] using keep
    have gOld := (PairBands.disjoint P r c proper ij fc gc v).resolve_left (by linarith)
    simpa [combine,gOld] using fixedZero v lv
  have bin := inward_history_binary P r fi
  obtain ⟨p,cast,div,ub,flatBound⟩ := fi.width P r bin initZero fCut zero
  let R := highPart p s (!s r) k
  have bands : PairBands P r i j H := ⟨f,g,rfl,fi,gj,fc,gc⟩
  have side (z : Face G) : s z = !s r ↔ ∃ v ∈ z.val, R v = true := by
    refine ⟨fun opp => ?_,fun ⟨v,vz,rv⟩ => (of_decide_eq_true rv).2 z vz⟩
    by_contra missing
    have bd : BoundaryAt s p k := fun e he =>
      ⟨by exact_mod_cast ((cast _).trans (fCut e he).1),by exact_mod_cast ((cast _).trans (fCut e he).2)⟩
    have all (v : Fin n) (vz : v ∈ z.val) : H v = (k : ℚ) := by
      have le : p v ≤ k := le_of_not_gt (fun lt =>
        missing ⟨v,vz,decide_eq_true ⟨lt,opp ▸ strict_off_level bd lt.ne' vz⟩⟩)
      have fLe : f v ≤ (k : ℚ) := by rw [←cast]; exact_mod_cast le
      apply le_antisymm
      · rcases gj.range P r v with h|h <;> simp [H,combine,h] <;> linarith
      · apply le_of_not_gt
        intro lt
        have h := (bands.low_shore P r c proper ij cut lt z vz).symm.trans opp
        cases q : s r <;> simp [q] at h
    have h := flat_occupancy P z F k (fun v vz => transfer z opp v vz (all v vz))
    rw [unit] at h
    norm_num at h
  obtain ⟨big,other,lb⟩ := high_shores P r sq hi lo zero side
  have notThree : boundaryLength (G := G) R ≠ 3 := fun eq => noThree ⟨R,eq,big,other⟩
  have ears := stop.ordinary_ear_count_at_or_above P r sq s above
  obtain ⟨m,dvd⟩ := div
  change boundaryLength (G := G) R = 3*m at dvd
  have six : boundaryLength (G := G) R = 6 := by
    change boundaryLength (G := G) R ≤ 3*((Branch411.ordinaryEars P r s k).card+1) at ub
    omega
  rcases fi (k+1) with clean|⟨a,d,b,w,mv,lb,lw,values⟩
  · have small := flatBound clean
    change boundaryLength (G := G) R ≤ 3*(Branch411.ordinaryEars P r s k).card at small
    omega
  have moved : f b ≠ initial P r b := by
    have bw : b ≠ w := unequal G (dartOf G mv.across)
    rw [values b lb]
    simp [bw]
  obtain ⟨u,t,x,y,mv',col,which⟩ := fc c proper b moved
  have ca : c a = c i := (inward_color_unique P r c proper mv mv' (.inl rfl) which).trans col
  exact no_six_inward_of_separation P r fi bin cast fCut zero six sq positive stop above
    mv lb values c proper (fun eq => ir (ca.symm.trans eq)) separated noThree

/-- An upper missed cut needs both inward histories to be active in
the next original band. The two moves have distinct start colours. -/
theorem common_upper_requires_two_moves
    (c : Face G → ZMod 3) (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e))
    {i j : Face G} (ij : c i ≠ c j) (ir : c i ≠ c r) (jr : c j ≠ c r)
    {H F : Fin n → ℚ} (bands : PairBands P r i j H)
    {s : Face G → Bool} {k l : ℕ} (stop : EndedRay P r l) (above : l ≤ k)
    (sq : r.val.length = 4) (positive : 0 < k) (unit : ∀ a, occupancyQ P F a = 1)
    (fixedZero : ∀ v, level P r v = 0 → H v = 0)
    (cut : ∀ e : Edge G, s (left G e) ≠ s (right G e) → H (src G e) = (k : ℚ) ∧ H (dst G e) = (k : ℚ))
    (transfer : ∀ (q : Face G), s q = !s r → ∀ v ∈ q.val, H v = (k : ℚ) → F v = (k : ℚ))
    (zero : charge P s (!s r) = 0) (hi : ∃ a, s a = true) (lo : ∃ a, s a = false)
    (separated : ¬Disk.AdjacentSquares G)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x)) :
    ∃ (a₁ d₁ a₂ d₂ : Face G) (b₁ w₁ b₂ w₂ : Fin n),
      Inward P r a₁ d₁ b₁ w₁ ∧ Inward P r a₂ d₂ b₂ w₂ ∧
      c a₁ = c i ∧ c a₂ = c j ∧ level P r b₁ = k+1 ∧ level P r b₂ = k+1 ∧
      H w₁ = (k : ℚ) ∧ H w₂ = (k : ℚ) ∧ w₁ ≠ w₂ ∧
      (∃ e : Edge G, s (left G e) ≠ s (right G e) ∧ (atVertex b₁ e ∨ atVertex w₁ e)) ∧
      (∃ e : Edge G, s (left G e) ≠ s (right G e) ∧ (atVertex b₂ e ∨ atVertex w₂ e)) := by
  classical
  obtain ⟨f,g,rfl,fi,gj,fc,gc⟩ := bands.components
  have swap : combine (initial P r) g f = combine (initial P r) f g := by
    funext v
    simp [combine,add_comm]
  have history {a d : Face G} {b w : Fin n} {f : Fin n → ℚ} {z : Face G}
      (uses : InwardUses P r z f) (mv : Inward P r a d b w)
      (hb : f b = initial P r b-1) : c a = c z := by
    have moved : f b ≠ initial P r b := by linarith
    obtain ⟨_,_,_,_,used,color,which⟩ := uses c proper b moved
    exact (inward_color_unique P r c proper mv used (.inl rfl) which).trans color
  have hitF : ∃ (e : Edge G) (v : Fin n), s (left G e) ≠ s (right G e) ∧
      atVertex v e ∧ level P r v = k+1 ∧ f v ≠ initial P r v := by
    by_contra! flat
    exact no_common_upper_of_unchanged_crossing_trace P r c proper ij.symm jr gj fi gc fc stop above sq positive unit
      (by rwa [swap]) (fun e he v on lv => flat e v he on lv) (by rwa [swap]) (by rwa [swap])
      zero hi lo separated noThree
  have hitG : ∃ (e : Edge G) (v : Fin n), s (left G e) ≠ s (right G e) ∧
      atVertex v e ∧ level P r v = k+1 ∧ g v ≠ initial P r v := by
    by_contra! flat
    exact no_common_upper_of_unchanged_crossing_trace P r c proper ij ir fi gj fc gc stop above sq positive unit
      fixedZero (fun e he v on lv => flat e v he on lv) cut transfer zero hi lo separated noThree
  obtain ⟨e₁,v₁,h₁,on₁,lev₁,new₁⟩ := hitF
  obtain ⟨e₂,v₂,h₂,on₂,lev₂,new₂⟩ := hitG
  rcases fi (k+1) with oldF|⟨a₁,d₁,b₁,w₁,mv₁,lb₁,lw₁,vF⟩
  · exact False.elim (new₁ (oldF v₁ lev₁))
  rcases gj (k+1) with oldG|⟨a₂,d₂,b₂,w₂,mv₂,lb₂,lw₂,vG⟩
  · exact False.elim (new₂ (oldG v₂ lev₂))
  have bw₁ : b₁ ≠ w₁ := unequal G (dartOf G mv₁.across)
  have bw₂ : b₂ ≠ w₂ := unequal G (dartOf G mv₂.across)
  have fW : f w₁ = initial P r w₁-1 := by simpa [bw₁.symm] using vF w₁ lw₁
  have gW : g w₂ = initial P r w₂-1 := by simpa [bw₂.symm] using vG w₂ lw₂
  have gOld := (PairBands.disjoint P r c proper ij fc gc w₁).resolve_left (by linarith)
  have fOld := (PairBands.disjoint P r c proper ij fc gc w₂).resolve_right (by linarith)
  refine ⟨a₁,d₁,a₂,d₂,b₁,w₁,b₂,w₂,mv₁,mv₂,history fc mv₁ (by simpa [bw₁] using vF b₁ lb₁),
    history gc mv₂ (by simpa [bw₂] using vG b₂ lb₂),lb₁,lb₂,?_,?_,?_,?_,?_⟩
  · simp [combine,fW,gOld,initial,lw₁]
  · simp [combine,fOld,gW,initial,lw₂]
  · intro h
    subst w₂
    linarith
  · refine ⟨e₁,h₁,?_⟩
    by_cases vb : v₁ = b₁
    · exact .inl (vb ▸ on₁)
    by_cases vw : v₁ = w₁
    · exact .inr (vw ▸ on₁)
    exact False.elim (new₁ (by simpa [vb,vw] using vF v₁ lev₁))
  · refine ⟨e₂,h₂,?_⟩
    by_cases vb : v₂ = b₂
    · exact .inl (vb ▸ on₂)
    by_cases vw : v₂ = w₂
    · exact .inr (vw ▸ on₂)
    exact False.elim (new₂ (by simpa [vb,vw] using vG v₂ lev₂))

private theorem stepVia {D : Site G → Prop} {x y : Site G} (step : Spoke x y)
    (xD : D x) (yD : D y) : Via D x y :=
  ⟨xD,Relation.ReflTransGen.single ⟨step,xD,yD⟩⟩

private theorem transVia {D : Site G → Prop} {x y z : Site G} (a : Via D x y)
    (b : Via D y z) : Via D x z := ⟨a.1,a.2.trans b.2⟩

/-- The two integer endpoints of the one-third splice belong to
different strict regions above the actual saddle center. -/
theorem third_integer_peaks_split {u : Face G} {b x y : Fin n}
    (h : Third P r u b) (tx : Touch u.val b x) (ty : Touch u.val b y) (xy : x ≠ y)
    {i j p t : Face G} (xi : x ∈ i.val) (yj : y ∈ j.val)
    (hi : height P r (corner i) = height P r (corner u)+6)
    (hj : height P r (corner j) = height P r (corner u)+6)
    (a : Strand P r i (corner p)) (d : Strand P r j (corner t)) :
    ¬Via (fun z => height P r (center b) < height P r z) (corner p) (corner t) := by
  intro via
  obtain ⟨bh,xh⟩ := third_side_high P r h tx
  have yh := (third_side_high P r h ty).2
  apply third_split P r h tx ty xy
  have A := transVia (stepVia (D := fun z => height P r (center b) < height P r z)
    (.back xi) (by omega) (by omega))
    (strand_above P r a (H := height P r (center b)) (by omega))
  have B := transVia (stepVia (D := fun z => height P r (center b) < height P r z)
    (.back yj) (by omega) (by omega))
    (strand_above P r d (H := height P r (center b)) (by omega))
  exact transVia (transVia A via) (via_symm B)

/-- The two integer endpoints of the two-thirds splice belong to
different strict regions above the actual saddle center. -/
theorem two_thirds_integer_peaks_split {u t : Face G} {b w : Fin n}
    (h : TwoThirds P r u b w t) {i j p q : Face G}
    (ij : i ≠ j) (bi : b ∈ i.val) (wi : w ∈ i.val) (bj : b ∈ j.val) (wj : w ∈ j.val)
    (a : Strand P r i (corner p)) (d : Strand P r j (corner q)) :
    ¬Via (fun z => height P r (center w) < height P r z) (corner p) (corner q) := by
  intro via
  obtain ⟨_,k,_,pk,wh⟩ := two_thirds_trace P r h
  have riseI := h.fan.2.2 i bi (fun e => h.outside (e ▸ wi))
  have riseJ := h.fan.2.2 j bj (fun e => h.outside (e ▸ wj))
  have path := transVia (transVia (strand_above P r a (H := height P r (center w)) (by omega)) via)
    (via_symm (strand_above P r d (H := height P r (center w)) (by omega)))
  have split := two_thirds_split P r h
  dsimp only at split
  rcases two_thirds_sides P r h ij bi wi bj wj with ⟨left,right⟩|⟨left,right⟩
  · exact split (by rwa [left,right])
  · exact split (by rw [left,right]; exact via_symm path)

/-- No upper missed bond can contact both inward strands: its connected
nonroot shore would join their two integer peaks above the saddle. -/
theorem no_common_upper_of_separated_peaks
    (c : Face G → ZMod 3) (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e))
    {i j p t : Face G} (ij : c i ≠ c j) (ir : c i ≠ c r) (jr : c j ≠ c r)
    (uniqueI : ∀ q, arity P r q = 0 → c q = c i → q = p)
    (uniqueJ : ∀ q, arity P r q = 0 → c q = c j → q = t)
    (noCenter : ∀ v, ¬CenterPeak P r v)
    {H F : Fin n → ℚ} (bands : PairBands P r i j H)
    {s : Face G → Bool} {k l threshold : ℕ} (stop : EndedRay P r l) (above : l ≤ k)
    (belowK : threshold < 6*k+4)
    (split : ¬Via (fun z => threshold < height P r z) (corner p) (corner t))
    (sq : r.val.length = 4) (positive : 0 < k) (unit : ∀ a, occupancyQ P F a = 1)
    (fixedZero : ∀ v, level P r v = 0 → H v = 0)
    (cut : ∀ e : Edge G, s (left G e) ≠ s (right G e) → H (src G e) = (k : ℚ) ∧ H (dst G e) = (k : ℚ))
    (transfer : ∀ (q : Face G), s q = !s r → ∀ v ∈ q.val, H v = (k : ℚ) → F v = (k : ℚ))
    (zero : charge P s (!s r) = 0) (hi : ∃ a, s a = true) (lo : ∃ a, s a = false)
    (connected : ConnectedSide (fun q => s q = !s r))
    (separated : ¬Disk.AdjacentSquares G)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x)) : False := by
  classical
  obtain ⟨a₁,d₁,a₂,d₂,b₁,w₁,b₂,w₂,mv₁,mv₂,ca₁,ca₂,lb₁,lb₂,_,_,_,contact₁,contact₂⟩ :=
    common_upper_requires_two_moves P r c proper ij ir jr bands stop above sq positive unit fixedZero cut transfer zero hi lo separated noThree
  let D (z : Site G) := threshold < height P r z
  have nonrootHeight {q : Face G} (opp : s q = !s r) :
      6*(k+1) ≤ height P r (corner q) := by
    have qr : q ≠ r := by
      intro eq
      rw [eq] at opp
      cases hs : s r <;> simp [hs] at opp
    have mod := height_mod P r (corner q)
    simp only [phase] at mod
    apply le_of_not_gt
    intro small
    obtain ⟨v,vq,vl⟩ := lower_incident_center P r qr
    have vk : (level P r v : ℚ) < k := by
      exact_mod_cast (show level P r v < k by unfold level; omega)
    have low : H v < (k : ℚ) := by
      rcases bands.range P r c proper ij v with same|less <;> unfold initial at * <;> linarith
    have eq := (bands.low_shore P r c proper ij cut low q vq).symm.trans opp
    cases hs : s r <;> simp [hs] at eq
  have rimWhiteHigh {q : Face G} (opp : s q = !s r) {v} (vq : v ∈ q.val)
      (white : P.part v = true) : D (center v) := by
    have hh := nonrootHeight opp
    have rad := height_of_radius P r vq
    simp [phase,white] at rad
    dsimp [D]
    omega
  have faceHigh {q : Face G} (opp : s q = !s r) : D (corner q) := by
    have := nonrootHeight opp
    dsimp [D]
    omega
  have shoreVia {x y : Face G} (path : HeZhang.FacialMap.Sphere.Inside (fun q => s q = !s r) x y) :
      Via D (corner x) (corner y) := by
    induction path with
    | nil hx => exact ⟨faceHigh hx,.refl⟩
    | snoc prev adj mem ih =>
      obtain ⟨d,rfl,rfl⟩ := adj
      have vx := dart_ends ((faceOf_eq G).mp (rfl : faceOf G d = faceOf G d))
      have vy := dart_ends ((faceOf_eq G).mp (rfl : faceOf G (reverseDart G d) =
        faceOf G (reverseDart G d)))
      change d.val.2 ∈ _ ∧ d.val.1 ∈ _ at vy
      have across := P.cross _ _ (adjacent G d)
      change P.part d.val.2 = !P.part d.val.1 at across
      have bridge {z} (zx : z ∈ (faceOf G d).val)
          (zy : z ∈ (faceOf G (reverseDart G d)).val) (white : P.part z = true) :
          Via D (corner (faceOf G d)) (corner (faceOf G (reverseDart G d))) :=
        transVia (stepVia (.out zx) (faceHigh prev.last) (rimWhiteHigh prev.last zx white))
          (stepVia (.back zy) (rimWhiteHigh prev.last zx white) (faceHigh mem))
      cases col : P.part d.val.1
      · exact transVia ih (bridge vx.2 vy.1 (by simp [across,col]))
      · exact transVia ih (bridge vx.1 vy.2 col)
  have connect {a d : Face G} {b w : Fin n} (mv : Inward P r a d b w) (lb : level P r b = k+1)
      (contact : ∃ e : Edge G, s (left G e) ≠ s (right G e) ∧ (atVertex b e ∨ atVertex w e)) :
      ∃ q : Face G, s q = !s r ∧ Via D (corner a) (corner q) := by
    obtain ⟨e,diff,hit⟩ := contact
    obtain ⟨q,side,qs⟩ : ∃ q : Face G, q ∈ sides e ∧ s q = !s r := by
      by_cases hq : s (left G e) = !s r
      · exact ⟨left G e,by simp [sides],hq⟩
      refine ⟨right G e,by simp [sides],?_⟩
      exact (by decide : ∀ a b c : Bool, a ≠ b → a ≠ !c → b = !c) _ _ _ diff hq
    have ah : height P r (corner a) = 6*(k+1) := by
      have mod := height_mod P r (corner a)
      have hh := (mv.band P r).1
      simp only [phase] at mod
      omega
    have ha : D (corner a) := by dsimp [D]; omega
    have hb : D (center b) := ha.trans mv.start.high
    obtain ⟨sMem,tMem⟩ := side_contains side
    have on {v} (vf : atVertex v e) : v ∈ q.val := vf.elim (· ▸ sMem) (· ▸ tMem)
    refine ⟨q,qs,?_⟩
    rcases hit with bHit|wHit
    · exact transVia (stepVia (.out mv.start.onFace) ha hb) (stepVia (.back (on bHit)) hb (faceHigh qs))
    · have hw := rimWhiteHigh qs (on wHit) mv.white
      exact transVia (stepVia (.out mv.start.onFace) ha hb)
        (transVia (stepVia (.across mv.across) hb hw) (stepVia (.back (on wHit)) hw (faceHigh qs)))
  have riseTo {a : Face G} {b : Fin n} (wedge : HighWedge P r a b) {m g : Face G} (color : c a = c m)
      (uniq : ∀ q, arity P r q = 0 → c q = c m → q = g)
      (high : D (corner a)) : Via D (corner a) (corner g) := by
    obtain ⟨z,path⟩ := wedge_strand P r wedge
    cases z with
    | corner q =>
      obtain ⟨h,zero⟩ := path.endpoint P r c proper
      have eq := uniq q zero (h.trans color)
      exact eq ▸ strand_above P r path high
    | center v => exact False.elim (noCenter v (path.endpoint P r c proper))
  obtain ⟨u,us,U⟩ := connect mv₁ lb₁ contact₁
  obtain ⟨v,vs,V⟩ := connect mv₂ lb₂ contact₂
  have A := riseTo mv₁.start ca₁ uniqueI U.1
  have B := riseTo mv₂.start ca₂ uniqueJ V.1
  exact split (transVia (transVia (via_symm A) U)
    (transVia (shoreVia (connected u us v vs)) (transVia (via_symm V) B)))

/-- A face class with exactly one zero slot has at most one arity-zero
actual face. The lemma needs only membership and the slot count. -/
theorem unique_arity_zero_of_slots_one {X : List (List (Fin n))}
    (one : slots P r 0 X = 1) {p q : Face G} (hp : p.val ∈ X) (hq : q.val ∈ X)
    (zp : arity P r p = 0) (zq : arity P r q = 0) : p = q := by
  classical
  let test := fun f => faceArity P r f == 0
  have unique {α : Type} (test : α → Bool) (L : List α) :
      L.countP test ≤ 1 → ∀ x ∈ L, ∀ y ∈ L, test x = true → test y = true → x = y := by
    induction L with
    | nil => simp
    | cons a rest ih =>
      intro bound x hx y hy tx ty
      rw [List.countP_cons] at bound
      rcases List.mem_cons.mp hx with ea|hx <;> rcases List.mem_cons.mp hy with eb|hy
      · exact ea.trans eb.symm
      · have ta : test a = true := ea ▸ tx
        have pos : 0 < rest.countP test := List.countP_pos_iff.mpr ⟨y,hy,ty⟩
        have bound' : rest.countP test + 1 ≤ 1 := by simpa only [if_pos ta] using bound
        omega
      · have ta : test a = true := eb ▸ ty
        have pos : 0 < rest.countP test := List.countP_pos_iff.mpr ⟨x,hx,tx⟩
        have bound' : rest.countP test + 1 ≤ 1 := by simpa only [if_pos ta] using bound
        omega
      · exact ih (by split at bound <;> omega) x hx y hy tx ty
  have tp : test p.val = true := by simp [test,faceArity,List.mem_toFinset.mp p.property,zp]
  have tq : test q.val = true := by simp [test,faceArity,List.mem_toFinset.mp q.property,zq]
  have bound : X.countP test ≤ 1 := by
    change slots P r 0 X ≤ 1
    omega
  exact Subtype.ext (unique test X bound _ hp _ hq tp tq)

private theorem classColor_B_of_eq {A B : List (List (Fin n))}
    {q p : Face G} (pb : p.val ∈ B) (pa : p.val ∉ A)
    (eq : classColor A B q = classColor A B p) : q.val ∈ B := by
  by_contra h
  by_cases a : q.val ∈ A
  · have bad : (0 : ZMod 3) = 1 := by simpa [classColor,a,pb,pa] using eq
    exact (by decide : (0 : ZMod 3) ≠ 1) bad
  · have bad : (2 : ZMod 3) = 1 := by simpa [classColor,a,h,pb,pa] using eq
    exact (by decide : (2 : ZMod 3) ≠ 1) bad

/-- In the balanced quota with no integer saddles, every actual
properly canonically colored arity-zero face of a given color is unique. -/
theorem unique_arity_zero_of_classColor
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {p q : Face G} (colors : classColor A B p = classColor A B q)
    (ap : arity P r p = 0) (aq : arity P r q = 0) : p = q := by
  obtain ⟨slotA,slotB,slotC,_,_⟩ := no_integer_saddle_profile P r part ac bc cc qa qb qc ra sq none
  obtain ⟨abnd,_,sep⟩ := List.pairwise_append.mp (part.nodup_iff.mpr (faces_nodup G))
  have noAB {l} (a : l ∈ A) (b : l ∈ B) := (List.pairwise_append.mp abnd).2.2 _ a _ b rfl
  have noC {l} (ab : l ∈ A ++ B) (c : l ∈ C) := sep _ ab _ c rfl
  have actual (g : Face G) : g.val ∈ A ∨ g.val ∈ B ∨ g.val ∈ C := by
    have mem := part.mem_iff.mpr (List.mem_toFinset.mp g.property)
    simpa [List.mem_append,or_assoc] using mem
  rcases actual p with pa|pb|pc
  · have qA : q.val ∈ A := by
      by_contra noA
      by_cases yesB : q.val ∈ B
      · have bad : (0 : ZMod 3) = 1 := by simpa [classColor,pa,noA,yesB] using colors
        exact (by decide : (0 : ZMod 3) ≠ 1) bad
      · have bad : (0 : ZMod 3) = 2 := by simpa [classColor,pa,noA,yesB] using colors
        exact (by decide : (0 : ZMod 3) ≠ 2) bad
    exact unique_arity_zero_of_slots_one P r slotA pa qA ap aq
  · have nA : p.val ∉ A := fun ha => noAB ha pb
    have qB := classColor_B_of_eq pb nA colors.symm
    exact unique_arity_zero_of_slots_one P r slotB pb qB ap aq
  · have nA : p.val ∉ A := fun ha => noC (List.mem_append_left _ ha) pc
    have nB : p.val ∉ B := fun hb => noC (List.mem_append_right _ hb) pc
    have qA : q.val ∉ A := by
      intro yesA
      have bad : (2 : ZMod 3) = 0 := by simpa [classColor,nA,nB,yesA] using colors
      exact (by decide : (2 : ZMod 3) ≠ 0) bad
    have qB : q.val ∉ B := by
      intro yesB
      have bad : (2 : ZMod 3) = 1 := by simpa [classColor,nA,nB,qA,yesB] using colors
      exact (by decide : (2 : ZMod 3) ≠ 1) bad
    exact unique_arity_zero_of_slots_one P r slotC pc ((actual q).resolve_left qA |>.resolve_left qB) ap aq

#print axioms inward_history_binary
#print axioms no_common_upper_of_unchanged_crossing_trace
#print axioms common_upper_requires_two_moves
#print axioms third_integer_peaks_split
#print axioms two_thirds_integer_peaks_split
#print axioms no_common_upper_of_separated_peaks
#print axioms unique_arity_zero_of_slots_one
#print axioms unique_arity_zero_of_classColor
end HeZhang.FacialMap.Sphere.Branch222
