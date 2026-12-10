import HeZhangSphere.Parallel222SingleFractionUpper
import HeZhangSphere.Branch222ThirdPort
import HeZhangSphere.Sprint222CommonHighTransport

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch330 Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem strand_to_corner (c : Face G → ZMod 3)
    (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e))
    (noCenter : ∀ v, ¬CenterPeak P r v) {a : Face G} {z : Site G}
    (path : Strand P r a z) :
    ∃ p : Face G, Strand P r a (corner p) ∧ c p = c a ∧ arity P r p = 0 := by
  cases z with
  | corner p => exact ⟨p,path,path.endpoint P r c proper⟩
  | center v => exact (noCenter v (path.endpoint P r c proper)).elim

/-- The actual junction separates two integer peaks of the nonroot colors
when there is no fractional peak. The statement uses any proper coloring. -/
theorem common_residue_separated_integer_peaks (c : Face G → ZMod 3)
    (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e))
    (noCenter : ∀ v, ¬CenterPeak P r v) {u : Face G} {v : Fin n}
    (residue : Third P r u v ∨ ∃ (b : Fin n) (q : Face G), TwoThirds P r u b v q) :
    ∃ p t : Face G, c p ≠ c t ∧ c p ≠ c r ∧ c t ≠ c r ∧
      arity P r p = 0 ∧ arity P r t = 0 ∧
      height P r (center v) ≤ 6*(height P r (corner u)/6+2) ∧
      ¬Via (fun z => height P r (center v) < height P r z) (corner p) (corner t) := by
  rcases residue with h|⟨b,q,h⟩
  · obtain ⟨L⟩ := link_exists (G := G) v
    obtain ⟨k,rfl⟩ := L.corners u h.incident
    obtain ⟨a,d,ad,ka,kd⟩ :=
      (by decide : ∀ k : Fin 3, ∃ a d, a ≠ d ∧ k ≠ a ∧ k ≠ d) k
    have tx := (L.touches k a).mpr ka
    have ty := (L.touches k d).mpr kd
    obtain ⟨i,xi,bi,hi,z,az⟩ := (third_entrance P r h tx).resolve_left (noCenter _)
    obtain ⟨j,yj,bj,hj,y,dy⟩ := (third_entrance P r h ty).resolve_left (noCenter _)
    obtain ⟨p,ap,cp,p0⟩ := strand_to_corner P r c proper noCenter az
    obtain ⟨t,dt,ct,t0⟩ := strand_to_corner P r c proper noCenter dy
    have ci := (cp.trans (tip_color L c proper xi bi))
    have cj := (ct.trans (tip_color L c proper yj bj))
    have far {l m : Fin 3} (lm : l ≠ m) : c (L.face l) ≠ c (L.face m) :=
      fun eq => lm (L.faces (around_distinct G c proper (L.incident l) (L.incident m) eq))
    have xy : L.nbr a ≠ L.nbr d := fun e => ad (L.nbrs e)
    have cr := two_high_color P r c proper ((neighbor_on_corner L k a).mpr ka)
      ((neighbor_on_corner L k d).mpr kd) xy
      (by simp [P.cross _ _ (L.adjacent a),h.black])
      (by simp [P.cross _ _ (L.adjacent d),h.black]) (h.rise _ tx) (h.rise _ ty)
    have mod := height_mod P r (corner (L.face k))
    simp only [phase] at mod
    obtain ⟨heightV,_⟩ := third_side_high P r h tx
    exact ⟨p,t,fun e => far ad (ci.symm.trans (e.trans cj)),
      fun e => far ka (cr.trans (e.symm.trans ci)),
      fun e => far kd (cr.trans (e.symm.trans cj)),p0,t0,by omega,
      third_integer_peaks_split P r h tx ty xy xi yj hi hj ap dt⟩
  · obtain ⟨i,j,ij,bi,vi,bj,vj,⟨z,az⟩,⟨y,dy⟩⟩ := two_thirds_strands P r h
    obtain ⟨p,ap,cp,p0⟩ := strand_to_corner P r c proper noCenter az
    obtain ⟨t,dt,ct,t0⟩ := strand_to_corner P r c proper noCenter dy
    have iu : i ≠ u := fun e => h.outside (e ▸ vi)
    have ju : j ≠ u := fun e => h.outside (e ▸ vj)
    have cr := fan_root_color P r c proper h.fan
    have ci : c i ≠ c u := fun e => iu (around_distinct G c proper bi h.fan.2.1 e)
    have cj : c j ≠ c u := fun e => ju (around_distinct G c proper bj h.fan.2.1 e)
    obtain ⟨_,k,_,qh,vh⟩ := two_thirds_trace P r h
    exact ⟨p,t,fun e => ij (around_distinct G c proper bi bj (cp.symm.trans (e.trans ct))),
      fun e => ci (cp.symm.trans (e.trans cr.symm)),
      fun e => cj (ct.symm.trans (e.trans cr.symm)),p0,t0,by omega,
      two_thirds_integer_peaks_split P r h ij bi vi bj vj ap dt⟩

private theorem peaks_exhaust {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {p t : Face G} (pr : p ≠ r) (tr : t ≠ r) (pt : p ≠ t)
    (p0 : arity P r p = 0) (t0 : arity P r t = 0) :
    ∀ g : Face G, arity P r g = 0 → g = r ∨ g = p ∨ g = t := by
  let C₀ := classColor (G := G) A B
  have r0 : arity P r r = 0 := by simp [arity,lows,below,root_height]
  have uniq {g h : Face G} (eq : C₀ g = C₀ h) (g0 : arity P r g = 0) (h0 : arity P r h = 0) :
      g = h := unique_arity_zero_of_classColor P r part ac bc cc qa qb qc ra sq none eq g0 h0
  have rp : C₀ r ≠ C₀ p := fun eq => pr (uniq eq r0 p0).symm
  have rt : C₀ r ≠ C₀ t := fun eq => tr (uniq eq r0 t0).symm
  have pd : C₀ p ≠ C₀ t := fun eq => pt (uniq eq p0 t0)
  intro g g0
  rcases (by decide : ∀ a b d : ZMod 3, a ≠ b → a ≠ d → b ≠ d →
    ∀ x, x = a ∨ x = b ∨ x = d) _ _ _ rp rt pd (C₀ g) with e|e|e
  · exact .inl (uniq e g0 r0)
  · exact .inr (.inl (uniq e g0 p0))
  · exact .inr (.inr (uniq e g0 t0))

private theorem stepVia {D : Site G → Prop} {x y : Site G} (step : Spoke x y)
    (xD : D x) (yD : D y) : Via D x y :=
  ⟨xD,Relation.ReflTransGen.single ⟨step,xD,yD⟩⟩

private theorem transVia {D : Site G → Prop} {x y z : Site G} (a : Via D x y)
    (b : Via D y z) : Via D x z := ⟨a.1,a.2.trans b.2⟩

/-- No upper missed bond can contact both inward strands: its connected
nonroot shore would join their two integer peaks above the saddle. -/
theorem no_common_upper_of_separated_traces
    (c : Face G → ZMod 3) (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e))
    {i j p t : Face G} (ij : c i ≠ c j) (ir : c i ≠ c r) (jr : c j ≠ c r)
    (uniqueI : ∀ q, arity P r q = 0 → c q = c i → q = p)
    (uniqueJ : ∀ q, arity P r q = 0 → c q = c j → q = t)
    {H F : Fin n → ℚ} (bands : PairBands P r i j H)
    {s : Face G → Bool} {k l threshold : ℕ} (stop : EndedRay P r l) (above : l ≤ k)
    (belowK : threshold < 6*k+4)
    (split : ¬Via (fun z => threshold < height P r z) (corner p) (corner t))
    (sq : r.val.length = 4) (positive : 0 < k) (unit : ∀ a, occupancyQ P F a = 1)
    (unitH : ∀ q, 6*(k+1) ≤ height P r (corner q) → occupancyQ P H q = 1)
    (fixedZero : ∀ v, level P r v = 0 → H v = 0)
    (cut : ∀ e : Edge G, s (left G e) ≠ s (right G e) → H (src G e) = (k : ℚ) ∧ H (dst G e) = (k : ℚ))
    (transfer : ∀ (q : Face G), s q = !s r → ∀ v ∈ q.val, H v = (k : ℚ) → F v = (k : ℚ))
    (zero : charge P s (!s r) = 0) (hi : ∃ a, s a = true) (lo : ∃ a, s a = false)
    (connected : ConnectedSide (fun q => s q = !s r))
    (separated : ¬Disk.AdjacentSquares G)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x)) : False := by
  classical
  obtain ⟨a₁,d₁,a₂,d₂,b₁,w₁,b₂,w₂,mv₁,mv₂,ca₁,ca₂,lb₁,lb₂,hw₁,hw₂,_,contact₁,contact₂⟩ :=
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
  have riseTo {a d : Face G} {b w : Fin n} (mv : Inward P r a d b w)
      (lb : level P r b = k+1) (hw : H w = (k : ℚ)) {m g : Face G}
      (color : c a = c m) (uniq : ∀ q, arity P r q = 0 → c q = c m → q = g)
      (high : D (corner a)) : Via D (corner a) (corner g) := by
    have lw := mv.flat.symm.trans lb
    have changed : H w ≠ initial P r w := by simp [hw,initial,lw]
    obtain ⟨q,path⟩ := bands.upper_white_move_reaches_integer_peak P r c proper ij
      unitH (Nat.le_succ k) mv lb changed
    obtain ⟨h,zero⟩ := path.endpoint P r c proper
    exact (uniq q zero (h.trans color)) ▸ strand_above P r path high
  obtain ⟨u,us,U⟩ := connect mv₁ lb₁ contact₁
  obtain ⟨v,vs,V⟩ := connect mv₂ lb₂ contact₂
  have A := riseTo mv₁ lb₁ hw₁ ca₁ uniqueI U.1
  have B := riseTo mv₂ lb₂ hw₂ ca₂ uniqueJ V.1
  exact split (transVia (transVia (via_symm A) U)
    (transVia (shoreVia (connected u us v vs)) (transVia (via_symm V) B)))

/-- A balanced common repair whose two integer peaks lie in separate strict
regions has no missed bond two or more bands above the junction. -/
theorem no_common_upper_bond_of_split_integer_peaks {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    (c : Face G → ZMod 3) (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e))
    {u i j : Face G} {F : Fin n → ℚ} (ij : c i ≠ c j) (ir : c i ≠ c r) (jr : c j ≠ c r)
    (data : CommonBands P r u i j F) (stop : EndedRay P r (height P r (corner u)/6))
    {p t : Face G} (pt : c p ≠ c t) (pr : c p ≠ c r) (tr : c t ≠ c r)
    (p0 : arity P r p = 0) (t0 : arity P r t = 0) {threshold : ℕ}
    (levelBound : threshold ≤ 6*(height P r (corner u)/6+2))
    (split : ¬Via (fun z => threshold < height P r z) (corner p) (corner t))
    {s : Face G → Bool} {k : ℕ} (above : height P r (corner u)/6+2 ≤ k)
    (cut : ∀ e : Edge G, s (left G e) ≠ s (right G e) →
      F (src G e) = (k : ℚ) ∧ F (dst G e) = (k : ℚ))
    (unit : ∀ a, occupancyQ P F a = 1)
    (zero : charge P s (!s r) = 0) (hi : ∃ a, s a = true) (lo : ∃ a, s a = false)
    (connected : ConnectedSide (fun q => s q = !s r)) (separated : ¬Disk.AdjacentSquares G)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x)) : False := by
  have all := peaks_exhaust P r part ac bc cc qa qb qc ra sq none
    (fun e => pr (congrArg c e)) (fun e => tr (congrArg c e)) (fun e => pt (congrArg c e)) p0 t0
  have unique {g a : Face G} (ar : c a ≠ c r) (ga : c g = c a)
      (g0 : arity P r g = 0) : ∀ q, arity P r q = 0 → c q = c a → q = g := by
    intro q q0 qa'
    have qg : c q = c g := qa'.trans ga.symm
    have gr := fun e => ar (ga.symm.trans (congrArg c e))
    rcases all g g0 with e|e|e
    · exact (gr e).elim
    · subst g
      rcases all q q0 with e|e|e
      · exact (pr (qg.symm.trans (congrArg c e))).elim
      · exact e
      · exact (pt (qg.symm.trans (congrArg c e))).elim
    · subst g
      rcases all q q0 with e|e|e
      · exact (tr (qg.symm.trans (congrArg c e))).elim
      · exact (pt ((congrArg c e).symm.trans qg)).elim
      · exact e
  obtain ⟨_,f,H,rep,bands,_,fixed,lower,upper,middle⟩ := data.potentials
  let d := height P r (corner u)/6
  have agree (x : Fin n) : F x = (k : ℚ) ↔ H x = (k : ℚ) := by
    by_cases big : d < level P r x
    · rw [upper x big]
    have e : (d : ℚ)+2 ≤ k := by exact_mod_cast above
    have levelLe : (level P r x : ℚ) ≤ d := by exact_mod_cast le_of_not_gt big
    have hlt : H x < (k : ℚ) := by
      rcases bands.range P r c proper ij x with h|h <;> unfold initial at h <;> linarith
    have flt : F x < (k : ℚ) := by
      rcases eq_or_lt_of_le (le_of_not_gt big) with same|small
      · have h := (middle x same).2
        change F x ≤ (d : ℚ)+1 at h
        linarith
      rw [lower x small]
      rcases rep.range P r x with h|h <;> unfold Branch411.initial at h <;> linarith
    exact ⟨fun h => (flt.ne h).elim,fun h => (hlt.ne h).elim⟩
  have fixedZero (x : Fin n) (hx : level P r x = 0) : H x = 0 := by
    simpa [initial,hx] using fixed x (by omega)
  have hcut (e : Edge G) (he : s (left G e) ≠ s (right G e)) :
      H (src G e) = (k : ℚ) ∧ H (dst G e) = (k : ℚ) :=
    ⟨(agree _).mp (cut e he).1,(agree _).mp (cut e he).2⟩
  have unitH (q : Face G) (qh : 6*(k+1) ≤ height P r (corner q)) : occupancyQ P H q = 1 := by
    rw [←unit q]
    unfold occupancyQ
    congr 1
    apply List.map_congr_left
    intro x xq
    have rad := height_of_radius P r xq
    have gt : d < level P r x := by
      cases co : P.part x <;> simp [phase,co] at rad <;> unfold level <;> omega
    simp [signedValue,upper x gt]
  have colors (a : Face G) (ar : c a ≠ c r) : c p = c a ∨ c t = c a := by
    exact (by decide : ∀ a b d x : ZMod 3, a ≠ b → a ≠ d → b ≠ d → x ≠ d →
      a = x ∨ b = x) _ _ _ _ pt pr tr ar
  rcases colors i ir with pi|ti <;> rcases colors j jr with pj|tj
  · exact ij (pi.symm.trans pj)
  · exact no_common_upper_of_separated_traces P r c proper ij ir jr
      (unique ir pi p0) (unique jr tj t0) bands stop (by omega)
      (by omega) split sq (by omega) unit unitH fixedZero hcut (fun _ _ x _ => (agree x).mpr)
      zero hi lo connected separated noThree
  · exact no_common_upper_of_separated_traces P r c proper ij ir jr
      (unique ir ti t0) (unique jr pj p0) bands stop (by omega)
      (by omega) (fun path => split (via_symm path)) sq (by omega) unit unitH fixedZero hcut (fun _ _ x _ => (agree x).mpr)
      zero hi lo connected separated noThree
  · exact ij (ti.symm.trans tj)

/-- The two-integer common exit provides precisely the residue and split
peak certificates needed to exclude its upper branch. -/
theorem no_common_upper_bond_of_common_residue {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    (c : Face G → ZMod 3) (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e))
    {u i j : Face G} {F : Fin n → ℚ} (ij : c i ≠ c j) (ir : c i ≠ c r) (jr : c j ≠ c r)
    (data : CommonBands P r u i j F) (stop : EndedRay P r (height P r (corner u)/6))
    {v : Fin n}
    (residue : Third P r u v ∨ ∃ (b : Fin n) (q : Face G), TwoThirds P r u b v q)
    (peaks : ∃ p t : Face G, c p ≠ c t ∧ c p ≠ c r ∧ c t ≠ c r ∧
      arity P r p = 0 ∧ arity P r t = 0 ∧
      ¬Via (fun z => height P r (center v) < height P r z) (corner p) (corner t))
    {s : Face G → Bool} {k : ℕ} (above : height P r (corner u)/6+2 ≤ k)
    (cut : ∀ e : Edge G, s (left G e) ≠ s (right G e) →
      F (src G e) = (k : ℚ) ∧ F (dst G e) = (k : ℚ))
    (unit : ∀ a, occupancyQ P F a = 1)
    (zero : charge P s (!s r) = 0) (hi : ∃ a, s a = true) (lo : ∃ a, s a = false)
    (connected : ConnectedSide (fun q => s q = !s r)) (separated : ¬Disk.AdjacentSquares G)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x)) : False := by
  obtain ⟨p,t,pt,pr,tr,p0,t0,split⟩ := peaks
  have threshold : height P r (center v) ≤ 6*(height P r (corner u)/6+2) := by
    have mod := height_mod P r (corner u)
    simp only [phase] at mod
    rcases residue with h|⟨b,q,h⟩
    · have rad := height_of_radius P r h.incident
      simp [phase,h.black] at rad
      omega
    · obtain ⟨_,k,_,qh,vh⟩ := two_thirds_trace P r h
      omega
  exact no_common_upper_bond_of_split_integer_peaks P r part ac bc cc qa qb qc ra sq none c proper
    ij ir jr data stop pt pr tr p0 t0 threshold split above cut unit zero hi lo connected separated noThree

/-- A balanced common repair with the actual fractional junction and no
fractional peak has no missed bond two or more bands above the junction. -/
theorem no_common_upper_bond_of_no_center_peak {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    (c : Face G → ZMod 3) (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e))
    {u i j : Face G} {F : Fin n → ℚ} (ij : c i ≠ c j) (ir : c i ≠ c r) (jr : c j ≠ c r)
    (data : CommonBands P r u i j F) (stop : EndedRay P r (height P r (corner u)/6))
    (noCenter : ∀ v, ¬CenterPeak P r v) {v : Fin n}
    (residue : Third P r u v ∨ ∃ (b : Fin n) (q : Face G), TwoThirds P r u b v q)
    {s : Face G → Bool} {k : ℕ} (above : height P r (corner u)/6+2 ≤ k)
    (cut : ∀ e : Edge G, s (left G e) ≠ s (right G e) →
      F (src G e) = (k : ℚ) ∧ F (dst G e) = (k : ℚ))
    (unit : ∀ a, occupancyQ P F a = 1)
    (zero : charge P s (!s r) = 0) (hi : ∃ a, s a = true) (lo : ∃ a, s a = false)
    (connected : ConnectedSide (fun q => s q = !s r)) (separated : ¬Disk.AdjacentSquares G)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x)) : False := by
  obtain ⟨p,t,pt,pr,tr,p0,t0,threshold,split⟩ :=
    common_residue_separated_integer_peaks P r c proper noCenter residue
  exact no_common_upper_bond_of_split_integer_peaks P r part ac bc cc qa qb qc ra sq none c proper
    ij ir jr data stop pt pr tr p0 t0 threshold split above cut unit zero hi lo connected separated noThree

#print axioms common_residue_separated_integer_peaks
#print axioms no_common_upper_of_separated_traces
#print axioms no_common_upper_bond_of_split_integer_peaks
#print axioms no_common_upper_bond_of_common_residue
#print axioms no_common_upper_bond_of_no_center_peak
end HeZhang.FacialMap.Sphere.Branch222
