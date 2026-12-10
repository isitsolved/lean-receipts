import HeZhangSphere.Sprint222CommonHighSeparated

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch330
open Branch600 (Inward initial occupancyQ)
open private stepVia transVia from HeZhangSphere.Sprint222CommonHighSeparated
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)


/-- A nonroot face of a cut of an inward pair is strictly above the
original cut level. -/
theorem common_upper_nonroot_corner
    (c : Face G → ZMod 3) (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e))
    {i j : Face G} (ij : c i ≠ c j)
    {H : Fin n → ℚ} (bands : PairBands P r i j H) {s : Face G → Bool} {k : ℕ}
    (cut : ∀ e : Edge G, s (left G e) ≠ s (right G e) →
      H (src G e) = (k : ℚ) ∧ H (dst G e) = (k : ℚ))
    {q : Face G} (opp : s q = !s r) : 6*(k+1) ≤ height P r (corner q) := by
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

/-- A crossed inward move in the next old band attaches the nonroot
shore to its actual integer endpoint above the cut threshold. -/
theorem common_contact_reaches_integer_peak
    (c : Face G → ZMod 3) (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e))
    {i j p a d : Face G} (ij : c i ≠ c j)
    {b w : Fin n} (mv : Inward P r a d b w) (col : c a = c i)
    (uniq : ∀ q, arity P r q = 0 → c q = c i → q = p)
    {H : Fin n → ℚ} (bands : PairBands P r i j H)
    {s : Face G → Bool} {k threshold : ℕ} (belowK : threshold ≤ 6*k+4)
    (unitH : ∀ q, 6*(k+2) ≤ height P r (corner q) → occupancyQ P H q = 1)
    (cut : ∀ e : Edge G, s (left G e) ≠ s (right G e) → H (src G e) = (k : ℚ) ∧ H (dst G e) = (k : ℚ))
    (lb : level P r b = k+1) (changed : H w ≠ initial P r w)
    (contact : ∃ e : Edge G, s (left G e) ≠ s (right G e) ∧ (atVertex b e ∨ atVertex w e)) :
    ∃ q : Face G, s q = !s r ∧ Via (fun z => threshold < height P r z) (corner p) (corner q) := by
  classical
  let D (z : Site G) := threshold < height P r z
  have nonrootHeight {q : Face G} (opp : s q = !s r) :=
    common_upper_nonroot_corner P r c proper ij bands cut opp
  have faceHigh {q : Face G} (opp : s q = !s r) : D (corner q) := by
    have := nonrootHeight opp
    dsimp [D]
    omega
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
    · have lw := mv.flat.symm.trans lb
      have hw : D (center w) := by
        have mod := height_mod P r (center w)
        simp [phase,mv.white] at mod
        unfold level at lw
        dsimp [D]
        omega
      exact transVia (stepVia (.out mv.start.onFace) ha hb)
        (transVia (stepVia (.across mv.across) hb hw) (stepVia (.back (on wHit)) hw (faceHigh qs)))
  obtain ⟨q,qs,A⟩ := connect mv lb contact
  obtain ⟨t,path⟩ := bands.upper_white_move_reaches_integer_peak P r c proper ij unitH le_rfl mv lb changed
  obtain ⟨cs,zero⟩ := path.endpoint P r c proper
  have B := (uniq t zero (cs.trans col)) ▸ strand_above P r path A.1
  exact ⟨q,qs,transVia (via_symm B) A⟩

/-- A missed cut contacts the two distinct inward traces. Only their
destination bands, at least two levels above the cut, need unit occupancy
to follow those traces back to the integer peaks. -/
theorem common_upper_peak_contacts
    (c : Face G → ZMod 3) (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e))
    {i j p t : Face G} (ij : c i ≠ c j) (ir : c i ≠ c r) (jr : c j ≠ c r)
    (uniqueI : ∀ q, arity P r q = 0 → c q = c i → q = p)
    (uniqueJ : ∀ q, arity P r q = 0 → c q = c j → q = t)
    {H F : Fin n → ℚ} (bands : PairBands P r i j H)
    {s : Face G → Bool} {k l threshold : ℕ} (stop : EndedRay P r l) (above : l ≤ k)
    (belowK : threshold ≤ 6*k+4)
    (sq : r.val.length = 4) (positive : 0 < k) (unit : ∀ a, occupancyQ P F a = 1)
    (unitH : ∀ q, 6*(k+2) ≤ height P r (corner q) → occupancyQ P H q = 1)
    (fixedZero : ∀ v, level P r v = 0 → H v = 0)
    (cut : ∀ e : Edge G, s (left G e) ≠ s (right G e) → H (src G e) = (k : ℚ) ∧ H (dst G e) = (k : ℚ))
    (transfer : ∀ (q : Face G), s q = !s r → ∀ v ∈ q.val, H v = (k : ℚ) → F v = (k : ℚ))
    (zero : charge P s (!s r) = 0) (hi : ∃ a, s a = true) (lo : ∃ a, s a = false)
    (separated : ¬Disk.AdjacentSquares G)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x)) :
    ∃ u v : Face G, s u = !s r ∧ s v = !s r ∧
      Via (fun z => threshold < height P r z) (corner p) (corner u) ∧
      Via (fun z => threshold < height P r z) (corner v) (corner t) := by
  classical
  obtain ⟨a₁,d₁,a₂,d₂,b₁,w₁,b₂,w₂,mv₁,mv₂,ca₁,ca₂,lb₁,lb₂,hw₁,hw₂,_,contact₁,contact₂⟩ :=
    common_upper_requires_two_moves P r c proper ij ir jr bands stop above sq positive unit fixedZero cut transfer zero hi lo separated noThree
  have first : H w₁ ≠ initial P r w₁ := by simp [hw₁,initial,mv₁.flat.symm.trans lb₁]
  have second : H w₂ ≠ initial P r w₂ := by simp [hw₂,initial,mv₂.flat.symm.trans lb₂]
  have swapped : PairBands P r j i H := by
    obtain ⟨f,g,rfl,fi,gj,fc,gc⟩ := bands.components
    refine ⟨g,f,?_,gj,fi,gc,fc⟩
    funext x
    simp [combine,add_comm]
  obtain ⟨u,us,U⟩ := common_contact_reaches_integer_peak P r c proper ij mv₁ ca₁ uniqueI
    bands belowK unitH cut lb₁ first contact₁
  obtain ⟨v,vs,V⟩ := common_contact_reaches_integer_peak P r c proper ij.symm mv₂ ca₂ uniqueJ
    swapped belowK unitH cut lb₂ second contact₂
  exact ⟨u,v,us,vs,U,via_symm V⟩

/-- When the separating height is below every shared white centroid on
the opposite shore, the actual matched cut would connect the peaks. -/
theorem no_common_upper_of_high_trace_occupancy
    (c : Face G → ZMod 3) (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e))
    {i j p t : Face G} (ij : c i ≠ c j) (ir : c i ≠ c r) (jr : c j ≠ c r)
    (uniqueI : ∀ q, arity P r q = 0 → c q = c i → q = p)
    (uniqueJ : ∀ q, arity P r q = 0 → c q = c j → q = t)
    {H F : Fin n → ℚ} (bands : PairBands P r i j H)
    {s : Face G → Bool} {k l threshold : ℕ} (stop : EndedRay P r l) (above : l ≤ k)
    (belowK : threshold < 6*k+4)
    (split : ¬Via (fun z => threshold < height P r z) (corner p) (corner t))
    (sq : r.val.length = 4) (positive : 0 < k) (unit : ∀ a, occupancyQ P F a = 1)
    (unitH : ∀ q, 6*(k+2) ≤ height P r (corner q) → occupancyQ P H q = 1)
    (fixedZero : ∀ v, level P r v = 0 → H v = 0)
    (cut : ∀ e : Edge G, s (left G e) ≠ s (right G e) → H (src G e) = (k : ℚ) ∧ H (dst G e) = (k : ℚ))
    (transfer : ∀ (q : Face G), s q = !s r → ∀ v ∈ q.val, H v = (k : ℚ) → F v = (k : ℚ))
    (zero : charge P s (!s r) = 0) (hi : ∃ a, s a = true) (lo : ∃ a, s a = false)
    (connected : ConnectedSide (fun q => s q = !s r))
    (separated : ¬Disk.AdjacentSquares G)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x)) : False := by
  obtain ⟨u,v,us,vs,A,B⟩ := common_upper_peak_contacts P r c proper ij ir jr uniqueI uniqueJ bands stop
    above belowK.le sq positive unit unitH fixedZero cut transfer zero hi lo separated noThree
  let D (z : Site G) := threshold < height P r z
  have nonrootHeight {q : Face G} (opp : s q = !s r) :=
    common_upper_nonroot_corner P r c proper ij bands cut opp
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
  exact split (transVia A (transVia (shoreVia (connected u us v vs)) B))

#print axioms common_upper_nonroot_corner
#print axioms common_contact_reaches_integer_peak
#print axioms common_upper_peak_contacts
#print axioms no_common_upper_of_high_trace_occupancy
end HeZhang.FacialMap.Sphere.Branch222
