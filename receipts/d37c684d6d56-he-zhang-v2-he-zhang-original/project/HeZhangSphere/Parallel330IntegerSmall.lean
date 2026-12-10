import HeZhangSphere.Branch330InwardCut
import HeZhangSphere.Branch330Shore
import HeZhangSphere.DualTriangles
import HeZhangSphere.SeamHexagon
import HeZhangSphere.StrictCut

set_option maxHeartbeats 100000

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
variable {n : ℕ} {G : Map n}

/-- If the faces on a shore are exactly those touching a primal set, a
nonempty balanced shore requires at least two vertices in that set. -/
theorem large_shore_of_touched_balanced_shore (P : Bipartition G)
    {R : Fin n → Bool} {s : Face G → Bool} {b : Bool}
    (touches : ∀ g : Face G, s g = b ↔ ∃ v ∈ g.val, R v = true)
    (nonempty : ∃ g : Face G, s g = b) (balanced : charge P s b = 0) :
    largeShore R := by
  classical
  obtain ⟨g,sg⟩ := nonempty
  obtain ⟨x,_,rx⟩ := (touches g).mp sg
  by_contra absent
  have unique {v : Fin n} (rv : R v = true) : v = x := by
    by_contra ne
    exact absent ⟨v,x,rv,rx,ne⟩
  have pure : ∀ v : Fin n, Strict s b v ↔ v = x := by
    intro v
    constructor
    · intro hv
      apply starFaces_unique (G := G)
      intro f hf
      obtain ⟨w,wf,rw⟩ := (touches f).mp (hv f (Finset.mem_filter.mp hf).2)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,unique rw ▸ wf⟩
    · intro eq f xf
      subst v
      exact (touches f).mpr ⟨x,xf,rx⟩
  simp only [charge,pure,Finset.sum_ite_eq',Finset.mem_univ,if_true] at balanced
  cases hx : P.part x <;> norm_num [hx] at balanced

/-- Each positively occupied face away from the root meets the strictly
higher part of the inward-repaired potential on its own shore. -/
theorem inward_far_faces_of_positive (P : Bipartition G) (r : Face G)
    {f : Fin n → ℚ} (bands : InwardBands P r f) {s : Face G → Bool} {k : ℕ}
    (flat : ∀ e : Edge G, s (left G e) ≠ s (right G e) →
      f (src G e) = (k : ℚ) ∧ f (dst G e) = (k : ℚ))
    (positive : ∀ g : Face G, s g = !s r → 0 < Branch600.occupancyQ P f g)
    (p : Fin n → ℕ) (values : ∀ x : Fin n, (p x : ℚ) = f x) :
    ∀ g : Face G, s g = !s r ↔ ∃ x ∈ g.val, highPart p s (!s r) k x = true := by
  classical
  intro g
  constructor
  · intro sg
    obtain ⟨x,xg,pure,ne⟩ := occupied_strict P flat g (positive g sg)
    have notLow : ¬f x < (k : ℚ) := by
      intro low
      have eq := bands.low_shore P r flat x low g xg
      have bad := sg.symm.trans eq
      cases hr : s r <;> simp [hr] at bad
    have high : (k : ℚ) < f x := lt_of_le_of_ne (le_of_not_gt notLow) ne.symm
    rw [← values] at high
    exact ⟨x,xg,decide_eq_true ⟨by exact_mod_cast high,sg ▸ pure⟩⟩
  · rintro ⟨x,xg,hit⟩
    exact (of_decide_eq_true hit).2 g xg

/-- A nonroot integer peak meets the repaired high set on its shore
unless all of its original vertices are in the boundary band. -/
theorem inward_peak_touches_or_on_band (P : Bipartition G) (r : Face G)
    {f : Fin n → ℚ} (bands : InwardBands P r f) {s : Face G → Bool} {k : ℕ}
    (flat : ∀ e : Edge G, s (left G e) ≠ s (right G e) →
      f (src G e) = (k : ℚ) ∧ f (dst G e) = (k : ℚ))
    (p : Fin n → ℕ) (values : ∀ x : Fin n, (p x : ℚ) = f x)
    {q : Face G} (qr : q ≠ r) (zero : arity P r q = 0) (sq : s q = !s r) :
    (∃ x ∈ q.val, highPart p s (!s r) k x = true) ∨
      (∀ x ∈ q.val, level P r x = k ∧ f x = (k : ℚ)) := by
  classical
  let j := height P r (corner q)/6 - 1
  have qBand (x : Fin n) (xq : x ∈ q.val) : level P r x = j := by
    have lo := zero_arity_centers P r qr zero x xq
    have rad := height_of_radius P r xq
    have mod := height_mod P r (corner q)
    simp only [phase] at mod
    unfold j level
    cases b : P.part x <;> simp [phase,b] at rad <;> omega
  have lower (x : Fin n) (xq : x ∈ q.val) : (k : ℚ) ≤ f x := by
    by_contra! low
    have eq := bands.low_shore P r flat x low q xq
    have bad := sq.symm.trans eq
    cases h : s r <;> simp [h] at bad
  have size := (G.facial _ (List.mem_toFinset.mp q.property)).2
  obtain ⟨x₀,x₀q⟩ := List.exists_mem_of_length_pos (show 0 < q.val.length by omega)
  have jge : k ≤ j := by
    have x := bands.range P r x₀
    have h := lower x₀ x₀q
    simp only [initial,qBand x₀ x₀q] at x
    exact_mod_cast (show (k : ℚ) ≤ (j : ℚ) by rcases x with h'|h' <;> linarith)
  by_cases jk : j = k
  · right
    intro x xq
    have h := lower x xq
    have xBand := qBand x xq
    have range := bands.range P r x
    simp only [initial,xBand,jk] at range
    exact ⟨xBand.trans jk,by rcases range with h'|h' <;> linarith⟩
  have unchanged : ∃ x ∈ q.val, f x = initial P r x := by
    rcases bands j with fixed|⟨_,_,b,w,_,_,_,vals⟩
    · exact ⟨x₀,x₀q,fixed x₀ (qBand x₀ x₀q)⟩
    by_contra! none
    have sub : q.val.toFinset ⊆ ({b,w} : Finset (Fin n)) := by
      intro x hx
      have xq := List.mem_toFinset.mp hx
      simp only [Finset.mem_insert,Finset.mem_singleton]
      by_contra! apart
      exact none x xq (by simpa [apart.1,apart.2] using vals x (qBand x xq))
    have le := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
    rw [List.toFinset_card_of_nodup (G.facial _ (List.mem_toFinset.mp q.property)).1,
      Finset.card_singleton] at le
    omega
  obtain ⟨x,xq,fix⟩ := unchanged
  have high : k < p x := by
    have h : (k : ℚ) < (j : ℚ) := by exact_mod_cast lt_of_le_of_ne jge (Ne.symm jk)
    rw [← Nat.cast_lt (α := ℚ),values,fix,initial,qBand x xq]
    exact h
  have cut : BoundaryAt s p k := fun e diff => by
    obtain ⟨a,b⟩ := flat e diff
    exact ⟨by exact_mod_cast (values _).trans a,by exact_mod_cast (values _).trans b⟩
  exact .inl ⟨x,xq,decide_eq_true ⟨high,sq ▸ strict_off_level cut high.ne' xq⟩⟩

/-- Without any ordinary ear, every strict white vertex on the far
shore lies strictly above the original boundary band. -/
theorem inward_white_above_of_no_ears (P : Bipartition G) (r : Face G)
    {f : Fin n → ℚ} (bands : InwardBands P r f) {s : Face G → Bool} {k : ℕ}
    (flat : ∀ e : Edge G, s (left G e) ≠ s (right G e) →
      f (src G e) = (k : ℚ) ∧ f (dst G e) = (k : ℚ))
    (noEars : Branch411.ordinaryEars P r s k = ∅)
    {w : Fin n} (white : P.part w = true) (pure : Strict s (!s r) w) :
    k < level P r w := by
  classical
  by_contra! old
  have tall (g : Face G) (wg : w ∈ g.val) : 6*k < height P r (corner g) := by
    by_contra! small
    have sg : s g = s r := by
      by_cases gr : g = r
      · rw [gr]
      obtain ⟨v,vg,lv⟩ := lower_incident_center P r gr
      have below : level P r v < k := by unfold level; omega
      have cast : (level P r v : ℚ) < (k : ℚ) := by exact_mod_cast below
      have fLow : f v < (k : ℚ) := by
        rcases bands.range P r v with h|h <;> unfold initial at h <;> linarith
      exact bands.low_shore P r flat v fLow g vg
    have bad := (pure g wg).symm.trans sg
    cases hr : s r <;> simp [hr] at bad
  have hit : w ∈ Branch411.ordinaryEars P r s k := by
    unfold Branch411.ordinaryEars
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨by simp,pure,old,white⟩,tall⟩
  simpa [noEars] using hit

private theorem high_has_black (P : Bipartition G)
    {p : Fin n → ℕ} {s : Face G → Bool} {b : Bool} {k : ℕ}
    (cut : BoundaryAt s p k)
    (mono : ∀ {x y}, y ∈ G.neighbors x → P.part x = false → p y ≤ p x)
    {v : Fin n} (hv : highPart p s b k v = true) :
    ∃ x, highPart p s b k x = true ∧ P.part x = false := by
  classical
  cases color : P.part v
  · exact ⟨v,hv,color⟩
  obtain ⟨x,xv⟩ := List.exists_mem_of_length_pos
    (show 0 < (G.neighbors v).length by rw [G.cubic]; decide)
  have black : P.part x = false := by simp [P.cross _ _ xv,color]
  have gt : k < p x := ((of_decide_eq_true hv).1 : k < p v).trans_le
    (mono (G.symmetric _ _ xv) black)
  obtain ⟨g,_,_,vg,xg,_,_⟩ := edge_faces xv
  have sg := (of_decide_eq_true hv).2 g vg
  exact ⟨x,decide_eq_true ⟨gt,sg ▸ strict_off_level cut gt.ne' xg⟩,black⟩

/-- A balanced shore with one exceptional face still needs at least two
high vertices if that face contains no strict white vertex. -/
theorem large_shore_of_touched_except_white (P : Bipartition G)
    {R : Fin n → Bool} {s : Face G → Bool} {b : Bool} {q : Face G}
    (contact : ∀ g : Face G, g ≠ q → s g = b → ∃ v ∈ g.val, R v = true)
    (pure : ∀ v, R v = true → Strict s b v)
    (black : ∃ x, R x = true ∧ P.part x = false)
    (apart : ∀ v ∈ q.val, Strict s b v → P.part v = false)
    (zero : charge P s b = 0) : largeShore R := by
  classical
  obtain ⟨x,rx,xb⟩ := black
  by_contra absent
  have unique {v : Fin n} (rv : R v = true) : v = x := by
    by_contra ne
    exact absent ⟨v,x,rv,rx,ne⟩
  have allBlack (v : Fin n) (hv : Strict s b v) : P.part v = false := by
    by_cases vq : v ∈ q.val
    · exact apart v vq hv
    have eq : v = x := by
      apply starFaces_unique (G := G)
      intro g hg
      have vg := (Finset.mem_filter.mp hg).2
      have gq : g ≠ q := fun e => vq (e ▸ vg)
      obtain ⟨w,wg,rw⟩ := contact g gq (hv _ vg)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,unique rw ▸ wg⟩
    exact eq ▸ xb
  have nonpos (v : Fin n) (hv : v ∈ (Finset.univ : Finset (Fin n))) :
      (if Strict s b v then (if P.part v then (1 : ℤ) else -1) else 0) ≤
      (if v = x then (-1 : ℤ) else 0) := by
    by_cases eq : v = x
    · subst v
      simp [pure x rx,xb]
    · by_cases hv' : Strict s b v
      · simp [eq,hv',allBlack v hv']
      · simp [eq,hv']
  have le := Finset.sum_le_sum nonpos
  change charge P s b ≤ _ at le
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true] at le
  omega

/-- If a balanced far shore has a positively occupied face besides its
possible peak vacancy, its repaired high set has at least two vertices
whenever there are no ordinary ears. -/
theorem inward_large_of_no_ears_of_nonpeak (P : Bipartition G) (r : Face G)
    {f : Fin n → ℚ} (bands : InwardBands P r f) (bin : Binary P f)
    {s : Face G → Bool} {k : ℕ}
    (flat : ∀ e : Edge G, s (left G e) ≠ s (right G e) →
      f (src G e) = (k : ℚ) ∧ f (dst G e) = (k : ℚ))
    (p : Fin n → ℕ) (values : ∀ x : Fin n, (p x : ℚ) = f x)
    (noEars : Branch411.ordinaryEars P r s k = ∅) (zero : charge P s (!s r) = 0)
    {q : Face G} (qr : q ≠ r) (peak : arity P r q = 0)
    (positive : ∀ g : Face G, g ≠ q → s g = !s r → 0 < occupancyQ P f g)
    (nonpeak : ∃ g : Face G, g ≠ q ∧ s g = !s r) :
    largeShore (highPart p s (!s r) k) := by
  classical
  let R := highPart p s (!s r) k
  have cut : BoundaryAt s p k := fun e diff => by
    obtain ⟨a,b⟩ := flat e diff
    exact ⟨by exact_mod_cast (values _).trans a,by exact_mod_cast (values _).trans b⟩
  have after (v : Fin n) (hv : R v = true) : Strict s (!s r) v := (of_decide_eq_true hv).2
  have contact (g : Face G) (gq : g ≠ q) (sg : s g = !s r) : ∃ v ∈ g.val, R v = true := by
    obtain ⟨v,vg,pure,ne⟩ := occupied_strict P flat g (positive g gq sg)
    have notLow : ¬f v < (k : ℚ) := by
      intro low
      have eq := bands.low_shore P r flat v low g vg
      have bad := sg.symm.trans eq
      cases hr : s r <;> simp [hr] at bad
    have high : (k : ℚ) < f v := lt_of_le_of_ne (le_of_not_gt notLow) ne.symm
    rw [← values] at high
    exact ⟨v,vg,decide_eq_true ⟨by exact_mod_cast high,sg ▸ pure⟩⟩
  have complete (qContact : s q = !s r → ∃ v ∈ q.val, R v = true) : largeShore R :=
    large_shore_of_touched_balanced_shore P (fun g => ⟨by
      by_cases gq : g = q
      · subst g
        exact qContact
      · exact contact g gq,fun ⟨v,vg,hv⟩ => after v hv g vg⟩)
      (by obtain ⟨g,_,sg⟩ := nonpeak; exact ⟨g,sg⟩) zero
  by_cases sq : s q = !s r
  · rcases inward_peak_touches_or_on_band P r bands flat p values qr peak sq with hit|plateau
    · exact complete (fun _ => hit)
    · obtain ⟨g,gq,sg⟩ := nonpeak
      obtain ⟨v,_,hv⟩ := contact g gq sg
      have mono {x y : Fin n} (adj : y ∈ G.neighbors x) (black : P.part x = false) : p y ≤ p x := by
        let e := undirected (dartOf G adj)
        have lc : load P f e = f x - f y := by
          unfold load src dst
          rw [show e.val.val = edge x y from edge_pair _]
          unfold edge
          split <;> simp [black,P.cross _ _ adj]
        have le : f y ≤ f x := by rcases bin e with h|h <;> linarith
        rw [← values,← values] at le
        exact_mod_cast le
      have apart (w : Fin n) (wq : w ∈ q.val) (pure : Strict s (!s r) w) : P.part w = false := by
        cases c : P.part w
        · rfl
        · exact False.elim ((Nat.ne_of_gt (inward_white_above_of_no_ears P r bands flat noEars c pure)) ((plateau w wq).1))
      exact large_shore_of_touched_except_white P contact after (high_has_black P cut mono hv) apart zero
  · exact complete (fun h => (sq h).elim)

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.large_shore_of_touched_balanced_shore
#print axioms HeZhang.FacialMap.Sphere.Branch330.inward_far_faces_of_positive
#print axioms HeZhang.FacialMap.Sphere.Branch330.inward_peak_touches_or_on_band
#print axioms HeZhang.FacialMap.Sphere.Branch330.inward_white_above_of_no_ears
#print axioms HeZhang.FacialMap.Sphere.Branch330.large_shore_of_touched_except_white
#print axioms HeZhang.FacialMap.Sphere.Branch330.inward_large_of_no_ears_of_nonpeak
