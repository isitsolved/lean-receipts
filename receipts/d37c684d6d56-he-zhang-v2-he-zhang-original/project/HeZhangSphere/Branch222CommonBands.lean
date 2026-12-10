import HeZhangSphere.Branch222Triple
import HeZhangSphere.Branch411Band

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold
open Branch600 (initial)
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- The two fractional residues differ only in their junction band.
Outside it, the exact outgoing or inward potential is retained. -/
structure CommonBands (u i j : Face G) (F : Fin n → ℚ) : Prop where
  potentials : ∃ (m : ℕ) (f h : Fin n → ℚ), Branch411.Repaired P r m u f ∧
    PairBands P r i j h ∧ Binary P h ∧
    (∀ v, level P r v ≤ height P r (corner u)/6 → h v = initial P r v) ∧
    (∀ v, level P r v < height P r (corner u)/6 → F v = f v) ∧
    (∀ v, height P r (corner u)/6 < level P r v → F v = h v) ∧
    (∀ v, level P r v = height P r (corner u)/6 →
      ((height P r (corner u)/6 : ℕ) : ℚ)-1 ≤ F v ∧ F v ≤ ((height P r (corner u)/6 : ℕ) : ℚ)+1)

theorem PairBands.range (c : Face G → ZMod 3) (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e))
    {i j : Face G} {F : Fin n → ℚ} (ij : c i ≠ c j) (bands : PairBands P r i j F) (v : Fin n) :
    F v = initial P r v ∨ F v = initial P r v - 1 := by
  obtain ⟨f,g,rfl,fi,gj,fc,gc⟩ := bands.components
  rcases PairBands.disjoint P r c proper ij fc gc v with eq|eq
  · rw [show combine (initial P r) f g v = g v by simp [combine,eq]]
    exact gj.range P r v
  · rw [show combine (initial P r) f g v = f v by simp [combine,eq]]
    exact fi.range P r v

noncomputable def inwardWhites (F : Fin n → ℚ) (k : ℕ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun v => P.part v = true ∧ level P r v = k ∧ F v ≠ initial P r v)

theorem PairBands.two_moved_whites {i j : Face G} {F : Fin n → ℚ}
    (bands : PairBands P r i j F) (k : ℕ) : (inwardWhites P r F k).card ≤ 2 := by
  classical
  obtain ⟨f,g,rfl,fi,gj,_,_⟩ := bands.components
  have single {f : Fin n → ℚ} (bands : Branch330.InwardBands P r f) : (inwardWhites P r f k).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro v hv w hw
    have identify {z} (mem : z ∈ inwardWhites P r f k) : P.part z = true ∧ level P r z = k ∧
        f z ≠ initial P r z := (Finset.mem_filter.mp mem).2
    rcases bands k with fixed|⟨q,p,b,z,mv,lb,lz,values⟩
    · exact False.elim ((identify hv).2.2 (fixed v (identify hv).2.1))
    have same {x} (mem : x ∈ inwardWhites P r f k) : x = z := by
      have hx := identify mem
      have xb : x ≠ b := fun eq => by simp [eq,mv.start.black] at hx
      by_contra xz
      exact hx.2.2 (by simpa [xb,xz] using values x hx.2.1)
    exact (same hv).trans (same hw).symm
  have within : inwardWhites P r (combine (initial P r) f g) k ⊆ inwardWhites P r f k ∪ inwardWhites P r g k := by
    intro v hv
    obtain ⟨wh,lv,new⟩ := (Finset.mem_filter.mp hv).2
    by_cases old : f v = initial P r v
    · have diff : g v ≠ initial P r v := fun eq => new (by simp [combine,old,eq])
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,wh,lv,diff⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,wh,lv,old⟩)
  have le := (Finset.card_le_card within).trans (Finset.card_union_le _ _)
  have fCap := single fi
  have gCap := single gj
  omega

/-- Both ends of an inward rhombus keep the same displacement in the
pair. The other strand misses those two centroids. -/
theorem PairBands.moved_pair (c : Face G → ZMod 3) (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e))
    {i j : Face G} {F : Fin n → ℚ} (ij : c i ≠ c j) (bands : PairBands P r i j F) {v : Fin n}
    (moved : F v ≠ initial P r v) :
    ∃ (q p : Face G) (b w : Fin n), Branch600.Inward P r q p b w ∧ (v = b ∨ v = w) ∧
      F b = initial P r b-1 ∧ F w = initial P r w-1 := by
  obtain ⟨f,g,rfl,fi,gj,fc,gc⟩ := bands.components
  have source {f g : Fin n → ℚ} {a d : Face G} (diff : c a ≠ c d) (band : Branch330.InwardBands P r f)
      (fa : Branch330.InwardUses P r a f) (gd : Branch330.InwardUses P r d g)
      (bad : f v ≠ initial P r v) :
      ∃ (q p : Face G) (b w : Fin n), Branch600.Inward P r q p b w ∧ (v = b ∨ v = w) ∧
        combine (initial P r) f g b = initial P r b-1 ∧ combine (initial P r) f g w = initial P r w-1 := by
    rcases band (level P r v) with fixed|⟨q,p,b,w,mv,lb,lw,values⟩
    · exact False.elim (bad (fixed v rfl))
    have bw : b ≠ w := unequal G (dartOf G mv.across)
    have which : v = b ∨ v = w := by
      by_contra! no
      exact bad (by simpa [no.1,no.2] using values v rfl)
    have fb : f b = initial P r b-1 := by simpa [bw] using values b lb
    have fw : f w = initial P r w-1 := by simpa [bw.symm] using values w lw
    have gb := (PairBands.disjoint P r c proper diff fa gd b).resolve_left (by linarith)
    have gw := (PairBands.disjoint P r c proper diff fa gd w).resolve_left (by linarith)
    exact ⟨q,p,b,w,mv,which,by simp [combine,fb,gb],by simp [combine,fw,gw]⟩
  by_cases bad : f v = initial P r v
  · have gDiff : g v ≠ initial P r v := fun same => moved (by simp [combine,bad,same])
    obtain ⟨q,p,b,w,mv,which,mb,mw⟩ := source ij.symm gj gc fc gDiff
    have commute : combine (initial P r) f g = combine (initial P r) g f := by funext x; simp [combine,add_comm]
    exact ⟨q,p,b,w,mv,which,commute.symm ▸ mb,commute.symm ▸ mw⟩
  · exact source ij fi fc gc bad

/-- As for a single strand, every strictly low centroid remains
connected to the root side of a missed level after both inward moves. -/
theorem PairBands.low_shore (c : Face G → ZMod 3) (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e))
    {i j : Face G} {F : Fin n → ℚ} (ij : c i ≠ c j) (bands : PairBands P r i j F)
    {s : Face G → Bool} {k : ℕ} (cut : ∀ e : Edge G, s (left G e) ≠ s (right G e) →
      F (src G e) = (k : ℚ) ∧ F (dst G e) = (k : ℚ)) {v : Fin n} (low : F v < (k : ℚ)) : Strict s (s r) v := by
  classical
  let mask (x : Fin n) : ℕ := if F x = (k : ℚ) then 1 else 0
  have boundary : BoundaryAt s mask 1 := fun e d => by simp [mask,(cut e d).1,(cut e d).2]
  have strict {x : Fin n} (z : F x ≠ (k : ℚ)) {g : Face G} (xg : x ∈ g.val) : Strict s (s g) x :=
    strict_off_level boundary (by simp [mask,z]) xg
  have original (x : Fin n) (hx : level P r x < k) : Strict s (s r) x := by
    refine short_path_root_side_of_low P r (a := center x) (k := k) (s := s) ?_ (height_path P r _) ?_
    · intro y ly g yg
      have old : (level P r y : ℚ) < k := by exact_mod_cast ly
      apply strict _ yg
      rcases bands.range P r c proper ij y with eq|eq <;> unfold initial at eq <;> linarith
    · unfold level at hx; omega
  have lowCorner {g : Face G} (hg : height P r (corner g) ≤ 6*k) : s g = s r := by
    by_cases eq : g = r
    · exact eq ▸ rfl
    obtain ⟨x,xg,xl⟩ := lower_incident_center P r eq
    exact original x (by unfold level; omega) g xg
  by_cases old : level P r v < k
  · exact original v old
  have le : (k : ℚ) ≤ level P r v := by exact_mod_cast (Nat.le_of_not_gt old)
  have moved : F v ≠ initial P r v := by unfold initial; linarith
  have vBand : level P r v = k := by
    have sub := (bands.range P r c proper ij v).resolve_left moved
    unfold initial at sub
    have bound : (level P r v : ℚ) < (k : ℚ)+1 := by linarith
    exact le_antisymm (Nat.lt_succ_iff.mp (by exact_mod_cast bound)) (Nat.le_of_not_gt old)
  obtain ⟨q,p,b,w,mv,which,fb,fw⟩ := bands.moved_pair P r c proper ij moved
  obtain ⟨bBand,wBand,_⟩ := mv.band P r
  have qb : height P r (corner q) ≤ 6*k := by
    have mod := height_mod P r (corner q)
    simp only [phase] at mod
    rcases which with rfl|rfl <;> omega
  have bk : level P r b = k := by rcases which with rfl|rfl <;> omega
  have wk : level P r w = k := by rcases which with rfl|rfl <;> omega
  have bNe : F b ≠ (k : ℚ) := by simp [fb,initial,bk]
  have wNe : F w ≠ (k : ℚ) := by simp [fw,initial,wk]
  have pb := (lowCorner qb) ▸ strict bNe mv.start.onFace
  rcases which with rfl|rfl
  · exact pb
  · obtain ⟨g,_,_,bg,wg,_,_⟩ := edge_faces mv.across
    exact (pb g bg) ▸ strict wNe wg

/-- Across a missed cut away from the junction, all boundary edges are
at one level of the appropriate explicit repair. -/
theorem common_band_boundary (c : Face G → ZMod 3) (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e))
    {u i j : Face G} {F : Fin n → ℚ} (ij : c i ≠ c j) (data : CommonBands P r u i j F) :
    ∃ (m : ℕ) (f h : Fin n → ℚ), Branch411.Repaired P r m u f ∧ PairBands P r i j h ∧ Binary P h ∧
      ∀ (s : Face G → Bool) (k : ℕ),
      (∀ e : Edge G, s (left G e) ≠ s (right G e) → F (src G e) = (k : ℚ) ∧ F (dst G e) = (k : ℚ)) →
      (k+2 ≤ height P r (corner u)/6 →
        ∀ e : Edge G, s (left G e) ≠ s (right G e) → f (src G e) = (k : ℚ) ∧ f (dst G e) = (k : ℚ)) ∧
      (height P r (corner u)/6+2 ≤ k →
        ∀ e : Edge G, s (left G e) ≠ s (right G e) → h (src G e) = (k : ℚ) ∧ h (dst G e) = (k : ℚ)) := by
  obtain ⟨m,f,h,rep,bands,bin,_,lower,upper,middle⟩ := data.potentials
  refine ⟨m,f,h,rep,bands,bin,fun s k bd => ?_⟩
  let j := height P r (corner u)/6
  have toLow (small : k+2 ≤ j) {v} (fv : F v = (k : ℚ)) : f v = (k : ℚ) := by
    rw [←fv]
    by_contra diff
    have lo : j ≤ level P r v := le_of_not_gt (fun lt => diff (lower v lt).symm)
    have next : (k : ℚ)+2 ≤ j := by exact_mod_cast small
    rcases eq_or_lt_of_le lo with same|gt
    · have z := (middle v same.symm).1
      change (j : ℚ)-1 ≤ F v at z
      rw [fv] at z
      linarith
    · have high : (j : ℚ)+1 ≤ level P r v := by exact_mod_cast (Nat.succ_le_of_lt gt)
      have r := bands.range P r c proper ij v
      rw [←upper v gt,fv,initial] at r
      rcases r with eq|eq <;> linarith
  have toHigh (large : j+2 ≤ k) {v} (fv : F v = (k : ℚ)) : h v = (k : ℚ) := by
    rw [←fv]
    by_contra diff
    have hi : level P r v ≤ j := le_of_not_gt (fun gt => diff (upper v gt).symm)
    have next : (j : ℚ)+2 ≤ k := by exact_mod_cast large
    rcases eq_or_lt_of_le hi with same|lt
    · have z := (middle v same).2
      change F v ≤ (j : ℚ)+1 at z
      rw [fv] at z
      linarith
    · have small : (level P r v : ℚ)+1 ≤ j := by exact_mod_cast (Nat.succ_le_of_lt lt)
      have r := rep.range P r v
      rw [←lower v lt,fv,Branch411.initial] at r
      rcases r with eq|eq <;> linarith
  exact ⟨fun lo e diff => ⟨toLow lo (bd e diff).1,toLow lo (bd e diff).2⟩,
    fun hi e diff => ⟨toHigh hi (bd e diff).1,toHigh hi (bd e diff).2⟩⟩

#print axioms common_band_boundary
#print axioms PairBands.low_shore
#print axioms PairBands.two_moved_whites
end HeZhang.FacialMap.Sphere.Branch222
