import HeZhangSphere.Parallel222SingleFractionOffJunction

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600 Branch330
open private ray_low_from_strict root_below_ray_tip from HeZhangSphere.Parallel222SingleFractionUpperThird
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- At the unresolved two-thirds junction the raised anchor is itself
strictly high. Thus the whole nonroot shore is covered by high vertices,
and the only low corner it can contain is the outgoing terminal. -/
theorem raised_junction_shore {u i j : Face G} {F : Fin n → ℚ}
    (bands : TracedCommonBands P r u i j F) (ur : u ≠ r)
    (c : Face G → ZMod 3) (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e)) (ij : c i ≠ c j)
    {b : Fin n} (bu : b ∈ u.val) (lb : level P r b = height P r (corner u)/6)
    (raised : ∀ v, level P r v = height P r (corner u)/6 →
      F v = initial P r v + if v = b then 1 else 0)
    (unit : ∀ g, occupancyQ P F g = 1) {s : Face G → Bool}
    (cut : ∀ e : Edge G, s (left G e) ≠ s (right G e) →
      F (src G e) = (height P r (corner u)/6 : ℕ) ∧ F (dst G e) = (height P r (corner u)/6 : ℕ)) :
    let d := height P r (corner u)/6
    ∃ p : Fin n → ℕ, (∀ v, (p v : ℚ) = F v) ∧ Strict s (s u) b ∧
      (∀ v, p v < d → Strict s (s r) v) ∧
      (∀ g : Face G, height P r (corner g) ≤ 6*d → g ≠ u → s g = s r) ∧
      ∀ g : Face G, s g = !s r ↔ ∃ v ∈ g.val, highPart p s (!s r) d v = true := by
  classical
  dsimp only
  let d := height P r (corner u)/6
  have ht : height P r (corner u) = 6*d := by
    have md := height_mod P r (corner u)
    simp only [phase] at md
    omega
  have pos : 0 < d := by
    obtain ⟨v,_,small⟩ := lower_incident_center P r ur
    omega
  have val (v : Fin n) : ∃ m : ℕ, (m : ℚ) = F v := by
    obtain ⟨m,h⟩ := bands.natural_values P r ur c proper ij v
    exact ⟨m,h.symm⟩
  choose p cast using val
  have bd : BoundaryAt s p d := fun e diff => ⟨by exact_mod_cast ((cast _).trans (cut e diff).1),
    by exact_mod_cast ((cast _).trans (cut e diff).2)⟩
  obtain ⟨_,f,H,rep,hist,_,_,lo,hi,_⟩ := bands.potentials
  have ne {v : Fin n} (hv : F v ≠ (d : ℚ)) : p v ≠ d := by
    intro eq
    exact hv ((cast _).symm.trans (congrArg Nat.cast eq))
  have fb : F b = (d : ℚ)+1 := by rw [raised b lb,initial,lb,if_pos rfl]
  have pureB : Strict s (s u) b := strict_off_level bd (ne (by linarith)) bu
  obtain ⟨k,kd⟩ : ∃ k : ℕ, d = k+1 := ⟨d-1,by omega⟩
  have kdQ : (k : ℚ)+1 = d := by exact_mod_cast kd.symm
  have fLow (v : Fin n) (hv : f v < (d : ℚ)) : Strict s (s r) v := by
    rw [←kdQ] at hv
    refine ray_low_from_strict P r rep k s (fun {w} small {g} wg => ?_) v hv
    rw [kdQ] at small
    have wl : level P r w < d := by
      have lt : (level P r w : ℚ) < d := by
        rcases rep.range P r w with a|a <;> unfold Branch411.initial at a <;> linarith
      exact_mod_cast lt
    exact strict_off_level bd (ne (by rw [lo w wl]; exact small.ne)) wg
  have low (v : Fin n) (hv : p v < d) : Strict s (s r) v := by
    have hF : F v < (d : ℚ) := by rw [←cast]; exact_mod_cast hv
    rcases lt_trichotomy (level P r v) d with lt|eq|gt
    · exact fLow v (by rw [←lo v lt]; exact hF)
    · rw [raised v eq,initial,eq] at hF
      split at hF <;> linarith
    · rw [hi v gt] at hF
      have hgt : (d : ℚ)+1 ≤ level P r v := by exact_mod_cast gt
      rcases hist.range P r c proper ij v with a|a <;> unfold initial at a <;> linarith
  refine ⟨p,cast,pureB,low,(root_below_ray_tip P r rep pos ht fLow).1,?_⟩
  intro g
  refine ⟨fun opp => ?_,fun ⟨v,vg,hv⟩ => (of_decide_eq_true hv).2 g vg⟩
  obtain ⟨v,vg,pure,vne⟩ := occupied_strict P cut g (by rw [unit]; norm_num)
  have hne : p v ≠ d := ne vne
  have high : d < p v := by
    by_contra! notHigh
    have same := (low v (lt_of_le_of_ne notHigh hne) g vg).symm.trans opp
    cases hs : s r <;> simp [hs] at same
  exact ⟨v,vg,decide_eq_true ⟨high,opp ▸ pure⟩⟩

/-- When the raised terminal is on the root shore, the exact two-thirds
junction cut transfers to the inward potential. The saddle-height
connection of the two high shores remains a separate condition. -/
theorem raised_junction_transfer_if_root {u i j : Face G} {F : Fin n → ℚ}
    (bands : TracedCommonBands P r u i j F) (ur : u ≠ r)
    (c : Face G → ZMod 3) (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e)) (ij : c i ≠ c j)
    {b : Fin n} (bu : b ∈ u.val) (lb : level P r b = height P r (corner u)/6)
    (raised : ∀ v, level P r v = height P r (corner u)/6 →
      F v = initial P r v + if v = b then 1 else 0)
    (unit : ∀ g, occupancyQ P F g = 1) {s : Face G → Bool} (sr : s u = s r)
    (cut : ∀ e : Edge G, s (left G e) ≠ s (right G e) →
      F (src G e) = (height P r (corner u)/6 : ℕ) ∧ F (dst G e) = (height P r (corner u)/6 : ℕ)) :
    let d := height P r (corner u)/6
    ∃ H : Fin n → ℚ, PairBands P r i j H ∧ Binary P H ∧
      (∀ v, level P r v ≤ d → H v = initial P r v) ∧
      (∀ e : Edge G, s (left G e) ≠ s (right G e) → H (src G e) = (d : ℚ) ∧ H (dst G e) = (d : ℚ)) ∧
      ∀ g, s g = !s r → ∀ v ∈ g.val, H v = (d : ℚ) → F v = (d : ℚ) := by
  classical
  obtain ⟨p,cast,pureB,low,_,_⟩ := raised_junction_shore P r bands ur c proper ij bu lb raised unit cut
  obtain ⟨_,f,H,rep,hist,binH,fixed,lo,hi,_⟩ := bands.potentials
  dsimp only
  let d := height P r (corner u)/6
  have ht : height P r (corner u) = 6*d := by
    have md := height_mod P r (corner u)
    simp only [phase] at md
    omega
  have pos : 0 < d := by
    obtain ⟨v,_,small⟩ := lower_incident_center P r ur
    omega
  have fLow (v : Fin n) (hv : f v < (d : ℚ)) : Strict s (s r) v := by
    have h : (level P r v : ℚ) < d := by
      rcases rep.range P r v with eq|eq <;> unfold Branch411.initial at eq <;> linarith
    have vl : level P r v < d := by exact_mod_cast h
    apply low v
    have q : (p v : ℚ) < d := by rw [cast v,lo v vl]; exact hv
    exact_mod_cast q
  obtain ⟨_,z,_,_,_,outside,onlyWhite,blackRoot⟩ := root_below_ray_tip P r rep pos ht fLow
  have movedRoot {v : Fin n} (lv : level P r v + 1 = d) (moved : f v ≠ initial P r v) : Strict s (s r) v := by
    cases color : P.part v
    · exact blackRoot v color lv moved
    · have vz := onlyWhite v color lv moved
      subst v
      intro g zg
      by_cases gu : g = u
      · exact gu.symm ▸ sr
      · exact outside g zg gu
  have notPure {v : Fin n} {e : Edge G} (on : atVertex v e) (diff : s (left G e) ≠ s (right G e)) :
      ¬Strict s (s r) v := by
    intro pure
    obtain ⟨ls,lt⟩ := side_contains (show left G e ∈ sides e by simp [sides])
    obtain ⟨rs,rt⟩ := side_contains (show right G e ∈ sides e by simp [sides])
    exact diff ((pure _ (on.elim (· ▸ ls) (· ▸ lt))).trans (pure _ (on.elim (· ▸ rs) (· ▸ rt))).symm)
  refine ⟨H,hist,binH,fixed,?_,?_⟩
  · intro e diff
    have visit {v : Fin n} (on : atVertex v e) (fv : F v = (d : ℚ)) : H v = (d : ℚ) := by
      rcases lt_trichotomy (level P r v) d with lv|lv|lv
      · have fval := (lo v lv).symm.trans fv
        have small : (level P r v : ℚ) < d := by exact_mod_cast lv
        have moved : f v ≠ initial P r v := by unfold initial; linarith
        have lift := (rep.range P r v).resolve_left moved
        have next : level P r v + 1 = d := by
          have q : (level P r v : ℚ)+1 = d := by unfold Branch411.initial at lift; linarith
          exact_mod_cast q
        exact False.elim (notPure on diff (movedRoot next moved))
      · rw [fixed v lv.le,initial,lv]
      · exact (hi v lv).symm.trans fv
    exact ⟨visit (.inl rfl) (cut e diff).1,visit (.inr rfl) (cut e diff).2⟩
  · intro g opp v vg hv
    by_cases above : d < level P r v
    · exact (hi v above).trans hv
    have lvl : level P r v = d := by
      have eq := (fixed v (by omega)).symm.trans hv
      exact_mod_cast (show (level P r v : ℚ) = d from eq)
    have vb : v ≠ b := by
      rintro rfl
      have bad := (pureB g vg).symm.trans opp
      rw [sr] at bad
      cases b0 : s r <;> simp [b0] at bad
    rw [raised v lvl,if_neg vb,add_zero,initial,lvl]

#print axioms raised_junction_shore
#print axioms raised_junction_transfer_if_root
end HeZhang.FacialMap.Sphere.Branch222
