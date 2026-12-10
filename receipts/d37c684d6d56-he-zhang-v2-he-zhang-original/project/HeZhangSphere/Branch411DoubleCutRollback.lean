import HeZhangSphere.Branch411RepairedSeam

namespace HeZhang.FacialMap.Sphere.Branch411

open Site Fold Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- Move the exceptional upper face of a modified band to the root shore. -/
def restoreRoot (s : Face G → Bool) (q : Face G) (g : Face G) : Bool :=
  if g = q then s r else s g

/-- A low face on the nonroot shore identifies the actual rhombus of the
repaired potential, including the identities of both changed vertices. -/
theorem Repaired.exception_band {k t f} (rep : Repaired P r k t f) {j s}
    (cut : MissedLevel (G := G) f j s) {g : Face G}
    (gh : height P r (corner g) ≤ 6*(j+1)) (sg : s g = !s r) :
    ∃ p u z, Fan P r p u ∧ Arrival P r p u g z ∧ height P r (corner g) = 6*(j+1) ∧
      (∀ x, level P r x = j → f x = initial P r x + (if x = u ∨ x = z then 1 else 0)) ∧
      (∀ a : Face G, u ∈ a.val → s a = s r) ∧
      (∀ a : Face G, z ∈ a.val → a ≠ g → s a = s r) := by
  have no : s g ≠ s r := by rw [sg]; cases s r <;> decide
  have gr : g ≠ r := fun e => no (congrArg s e)
  have lower := rep.low_shore P r j s cut
  have tiny {x} (l : level P r x < j) : Strict s (s r) x := by
    apply lower
    have le : (level P r x : ℚ) + 1 ≤ j := by exact_mod_cast l
    rcases rep.range P r x with v|v <;> unfold initial at v <;> linarith
  have low {x} (lx : level P r x = j) (fx : f x = initial P r x) : Strict s (s r) x :=
    lower x (by rw [fx]; simp [initial,lx])
  obtain ⟨x,xg,xh⟩ := lower_incident_center P r gr
  have xle : level P r x ≤ j := by unfold level; omega
  have xj : level P r x = j := by
    apply le_antisymm xle
    exact le_of_not_gt (fun xlt => no (tiny xlt g xg))
  rcases rep.band P r j with flat|⟨p,q,u,z,fan,ar,hu,hz,changes⟩
  · exact False.elim (no (low xj (flat x xj) g xg))
  have rootU (a : Face G) (ua : u ∈ a.val) : s a = s r := by
    obtain ⟨v,tv,ta⟩ := common_edge_at_vertex (List.mem_toFinset.mp p.property)
      (List.mem_toFinset.mp a.property) fan.2.1 ua
    have vz : v ≠ z := fun e => ar.leftOld (e ▸ (touch_ends tv).2)
    have uv := touch_adj (List.mem_toFinset.mp p.property) tv
    have vu : v ≠ u := fun e => (G.simple u).2 (e ▸ uv)
    have hp := (arrival_levels P r fan ar).1
    have lv := (arrival_levels P r fan ar).2.2.1 v uv vz
    have vj : level P r v = j := lv.trans (hp.symm.trans hu)
    exact low vj (by simpa [vu,vz] using changes v vj) a (touch_ends ta).2
  have rootZ (a : Face G) (za : z ∈ a.val) (aq : a ≠ q) : s a = s r :=
    rootU _ (other_corners_shared (G.symmetric _ _ ar.across) ar.wedge.1 ar.leftNew za aq)
  have xu : x ≠ u := fun e => no (rootU g (e ▸ xg))
  have xz : x = z := by
    apply Classical.byContradiction
    intro nz
    exact no (low xj (by simpa [xu,nz] using changes x xj) g xg)
  have gq : g = q := by
    apply Classical.byContradiction
    exact fun ne => no (rootZ g (xz ▸ xg) ne)
  subst g
  have hp := (arrival_levels P r fan ar).1
  have hm := height_mod P r (corner p)
  simp only [phase] at hm
  have rise := ar.unitRise
  exact ⟨p,u,z,fan,ar,by omega,changes,rootU,rootZ⟩

/-- After turning back the exceptional face, the same old high vertices
carry a genuine constant-level boundary for the original distance. -/
theorem Repaired.rollback_exception {k t f} (rep : Repaired P r k t f) {j s}
    (cut : MissedLevel (G := G) f j s) {q : Face G}
    (qh : height P r (corner q) ≤ 6*(j+1)) (sq : s q = !s r) :
    BoundaryAt (restoreRoot r s q) (level P r) (j+1) ∧
      highShore P r (restoreRoot r s q) (j+1) = highShore P r s (j+1) := by
  classical
  obtain ⟨p,u,z,fan,ar,qt,changes,rootU,rootZ⟩ := rep.exception_band P r cut qh sq
  have no : s q ≠ s r := by rw [sq]; cases s r <;> decide
  have qr : q ≠ r := fun e => no (congrArg s e)
  let S := restoreRoot r s q
  have root : S r = s r := by simp [S,restoreRoot]
  have on (a : Face G) (aq : a ≠ q) : S a = s a := by simp [S,restoreRoot,aq]
  have flip : S q = s r := by simp [S,restoreRoot]
  have face_low {v} (mem : v ∈ q.val) : level P r v ≤ j+1 := by
    have h := height_of_radius P r mem
    cases b : P.part v <;> simp [phase,b] at h <;> unfold level <;> omega
  have fixed {v} (vl : level P r v = j) (vu : v ≠ u) (vz : v ≠ z) : f v = initial P r v := by
    simpa [vu,vz] using changes v vl
  have level_on_q {v} (mem : v ∈ q.val) (vz : v ≠ z) : level P r v = j+1 := by
    apply le_antisymm (face_low mem)
    apply le_of_not_gt
    intro lo
    have vu : v ≠ u := fun e => ar.leftNew (e ▸ mem)
    have vf : f v < (j : ℚ)+1 := by
      by_cases atJ : level P r v = j
      · rw [fixed atJ vu vz]; simp [initial,atJ]
      · have hn : (level P r v : ℚ)+1 ≤ j := by exact_mod_cast (show level P r v + 1 ≤ j by omega)
        rcases rep.range P r v with eq|eq <;> unfold initial at eq <;> linarith
    exact no (rep.low_shore P r j s cut v vf q mem)
  have level_off_q {v a b} (va : v ∈ (a : Face G).val) (vb : v ∈ (b : Face G).val)
      (aq : a ≠ q) (bq : b ≠ q) (diff : s a ≠ s b) (fl : f v = (j : ℚ)+1) :
      level P r v = j+1 := by
    have vu : v ≠ u := by rintro rfl; exact diff ((rootU a va).trans (rootU b vb).symm)
    have vz : v ≠ z := by rintro rfl; exact diff ((rootZ a va aq).trans (rootZ b vb bq).symm)
    rcases rep.range P r v with eq|eq
    · unfold initial at eq
      exact_mod_cast (show (level P r v : ℚ) = (j : ℚ)+1 by linarith)
    · have vj : level P r v = j := by
        unfold initial at eq
        exact_mod_cast (show (level P r v : ℚ) = j by linarith)
      have fix := fixed vj vu vz
      linarith
  constructor
  · intro e diff
    have lm := side_contains (e := e) (show left G e ∈ sides e by simp [sides])
    have rm := side_contains (e := e) (show right G e ∈ sides e by simp [sides])
    by_cases el : left G e = q
    · have er : right G e ≠ q := fun er => diff (congrArg S (el.trans er.symm))
      have lr : s r ≠ s (right G e) := by simpa [S,restoreRoot,el,er] using diff
      exact ⟨level_on_q (el ▸ lm.1) (fun eq => lr (rootZ _ (eq ▸ rm.1) er).symm),
        level_on_q (el ▸ lm.2) (fun eq => lr (rootZ _ (eq ▸ rm.2) er).symm)⟩
    by_cases er : right G e = q
    · have lr : s (left G e) ≠ s r := by simpa [S,restoreRoot,el,er] using diff
      exact ⟨level_on_q (er ▸ rm.1) (fun eq => lr (rootZ _ (eq ▸ lm.1) el)),
        level_on_q (er ▸ rm.2) (fun eq => lr (rootZ _ (eq ▸ lm.2) el))⟩
    · have old : s (left G e) ≠ s (right G e) := by simpa [S,restoreRoot,el,er] using diff
      obtain ⟨fl,fr⟩ := cut e old
      exact ⟨level_off_q lm.1 rm.1 el er old fl,level_off_q lm.2 rm.2 el er old fr⟩
  · funext v
    by_cases hi : j+1 < level P r v
    · have eq : Strict S (!S r) v ↔ Strict s (!s r) v := by
        constructor <;> intro a g vg
        · simpa [root,on g (fun e => (not_lt_of_ge (face_low (e ▸ vg))) hi)] using a g vg
        · simpa [root,on g (fun e => (not_lt_of_ge (face_low (e ▸ vg))) hi)] using a g vg
      simp [highShore,highPart,S,hi,show
        Strict (restoreRoot r s q) (!restoreRoot r s q r) v ↔ Strict s (!s r) v from eq]
    · simp [highShore,highPart,hi]

end HeZhang.FacialMap.Sphere.Branch411
#print axioms HeZhang.FacialMap.Sphere.Branch411.Repaired.exception_band
#print axioms HeZhang.FacialMap.Sphere.Branch411.Repaired.rollback_exception
