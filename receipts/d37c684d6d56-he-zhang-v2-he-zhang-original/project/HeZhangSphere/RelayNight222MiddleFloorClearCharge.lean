import HeZhangSphere.RelayNight222MiddleFloorClearSeeds

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem relayNight222_low_corner_of_no_full_ear
    {k : ℕ} (noEar : fullEars P r (k+1) = ∅)
    {x : Fin n} (low : level P r x ≤ k) :
    ∃ g : Face G, x ∈ g.val ∧ height P r (corner g) ≤ 6*k := by
  cases col : P.part x
  · obtain ⟨g,xg,gh⟩ := black_has_low_corner P r col
    have mod := height_mod P r (center x)
    simp [phase,col] at mod
    exact ⟨g,xg,by unfold level at low; omega⟩
  · by_contra! absent
    have mod := height_mod P r (center x)
    simp [phase,col] at mod
    have len : height P r (center x)+2 = 6*(k+1) := by
      obtain ⟨L⟩ := link_exists (G := G) x
      have h := absent (L.face 0) (L.incident 0)
      have rad := height_of_radius P r (L.incident 0)
      have modQ := height_mod P r (corner (L.face 0))
      simp [phase,col] at rad modQ
      unfold level at low
      omega
    have ear : FullEar P r (k+1) x := by
      refine ⟨col,len,?_⟩
      intro g xg
      have h := absent g xg
      have rad := height_of_radius P r xg
      have modQ := height_mod P r (corner g)
      simp [phase,col] at rad modQ
      omega
    have mem := (mem_fullEars P r).mpr ear
    simp [noEar] at mem

/-- Clearing nonroot successor seeds preserves the strict high vertices
and hence preserves the first-ring rollback charge. -/
theorem relayNight222_clear_nonroot_rollback_charge
    {s : Face G → Bool} {k : ℕ} (active : Finset (Face G))
    (height' : ∀ g ∈ active, height P r (corner g) = 6*(k+1))
    (opp : ∀ g ∈ active, s g = !s r)
    (impure : ∀ g ∈ active, ∀ x ∈ g.val, k+1 ≤ level P r x → ¬Strict s (!s r) x)
    (noEar : fullEars P r (k+1) = ∅) :
    let s' := relayNight222_clearSeeds s active
    let S (g : Face G) := if 6*k < height P r (corner g) then s g else s r
    let S' (g : Face G) := if 6*k < height P r (corner g) then s' g else s' r
    charge P S' (!S' r) = charge P S (!S r) := by
  classical
  let s' := relayNight222_clearSeeds s active
  let S (g : Face G) := if 6*k < height P r (corner g) then s g else s r
  let S' (g : Face G) := if 6*k < height P r (corner g) then s' g else s' r
  have rootOff : r ∉ active := fun h => by have eq := height' r h; rw [root_height] at eq; omega
  have root : s' r = s r := by simp [s',relayNight222_clearSeeds,rootOff]
  have sRoot : S r = s r := by simp [S,root_height]
  have s'Root : S' r = s r := by simp [S',root_height,root]
  have clash : s r ≠ !s r := by cases s r <;> decide
  have strictEq (x : Fin n) : Strict S' (!S' r) x ↔ Strict S (!S r) x := by
    by_cases xLow : level P r x ≤ k
    · obtain ⟨g,xg,gh⟩ := relayNight222_low_corner_of_no_full_ear P r noEar xLow
      have oldMark : S g = s r := by simp [S,not_lt_of_ge gh]
      have newMark : S' g = s r := by simp [S',not_lt_of_ge gh,root]
      refine ⟨fun strict => (clash ?_).elim,fun strict => (clash ?_).elim⟩
      · exact newMark.symm.trans ((strict g xg).trans (congrArg Bool.not s'Root))
      · exact oldMark.symm.trans ((strict g xg).trans (congrArg Bool.not sRoot))
    · have cornerUp (g : Face G) (xg : x ∈ g.val) : 6*k < height P r (corner g) := by
        have rad := height_of_radius P r xg
        unfold level at xLow
        cases col : P.part x <;> simp [phase,col] at rad <;> omega
      by_cases hit : ∃ g ∈ active, x ∈ g.val
      · obtain ⟨g,gm,xg⟩ := hit
        have offNew : S' g = s r := by simp [S',cornerUp g xg,s',relayNight222_clearSeeds,gm,opp g gm]
        have offOld : ¬Strict S (!S r) x := by
          intro strict
          apply impure g gm x xg (by omega)
          intro f xf
          simpa [S,sRoot,cornerUp f xf] using strict f xf
        exact ⟨fun strict => (clash (offNew.symm.trans ((strict g xg).trans (congrArg Bool.not s'Root)))).elim,
          fun strict => (offOld strict).elim⟩
      · have mark (f : Face G) (xf : x ∈ f.val) : S' f = S f := by
          have off : f ∉ active := fun on => hit ⟨f,on,xf⟩
          simp [S',S,cornerUp f xf,s',relayNight222_clearSeeds,off]
        constructor
        · intro strict f xf
          simpa [mark f xf,s'Root,sRoot] using strict f xf
        · intro strict f xf
          simpa [mark f xf,s'Root,sRoot] using strict f xf
  change charge P S' (!S' r) = charge P S (!S r)
  unfold charge
  simp_rw [strictEq]

#print axioms relayNight222_clear_nonroot_rollback_charge

end HeZhang.FacialMap.Sphere.Branch222
