import HeZhangSphere.RelayNight222Concavity
import HeZhangSphere.Takeover222RelayNineSpan

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330 Disk

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- An actual matched relay omission below unequal saddles is
impossible even in the last integer layer below the first saddle. -/
theorem GuardedRelayResidual.no_below_unequal_floors
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    (sep : ¬Disk.AdjacentSquares G)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x))
    {u v w : Fin n} {p t : Face G} (diff : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (unequal : level P r u ≠ level P r v)
    (early : cut.bond.firstLayer < min (level P r u) (level P r v)) : False := by
  obtain ⟨next,hit⟩ := cut.below_first_floor_must_span P r part ac bc cc qa qb qc ra sq none
    sep noThree diff pb tc first second early
  exact unequal (cut.spanningPair next hit).1

/-- The shared-peak construction forces exactly, or its actual matching
omission is at a saddle or peak band, or spans two equal saddle floors. -/
theorem mixed_relay_forces_or_saddle_peak_remainder
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    (sep : ¬Disk.AdjacentSquares G)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x))
    {u v w : Fin n} {p t : Face G} (diff : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w) :
    cfSize G (2*A.length+B.length) ∨
    ∃ cut : GuardedRelayResidual P r A B C u v w p t,
      let k := cut.bond.firstLayer
      let floor := min (level P r u) (level P r v)
      let late := max (level P r u) (level P r v)
      (k+1 = floor ∧ level P r u = level P r v ∧
        ∃ e : Edge G, cut.bond.shore (left G e) ≠ cut.bond.shore (right G e) ∧
          selected P r e ∧ oldEdgeLayer P r e = floor) ∨
      k = floor ∨ (floor < k ∧ k ≤ late) ∨
      (late < k ∧ (6*k < height P r (corner p) ∨
        6*k < height P r (corner t) ∨ k < level P r w)) := by
  rcases mixed_relay_forces_or_before_terminal P r part ac bc cc qa qb qc ra sq sep none
    diff pb tc first second with done | ⟨cut,residual⟩
  · exact .inl done
  refine .inr ⟨cut,?_⟩
  dsimp only
  rcases lt_trichotomy cut.bond.firstLayer (min (level P r u) (level P r v)) with low|same|high
  · obtain ⟨next,hit⟩ := cut.below_first_floor_must_span P r part ac bc cc qa qb qc ra sq none
      sep noThree diff pb tc first second low
    exact .inl ⟨next,(cut.spanningPair next hit).1,hit⟩
  · exact .inr (.inl same)
  · by_cases bounded : cut.bond.firstLayer ≤ max (level P r u) (level P r v)
    · exact .inr (.inr (.inl ⟨high,bounded⟩))
    · exact .inr (.inr (.inr ⟨Nat.lt_of_not_ge bounded,residual.resolve_left bounded⟩))

#print axioms GuardedRelayResidual.no_below_unequal_floors
#print axioms mixed_relay_forces_or_saddle_peak_remainder

end HeZhang.FacialMap.Sphere.Branch222
