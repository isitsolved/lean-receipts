import HeZhangSphere.Takeover222CompleteEntry
import HeZhangSphere.Takeover222CompleteHighProvenance
import HeZhangSphere.RelayNight222UpperComponent

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Branch600 Branch330

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- The residual windows for the constructed relay with recorded moves.
Above both saddle heights by three units, every middle crossing can be
read on the actual arm of the one nonroot component. -/
def RecordedRelayWindows {A B C : List (List (Fin n))}
    {u v w : Fin n} {p t : Face G} (cut : GuardedRelayResidual P r A B C u v w p t) : Prop :=
  let s := cut.bond.shore
  let k := cut.bond.firstLayer
  let floor := min (level P r u) (level P r v)
  let late := max (level P r u) (level P r v)
  let H := 6*k-3
  let D (z : Site G) := H < height P r z
  let whole (z : Site G) := ∀ q, s q = !s r → Via D (corner q) z
  (k+1 = floor ∧ level P r u = level P r v ∧
    ∃ e : Edge G, s (left G e) ≠ s (right G e) ∧ selected P r e ∧ oldEdgeLayer P r e = floor) ∨
  (floor ≤ k ∧ k ≤ late) ∨
  (late < k ∧ (H < height P r (center u) ∨ H < height P r (center v))) ∨
  (height P r (center u) ≤ H ∧ height P r (center v) ≤ H ∧
    (∃ e ∈ cut.bt, s (left G e) ≠ s (right G e) ∧ selected P r e ∧ oldEdgeLayer P r e = k) ∧
    ∃ z, whole z ∧
      ((z = corner p ∧ 6*k < height P r (corner p)) ∨
        (z = corner t ∧ 6*k < height P r (corner t)) ∨
        (z = center w ∧ k < level P r w)))

/-- The remaining balanced quota case with provenance of the actual
simple middle walk and a single nonroot component in the high bands. -/
def RecordedBalancedQuotaRemainder (G : Map n) (A B C : List (List (Fin n))) : Prop :=
  ¬Disk.AdjacentSquares G ∧
  (¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
    largeShore R ∧ largeShore (fun x => !R x)) ∧
  ∃ (P : Bipartition G) (r : Face G), r.val ∈ A ∧ r.val.length = 4 ∧ saddles P r = ∅ ∧
    ∃ (u v w : Fin n) (p t : Face G), u ≠ v ∧ p.val ∈ B ∧ t.val ∈ C ∧
      MixedExit P r u p w ∧ MixedExit P r v t w ∧
      ∃ cut : GuardedRelayResidual P r A B C u v w p t,
        FullRelayRecord P r cut ∧ RecordedRelayWindows P r cut

theorem balanced_quota_exact_or_recorded_relay {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2) :
    cfSize G (2*A.length+B.length) ∨ RecordedBalancedQuotaRemainder G A B C := by
  rcases exact_or_remaining_source_geometry part ac bc cc qa qb qc with done|⟨sep,noThree,P,r,ra,sq,cases⟩
  · exact .inl done
  rcases cases with ⟨q,t,qt,qs,ts,eq⟩|⟨none,common|mixed⟩
  · exact .inl (same_height_integer_exact P r part ac bc cc qa qb qc ra sq qt qs ts eq sep noThree)
  · obtain ⟨v,critical,exit⟩ := common
    exact .inl (common_fractional_exact P r part ac bc cc qa qb qc ra sq none critical exit sep noThree)
  · obtain ⟨u,v,w,p,t,uv,pB,tC,first,second⟩ := mixed
    rcases mixed_relay_forces_or_fully_recorded_bond P r part ac bc cc qa qb qc ra sq sep none uv pB tC
      first second with done|⟨cut,trace⟩
    · exact .inl done
    refine .inr ⟨sep,noThree,P,r,ra,sq,none,u,v,w,p,t,uv,pB,tC,first,second,cut,trace,?_⟩
    let k := cut.bond.firstLayer
    let floor := min (level P r u) (level P r v)
    let late := max (level P r u) (level P r v)
    let H := 6*k-3
    by_cases early : k < floor
    · obtain ⟨next,hit⟩ := cut.below_first_floor_must_span P r part ac bc cc qa qb qc ra sq none
        sep noThree uv pB tC first second early
      exact .inl ⟨next,(cut.spanningPair next hit).1,hit⟩
    by_cases bounded : k ≤ late
    · exact .inr (.inl ⟨le_of_not_gt early,bounded⟩)
    by_cases hu : height P r (center u) ≤ H
    · by_cases hv : height P r (center v) ≤ H
      · have positive : 0 < k := by dsimp [late] at bounded; omega
        have near : H + 2 < 6*k := by dsimp [H]; omega
        have middle := (cut.high_shore_component P r part ac bc cc qa qb qc ra sq none pB tC first second uv hu hv near).1
        exact .inr (.inr (.inr ⟨hu,hv,middle,cut.strictly_before_own_upper_peak P r part ac bc cc
          qa qb qc ra sq none uv pB tC first second hu hv⟩))
      · exact .inr (.inr (.inl ⟨lt_of_not_ge bounded,.inr (lt_of_not_ge hv)⟩))
    · exact .inr (.inr (.inl ⟨lt_of_not_ge bounded,.inl (lt_of_not_ge hu)⟩))

#print axioms balanced_quota_exact_or_recorded_relay

end HeZhang.FacialMap.Sphere.Branch222
