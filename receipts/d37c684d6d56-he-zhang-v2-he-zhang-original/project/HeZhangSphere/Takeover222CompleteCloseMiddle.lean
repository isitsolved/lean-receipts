import HeZhangSphere.Takeover222CompleteCloseUpper

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330
open private high_join from HeZhangSphere.Takeover222CompleteHighProvenance

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- At the first integer band after the early saddle, the actual
saddle entry keeps the entire nonroot shore in one high component. -/
theorem GuardedRelayResidual.nonroot_component_after_early_saddle_at
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (diff : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (entries : RelaySaddleEntries P r u v w p t cut.ab cut.ca)
    (ordered : height P r (center u) ≤ height P r (center v))
    (pastU : height P r (center u) ≤ 6*cut.bond.firstLayer-2) :
    let k := cut.bond.firstLayer
    let s := cut.bond.shore
    let D (z : Site G) := 6*k-2 < height P r z
    (∀ q, s q = !s r → Via D (corner q) (corner p)) ∧ s t = s r ∨
    (s p = s r ∧ ∃ z, (z = corner t ∨ z = center w) ∧
      ∀ q, s q = !s r → Via D (corner q) z) := by
  let k := cut.bond.firstLayer
  let s := cut.bond.shore
  let D (z : Site G) := 6*k-2 < height P r z
  change (∀ q, s q = !s r → Via D (corner q) (corner p)) ∧ s t = s r ∨ _
  obtain ⟨cover,pt,pw,_⟩ := mixed_high_regions_after P r part ac bc cc qa qb qc ra sq none pb tc
    first second diff ordered pastU
  obtain ⟨e,_,eh,old,band,_⟩ := cut.bond.firstCrossings (s r)
  let q₀ := head P e
  have hq₀ : s q₀ = !s r := eh
  have positive : 0 < k := by
    change oldEdgeLayer P r e = k at band
    unfold oldEdgeLayer at band
    unfold selected at old
    omega
  have qHigh : D (corner q₀) := by
    have qAt : q₀ ∈ sides e := by rw [main_sides P]; simp [q₀]
    have qh := selected_at_height P r old qAt
    change height P r (corner q₀) = 6*oldEdgeLayer P r e at qh
    rw [band] at qh
    dsimp [D]
    omega
  have all {z : Site G} (dest : Via D (corner q₀) z) (q : Face G) (hq : s q = !s r) :
      Via D (corner q) z :=
    high_join (cut.nonroot_joined_above_stop_bridge P r sq diff first second entries hq hq₀) dest
  have off {q : Face G} (bad : ¬s q = !s r) : s q = s r := by
    cases rt : s r <;> cases side : s q <;> simp_all
  rcases cover _ qHigh with atP|atT|atW
  · exact .inl ⟨all atP,off (fun h => pt (via_symm (all atP t h)))⟩
  · exact .inr ⟨off (fun h => pt (all atT p h)),corner t,.inl rfl,all atT⟩
  · exact .inr ⟨off (fun h => pw (all atW p h)),center w,.inr rfl,all atW⟩

#print axioms GuardedRelayResidual.nonroot_component_after_early_saddle_at

end HeZhang.FacialMap.Sphere.Branch222
