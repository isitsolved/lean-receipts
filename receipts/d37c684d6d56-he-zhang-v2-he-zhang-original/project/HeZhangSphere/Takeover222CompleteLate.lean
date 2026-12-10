import HeZhangSphere.Takeover222CompleteLateWhiteFinal
import HeZhangSphere.Takeover222CompleteBandedOuter
import HeZhangSphere.RelayNight222MiddleOuter

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- An actual omission cannot have its first withdrawal at the
strictly later saddle floor. -/
theorem GuardedRelayResidual.no_strict_late_first
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x))
    {u v w : Fin n} {p t : Face G} (different : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (source : RelayNight222Sources P r u v cut) (full : FullRelayRecord P r cut)
    (entries : RelaySaddleEntries P r u v w p t cut.ab cut.ca)
    {outerP outerT innerU innerV : ℕ → Option (Edge G)}
    (record : ∀ e ∈ cut.bt, RelayNight222MiddleTrace P r u v w p t outerP outerT innerU innerV e)
    (startP : RelayNight222OuterStart P r u w p outerP) (startT : RelayNight222OuterStart P r v w t outerT)
    (starts : RelayNight222SharedStarts P r (classColor A B) 1 2 u v w innerU innerV)
    (inner : RelayNight222InnerSeed P r v w innerV)
    (early : level P r u < cut.bond.firstLayer) (late : cut.bond.firstLayer = level P r v) : False := by
  let k := cut.bond.firstLayer
  let H := 6*k-2
  have ordered : height P r (center u) ≤ height P r (center v) := by
    unfold level at early late
    omega
  have past : height P r (center u) ≤ H := by
    have residue := height_mod P r (center u)
    dsimp [H]
    unfold level at early
    cases color : P.part u <;> simp [phase,color] at residue <;> omega
  have near : H < 6*k := by dsimp [H]; omega
  rcases cut.nonroot_component_after_early_saddle_at P r part ac bc cc qa qb qc ra sq none
      different pb tc first second entries ordered past with ⟨outer,_⟩|⟨_,mother⟩
  · have top := cut.ordinary_early_outer_cut_is_adjacent P r part ac bc cc qa qb qc ra sq none
      noThree different pb tc first second source record (startP.plan P r) early late.le past near outer
    exact cut.no_bounded_early_outer_terminal_at P r part ac bc cc qa qb qc ra sq none
      pb tc first second different full source.movesC early late.le past near top outer
  · cases color : P.part v
    · rcases second.fractionalArm with short|long
      · exact cut.no_short_late_mother_cut P r part ac bc cc qa qb qc ra sq none noThree
          different pb tc first second short source record startT early late past near mother
      · have find : ∃ q, Third P r q v := by
          cases second.port with
          | third _ _ _ _ third _ _ _ _ => exact ⟨_,third⟩
          | twoThirds two _ _ _ _ _ _ =>
            have cross := P.cross _ _ two.across
            simp [color,two.fan.1] at cross
        obtain ⟨q,third⟩ := find
        exact cut.no_long_third_late_mother_cut P r part ac bc cc qa qb qc ra sq none noThree
          different pb tc first second third source record startT starts early late (upper_arm_floor P r long)
          past near mother
    · exact cut.no_white_late_mother_cut P r part ac bc cc qa qb qc ra sq none noThree
        different pb tc first second color source record startT inner early late past near mother

#print axioms GuardedRelayResidual.no_strict_late_first

end HeZhang.FacialMap.Sphere.Branch222
