import HeZhangSphere.Takeover222CompleteNoOuterSpan
import HeZhangSphere.Takeover222CompleteNoSharedSpan

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600 Branch330

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- A separated upper omission lies immediately below its own peak.
Only a shared peak in the next band permits a spanning omission. -/
theorem GuardedRelayResidual.upper_only_just_below_own_peak
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w) (uv : u ≠ v)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (record : FullRelayRecord P r cut)
    (pastU : height P r (center u) ≤ 6*cut.bond.firstLayer-3)
    (pastV : height P r (center v) ≤ 6*cut.bond.firstLayer-3)
    (above : max (level P r u) (level P r v) < cut.bond.firstLayer)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x)) :
    let k := cut.bond.firstLayer
    let s := cut.bond.shore
    let D (z : Site G) := 6*k-3 < height P r z
    let whole (z : Site G) := ∀ g, s g = !s r → Via D (corner g) z
    (whole (corner p) ∧ height P r (corner p) = 6*(k+1)) ∨
    (whole (corner t) ∧ height P r (corner t) = 6*(k+1)) ∨
    (whole (center w) ∧ level P r w = k+1) := by
  dsimp only
  let k := cut.bond.firstLayer
  have pos : 0 < k := by omega
  have near : 6*k-3+2 < 6*k := by omega
  obtain ⟨a,b,c,d,edges⟩ := record.withdrawals P r
  rcases cut.upper_adjacent_peak_or_spanning P r part ac bc cc qa qb qc ra sq none pb tc
    first second uv edges pastU pastV above noThree with span|pLast|tLast|wLast
  · obtain ⟨e,diff,old,layer⟩ := span
    have later : k < oldEdgeLayer P r e := by omega
    obtain ⟨z,whole,whereAt⟩ := cut.strictly_before_own_upper_peak P r part ac bc cc qa qb qc ra sq none
      uv pb tc first second pastU pastV
    rcases whereAt with ⟨rfl,pHigh⟩|⟨rfl,tHigh⟩|⟨rfl,wHigh⟩
    · exact (cut.no_spanning_outer_band P r part ac bc cc qa qb qc ra sq none pb tc first second uv
        record pastU pastV near above (.inl rfl) whole diff old later).elim
    · exact (cut.no_spanning_outer_band P r part ac bc cc qa qb qc ra sq none pb tc first second uv
        record pastU pastV near above (.inr rfl) whole diff old later).elim
    · refine .inr (.inr ⟨whole,?_⟩)
      apply le_antisymm _ (by omega)
      by_contra! more
      exact cut.no_spanning_shared_below_peak P r part ac bc cc qa qb qc ra sq none pb tc
        first second uv record pastU pastV near above whole diff old later (by omega)
  · exact .inl pLast
  · exact .inr (.inl tLast)
  · obtain ⟨whole,peak,_⟩ := wLast
    exact .inr (.inr ⟨whole,by unfold level; omega⟩)

/-- At heights separated from both saddles, only the immediately
preceding peak band survives the ordinary-band exclusions. -/
def RelayTerminalWindows {A B C : List (List (Fin n))} {u v w : Fin n} {p t : Face G}
    (cut : GuardedRelayResidual P r A B C u v w p t) : Prop :=
  let s := cut.bond.shore
  let k := cut.bond.firstLayer
  let floor := min (level P r u) (level P r v)
  let late := max (level P r u) (level P r v)
  let H := 6*k-3
  let D (z : Site G) := H < height P r z
  let whole (z : Site G) := ∀ g, s g = !s r → Via D (corner g) z
  (k+1 = floor ∧ level P r u = level P r v ∧
    ∃ e : Edge G, s (left G e) ≠ s (right G e) ∧ selected P r e ∧ oldEdgeLayer P r e = floor) ∨
  (floor ≤ k ∧ k ≤ late) ∨
  (late < k ∧ (H < height P r (center u) ∨ H < height P r (center v))) ∨
  (height P r (center u) ≤ H ∧ height P r (center v) ≤ H ∧
    ((whole (corner p) ∧ height P r (corner p) = 6*(k+1)) ∨
      (whole (corner t) ∧ height P r (corner t) = 6*(k+1)) ∨
      (whole (center w) ∧ level P r w = k+1)))

def BalancedQuotaTerminalWindows (G : Map n) (A B C : List (List (Fin n))) : Prop :=
  ¬Disk.AdjacentSquares G ∧
  (¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
    largeShore R ∧ largeShore (fun x => !R x)) ∧
  ∃ (P : Bipartition G) (r : Face G), r.val ∈ A ∧ r.val.length = 4 ∧ saddles P r = ∅ ∧
    ∃ (u v w : Fin n) (p t : Face G), u ≠ v ∧ p.val ∈ B ∧ t.val ∈ C ∧
      MixedExit P r u p w ∧ MixedExit P r v t w ∧
      ∃ cut : GuardedRelayResidual P r A B C u v w p t,
        FullRelayRecord P r cut ∧ RelayTerminalWindows P r cut

theorem balanced_quota_exact_or_terminal_windows {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2) :
    cfSize G (2*A.length+B.length) ∨ BalancedQuotaTerminalWindows G A B C := by
  rcases balanced_quota_exact_or_recorded_relay part ac bc cc qa qb qc with done|rest
  · exact .inl done
  obtain ⟨sep,noThree,P,r,ra,sq,none,u,v,w,p,t,uv,pB,tC,first,second,cut,trace,windows⟩ := rest
  refine .inr ⟨sep,noThree,P,r,ra,sq,none,u,v,w,p,t,uv,pB,tC,first,second,cut,trace,?_⟩
  rcases windows with low|saddle|near|⟨hu,hv,_,_⟩
  · exact .inl low
  · exact .inr (.inl saddle)
  · exact .inr (.inr (.inl near))
  · change height P r (center u) ≤ 6*cut.bond.firstLayer-3 at hu
    change height P r (center v) ≤ 6*cut.bond.firstLayer-3 at hv
    have positive : 0 < cut.bond.firstLayer := by
      obtain ⟨e,_,_,old,layer,_⟩ := cut.bond.firstCrossings true
      unfold oldEdgeLayer at layer
      unfold selected at old
      omega
    have above : max (level P r u) (level P r v) < cut.bond.firstLayer := by
      unfold level
      omega
    exact .inr (.inr (.inr ⟨hu,hv,cut.upper_only_just_below_own_peak P r part ac bc cc qa qb qc ra sq
      none pB tC first second uv trace hu hv above noThree⟩))

#print axioms GuardedRelayResidual.upper_only_just_below_own_peak
#print axioms balanced_quota_exact_or_terminal_windows

end HeZhang.FacialMap.Sphere.Branch222
