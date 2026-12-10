import HeZhangSphere.Takeover222CompleteBlackTerminal

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600 Branch330
open private RelayBond.bounded_or_crosses_next from HeZhangSphere.Takeover222CompleteUpperEntry

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- The actual support has no matched omission whose first old layer
lies above both fractional saddles with room for the frontier spokes. -/
theorem GuardedRelayResidual.no_separated_upper_bond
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
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x)) : False := by
  let k := cut.bond.firstLayer
  have pos : 0 < k := by
    obtain ⟨e,_,_,old,layer,_⟩ := cut.bond.firstCrossings true
    change max (level P r (src G e)) (level P r (dst G e)) = k at layer
    unfold selected at old
    omega
  have near : 6*k-3+2 < 6*k := by omega
  have above : max (level P r u) (level P r v) < k := by unfold level; omega
  obtain ⟨a,b,c,d,edges⟩ := record.withdrawals P r
  have excludeSpan (e : Edge G) (diff : cut.bond.shore (left G e) ≠ cut.bond.shore (right G e))
      (old : selected P r e) (layer : oldEdgeLayer P r e = k+1) : False := by
    have later : k < oldEdgeLayer P r e := by omega
    obtain ⟨z,whole,whereAt⟩ := cut.strictly_before_own_upper_peak P r part ac bc cc qa qb qc ra sq none
      uv pb tc first second pastU pastV
    rcases whereAt with ⟨rfl,pHigh⟩|⟨rfl,tHigh⟩|⟨rfl,wHigh⟩
    · exact cut.no_spanning_outer_band P r part ac bc cc qa qb qc ra sq none pb tc first second uv
        record pastU pastV near above (.inl rfl) whole diff old later
    · exact cut.no_spanning_outer_band P r part ac bc cc qa qb qc ra sq none pb tc first second uv
        record pastU pastV near above (.inr rfl) whole diff old later
    · by_cases last : level P r w = k+1
      · exact cut.no_spanning_shared_at_peak P r part ac bc cc qa qb qc ra sq none pb tc first second uv
          record pastU pastV near above whole diff old layer last
      · exact cut.no_spanning_shared_below_peak P r part ac bc cc qa qb qc ra sq none pb tc
          first second uv record pastU pastV near above whole diff old later (by omega)
  have bounded := (RelayBond.bounded_or_crosses_next P r cut.bond).resolve_right (by
    rintro ⟨e,diff,old,layer⟩
    exact excludeSpan e diff old layer)
  rcases cut.upper_adjacent_peak_or_spanning P r part ac bc cc qa qb qc ra sq none pb tc
    first second uv edges pastU pastV above noThree with ⟨e,diff,old,layer⟩|⟨whole,top⟩|⟨whole,top⟩|⟨whole,top,neighbors⟩
  · exact excludeSpan e diff old layer
  · exact cut.no_bounded_outer_terminal P r part ac bc cc qa qb qc ra sq none pb tc first second uv
      record pastU pastV above (.inl rfl) top whole bounded
  · exact cut.no_bounded_outer_terminal P r part ac bc cc qa qb qc ra sq none pb tc first second uv
      record pastU pastV above (.inr rfl) top whole bounded
  · exact cut.no_bounded_black_terminal P r part ac bc cc qa qb qc ra sq none pb tc first second uv
      record pastU pastV above top neighbors whole bounded

/-- All separated upper matched omissions have been excluded on the
exact ordered relay candidate. -/
def RelaySaddleWindows {A B C : List (List (Fin n))} {u v w : Fin n} {p t : Face G}
    (cut : GuardedRelayResidual P r A B C u v w p t) : Prop :=
  let s := cut.bond.shore
  let k := cut.bond.firstLayer
  let floor := min (level P r u) (level P r v)
  let late := max (level P r u) (level P r v)
  let H := 6*k-3
  (k+1 = floor ∧ level P r u = level P r v ∧
    ∃ e : Edge G, s (left G e) ≠ s (right G e) ∧ selected P r e ∧ oldEdgeLayer P r e = floor) ∨
  (floor ≤ k ∧ k ≤ late) ∨
  (late < k ∧ (H < height P r (center u) ∨ H < height P r (center v)))

def BalancedQuotaSaddleWindows (G : Map n) (A B C : List (List (Fin n))) : Prop :=
  ¬Disk.AdjacentSquares G ∧
  (¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
    largeShore R ∧ largeShore (fun x => !R x)) ∧
  ∃ (P : Bipartition G) (r : Face G), r.val ∈ A ∧ r.val.length = 4 ∧ saddles P r = ∅ ∧
    ∃ (u v w : Fin n) (p t : Face G), u ≠ v ∧ p.val ∈ B ∧ t.val ∈ C ∧
      MixedExit P r u p w ∧ MixedExit P r v t w ∧
      ∃ cut : GuardedRelayResidual P r A B C u v w p t,
        FullRelayRecord P r cut ∧ RelaySaddleWindows P r cut

theorem balanced_quota_exact_or_saddle_windows {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2) :
    cfSize G (2*A.length+B.length) ∨ BalancedQuotaSaddleWindows G A B C := by
  rcases balanced_quota_exact_or_terminal_windows part ac bc cc qa qb qc with done|rest
  · exact .inl done
  obtain ⟨sep,noThree,P,r,ra,sq,none,u,v,w,p,t,uv,pb,tc,first,second,cut,record,windows⟩ := rest
  refine .inr ⟨sep,noThree,P,r,ra,sq,none,u,v,w,p,t,uv,pb,tc,first,second,cut,record,?_⟩
  rcases windows with before|between|adjacent|⟨hu,hv,_⟩
  · exact .inl before
  · exact .inr (.inl between)
  · exact .inr (.inr adjacent)
  · exact (cut.no_separated_upper_bond P r part ac bc cc qa qb qc ra sq none pb tc first second uv
      record hu hv noThree).elim

#print axioms GuardedRelayResidual.no_separated_upper_bond
#print axioms balanced_quota_exact_or_saddle_windows

end HeZhang.FacialMap.Sphere.Branch222
