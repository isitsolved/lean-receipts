import HeZhangSphere.Branch330IntegerResidual
import HeZhangSphere.Branch330IntegerRootFrame
import HeZhangSphere.Branch330IntegerLargeCapCut
import HeZhangSphere.Split330IntegerHighExclude

namespace HeZhang.FacialMap.Sphere.Branch330

open Site Fold Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)
variable {A B C : List (List (Fin n))}

/-- The actual capped route gives the target edge budget. Any
remaining matched bond crosses a selected section no higher than the
double saddle. A first-section crossing can remain only when the
saddle is on the second original level. -/
theorem pure_integer_forcing_or_saddle_window
    (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (sep : ¬Disk.AdjacentSquares G)
    {t : Face G} (saddle : 2 ≤ arity P r t) (none : ∀ x, ¬Critical P r (center x)) :
    cfSize G (2*A.length+B.length) ∨
      ∃ (d : PureIntegerRoute P r t A B) (p : PureIntegerCapped d)
        (M : Perfect G) (s : Face G → Bool) (i : Fin (d.top+1)),
      p.path.Closed s ∧ (∀ b, ConnectedSide (fun a => s a = b)) ∧
      (∀ b, charge P s b = 0) ∧ (∀ b v, Strict s b v → Strict s b (M.mate v)) ∧
      s r = false ∧ s d.peaks.bPeak = true ∧
      s (tail d.orientation (p.path.removed i)) = true ∧
      s (head d.orientation (p.path.removed i)) = false ∧
      6*(i.val+1) ≤ height P r (corner t) ∧
      (0 < i.val ∨ (height P r (corner t) = 12 ∧ s d.peaks.aPeak = false)) := by
  classical
  obtain ⟨d⟩ := pure_integer_route P r part ac bc cc qa qb qc ra sq sep saddle none
  obtain ⟨p⟩ := d.capped part ac bc cc qa qb qc ra sq sep saddle none
  by_cases force : forcing G (primalEdges G p.path.edgeSet)
  · have feasible : cfSize G p.path.edgeSet.card := by
      refine ⟨_,p.path.edgeSet.nodup_toList.map (fun _ _ h => Subtype.ext (Subtype.ext h)),
        (by simp [primalEdges]),?_,force⟩
      intro e he
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp he
      exact ⟨a.property,adjacent G a.val⟩
    have upper := p.path.cost
    have lower := forcing_budget_lower part ac bc cc feasible
    exact .inl ((show p.path.edgeSet.card = 2*A.length+B.length by have := d.cost; omega) ▸ feasible)
  obtain ⟨M,s,i,closed,conn,zero,internal,sr,sp,outT,outH⟩ :=
    p.crossing_of_not_forcing part ac bc cc qa qb qc ra sq sep saddle none force
  have upper := p.balanced_crossing_at_or_below_saddle part ac bc cc qa qb qc ra sq none saddle closed
    (conn true) (conn false) (zero true) outT outH
  refine .inr ⟨d,p,M,s,i,closed,conn,zero,internal,sr,sp,outT,outH,upper,?_⟩
  by_cases later : 0 < i.val
  · exact .inl later
  right
  have after := pure_integer_saddle_after_first P r part ac bc cc qa qb qc ra sq sep none saddle
  have tm := height_mod P r (corner t)
  simp [phase] at tm
  have high_or_small : (∀ g, 6 < height P r (corner g) → s g = true) ∨
      (height P r (corner t) = 12 ∧ s d.peaks.aPeak = false) := by
    by_cases close : height P r (corner t) = 12
    · cases ap : s d.peaks.aPeak
      · exact .inr ⟨close,rfl⟩
      · left
        have last : 6*(i.val+2) = height P r (corner t) := by omega
        have below := p.last_lower_all_high_of_A_peak part ac bc cc qa qb qc ra sq saddle none
          closed (conn true) (conn false) last outT outH ap
        intro g gh
        exact below g (by omega)
    · left
      have gap : 6*(i.val+2) < height P r (corner t) := by omega
      obtain ⟨_,_,_,upperShore⟩ :=
        p.lower_missed_shores part ac bc cc qa qb qc ra sq none closed (conn true) (conn false) gap outT outH
      intro g gh
      exact upperShore g (by omega)
  rcases high_or_small with high|small
  · have clash := PureIntegerCapped.first_shore_charge_pos P r p part ac bc cc qa qb qc ra sq sep
      saddle none closed sr high
    rw [zero false] at clash
    omega
  · exact small

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.pure_integer_forcing_or_saddle_window
