import HeZhangSphere.Takeover330CompleteRoute
import HeZhangSphere.Takeover330IntegerLow

namespace HeZhang.FacialMap.Sphere.Branch330

open Site Fold Branch600
open private first_suffix_length from HeZhangSphere.Takeover330IntegerLow

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)
variable {t : Face G}
variable {A B C : List (List (Fin n))}

private theorem pure_integer_forcing_or_traced_window
    (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (sep : ¬Disk.AdjacentSquares G)
    {t : Face G} (saddle : 2 ≤ arity P r t) (none : ∀ x, ¬Critical P r (center x)) :
    cfSize G (2*A.length+B.length) ∨
      ∃ (d : PureIntegerRoute P r t A B) (p : PureIntegerCapped d)
        (M : Perfect G) (s : Face G → Bool) (i : Fin (d.top+1)),
      (∀ j, 6*(j.val+1) < height P r (corner t) → ∃ b,
        Fan P r (tail d.orientation (p.path.removed j)) b) ∧
      (∀ j, 6*(j.val+1) = height P r (corner t) →
        tail d.orientation (p.path.removed j) = t) ∧
      (∀ j, 6*(j.val+2) = height P r (corner t) → LastSaddleEntrance P r d (p.path.removed j)) ∧
      p.path.Closed s ∧ (∀ b, ConnectedSide (fun a => s a = b)) ∧
      (∀ b, charge P s b = 0) ∧ (∀ b v, Strict s b v → Strict s b (M.mate v)) ∧
      s r = false ∧ s d.peaks.bPeak = true ∧
      s (tail d.orientation (p.path.removed i)) = true ∧
      s (head d.orientation (p.path.removed i)) = false ∧
      6*(i.val+1) ≤ height P r (corner t) ∧
      (0 < i.val ∨ (height P r (corner t) = 12 ∧ s d.peaks.aPeak = false)) := by
  classical
  obtain ⟨d,lowTrace,saddleTrace,entranceTrace⟩ := pure_integer_route_with_full_trace P r part ac bc cc qa qb qc ra sq sep saddle none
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
  refine .inr ⟨d,p,M,s,i,?_,?_,?_,closed,conn,zero,internal,sr,sp,outT,outH,upper,?_⟩
  · simpa only [p.sameRemoved] using lowTrace
  · simpa only [p.sameRemoved] using saddleTrace
  · simpa only [p.sameRemoved] using entranceTrace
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

/-- Preserve the actual lower fans and saddle port while carrying
the matched omission through the low-window exclusions. -/
theorem pure_integer_forcing_or_full_trace_low_window
    (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (sep : ¬Disk.AdjacentSquares G)
    (saddle : 2 ≤ arity P r t) (none : ∀ x, ¬Critical P r (center x)) :
    cfSize G (2*A.length+B.length) ∨
      ∃ (d : PureIntegerRoute P r t A B) (p : PureIntegerCapped d)
        (M : Perfect G) (s : Face G → Bool) (i : Fin (d.top+1)),
      (∀ j, 6*(j.val+1) < height P r (corner t) → ∃ b,
        Fan P r (tail d.orientation (p.path.removed j)) b) ∧
      (∀ j, 6*(j.val+1) = height P r (corner t) →
        tail d.orientation (p.path.removed j) = t) ∧
      (∀ j, 6*(j.val+2) = height P r (corner t) → LastSaddleEntrance P r d (p.path.removed j)) ∧
      p.path.Closed s ∧ (∀ b, ConnectedSide (fun a => s a = b)) ∧
      (∀ b, charge P s b = 0) ∧ (∀ b v, Strict s b v → Strict s b (M.mate v)) ∧
      s r = false ∧ s d.peaks.bPeak = true ∧
      s (tail d.orientation (p.path.removed i)) = true ∧
      s (head d.orientation (p.path.removed i)) = false ∧
      (0 < i.val ∨ (height P r (corner t) = 12 ∧ s d.peaks.aPeak = false)) ∧
      (6*(i.val+1) = height P r (corner t) ∨ PureIntegerLowCut p s i) := by
  obtain ok | ⟨d,p,M,s,i,lowTrace,saddleTrace,entranceTrace,closed,conn,zero,matching,root,peak,outT,outH,upper,first⟩ :=
    pure_integer_forcing_or_traced_window P r part ac bc cc qa qb qc ra sq sep saddle none
  · exact .inl ok
  refine .inr ⟨d,p,M,s,i,lowTrace,saddleTrace,entranceTrace,closed,conn,zero,matching,root,peak,outT,outH,first,?_⟩
  rcases lt_or_eq_of_le upper with lower|eq
  · right
    obtain ⟨L,lo,hi,split,neg,pos⟩ :=
      p.lower_opened_suffix part ac bc cc qa qb qc ra sq saddle none closed lower
    have bKept := p.lower_keeps_B part ac bc cc qa qb qc ra sq sep saddle none
      closed (conn true) (conn false) (zero true) lower outT outH
    have cut :
        (∀ g, height P r (corner g) < 6*(i.val+1) → s g = false) ∧
        ((∀ g, 6*(i.val+1) < height P r (corner g) → s g = true) ∨
         (6*(i.val+2) = height P r (corner t) ∧ s d.peaks.aPeak = false ∧
           charge P (fun g => decide (6*(i.val+1) < height P r (corner g) ∧ s g = true)) true ≤ -2)) := by
      by_cases last : 6*(i.val+2) = height P r (corner t)
      · obtain ⟨_,_,_,low,_,_⟩ := p.last_lower_missed_shores part ac bc cc qa qb qc ra sq saddle none
          closed (conn true) (conn false) last outT outH
        cases ap : s d.peaks.aPeak
        · exact ⟨low,.inr ⟨last,rfl,p.last_lower_B_cap_charge part ac bc cc qa qb qc ra sq saddle
            none closed (conn true) (conn false) last outT outH ap⟩⟩
        · exact ⟨low,.inl (p.last_lower_all_high_of_A_peak part ac bc cc qa qb qc ra sq saddle
            none closed (conn true) (conn false) last outT outH ap)⟩
      · have mod := height_mod P r (corner t)
        simp [phase] at mod
        have gap : 6*(i.val+2) < height P r (corner t) := by omega
        obtain ⟨_,_,low,high⟩ := p.lower_missed_shores part ac bc cc qa qb qc ra sq none
          closed (conn true) (conn false) gap outT outH
        exact ⟨low,.inl high⟩
    refine ⟨lower,cut.1,bKept,?_,⟨L,lo,hi,split,neg,pos,?_⟩⟩
    · rcases cut.2 with high|cap
      · left
        refine ⟨high,?_⟩
        have later : 0 < i.val := by
          by_contra! first
          have strict := PureIntegerCapped.first_shore_charge_pos P r p part ac bc cc qa qb qc ra sq sep
            saddle none closed root (fun g gh => high g (by omega))
          have z := zero false
          omega
        let b := head d.orientation (p.path.removed i)
        have bCut : height P r (corner b) = 6*(i.val+1) := (L.complete b).mp
          (List.mem_of_mem_head? (by rw [L.first]; simp [b]))
        by_contra noSecond
        have shape (g : Face G) (gh : height P r (corner g) = 6*(i.val+1)) :
            s g = true ↔ g ≠ b := by
          constructor
          · intro yes eq
            exact Bool.false_ne_true (outH.symm.trans (show s b = true from eq ▸ yes))
          · intro ne
            exact Bool.eq_true_of_not_eq_false (fun no => noSecond ⟨g,ne,gh,no⟩)
        have bad := pure_integer_almost_full_lower_negative P r part ac bc cc qa qb qc ra sq
          sep saddle none (by omega : 2 ≤ i.val+1) lower bCut cut.1 high shape
        have z := zero true
        omega
      · exact .inr cap
    · intro i₀
      exact first_suffix_length p part ra closed root i₀ L split neg pos
        (pure_integer_first_layer_card_le_six part ac bc cc qa qb qc ra sq sep saddle none) bKept
  · exact .inl eq

theorem pure_integer_forcing_or_traced_low_window
    (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (sep : ¬Disk.AdjacentSquares G)
    (saddle : 2 ≤ arity P r t) (none : ∀ x, ¬Critical P r (center x)) :
    cfSize G (2*A.length+B.length) ∨
      ∃ (d : PureIntegerRoute P r t A B) (p : PureIntegerCapped d)
        (M : Perfect G) (s : Face G → Bool) (i : Fin (d.top+1)),
      (∀ j, 6*(j.val+1) < height P r (corner t) → ∃ b,
        Fan P r (tail d.orientation (p.path.removed j)) b) ∧
      (∀ j, 6*(j.val+1) = height P r (corner t) →
        tail d.orientation (p.path.removed j) = t) ∧
      p.path.Closed s ∧ (∀ b, ConnectedSide (fun a => s a = b)) ∧
      (∀ b, charge P s b = 0) ∧ (∀ b v, Strict s b v → Strict s b (M.mate v)) ∧
      s r = false ∧ s d.peaks.bPeak = true ∧
      s (tail d.orientation (p.path.removed i)) = true ∧
      s (head d.orientation (p.path.removed i)) = false ∧
      (0 < i.val ∨ (height P r (corner t) = 12 ∧ s d.peaks.aPeak = false)) ∧
      (6*(i.val+1) = height P r (corner t) ∨ PureIntegerLowCut p s i) := by
  rcases pure_integer_forcing_or_full_trace_low_window P r part ac bc cc qa qb qc ra sq sep saddle none
    with ok|⟨d,p,M,s,i,lowTrace,saddleTrace,_,closed,conn,zero,matching,root,peak,outT,outH,first,cut⟩
  · exact .inl ok
  · exact .inr ⟨d,p,M,s,i,lowTrace,saddleTrace,closed,conn,zero,matching,root,peak,outT,outH,first,cut⟩

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.pure_integer_forcing_or_full_trace_low_window

#print axioms HeZhang.FacialMap.Sphere.Branch330.pure_integer_forcing_or_traced_low_window
