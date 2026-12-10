import HeZhangSphere.Branch222
import HeZhangSphere.Branch222RaisedPeak
import HeZhangSphere.Takeover222CompleteTerminal
import HeZhangSphere.Takeover222CompleteConcavity
import HeZhangSphere.RelayNight222Remaining

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Seam Branch600 Branch330

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- The half repair of a square core has no actual matched omission. -/
theorem square_core_no_matched_bond {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) {q t : Face G}
    (qt : q ≠ t) (qs : 2 ≤ arity P r q) (ts : 2 ≤ arity P r t)
    (d : SameHeightHalfRepairCase P r q t) (rep : RankedSquareHalfRepair P r A B d)
    (sep : ¬Disk.AdjacentSquares G)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x))
    (bond : RelayBond P r A B C rep.potential rep.downB.edges
      (rep.upB.edges ++ rep.upC.edges) rep.downC.edges (d.layer+1)) :
    False := by
  have range := rep.first_layer_range P r part ac bc cc ra qs bond
  rcases lt_or_eq_of_le range.2 with lower|top
  · rcases rep.lower_matching_residual P r part ac bc cc ra sq qt qs ts bond lower with bounded|span
    · have bounds (e : Edge G) (ec : BondEdge bond.shore e) :
          level P r (src G e) ≤ bond.firstLayer ∧ level P r (dst G e) ≤ bond.firstLayer :=
        ⟨(bounded.1 e ec).1.2,(bounded.1 e ec).2.2⟩
      obtain ⟨interior,_,_,_,_,_,negative,_⟩ := square_core_interior_nine P r part ac bc cc qa qb qc ra sq qt qs ts
        d rep sep noThree bond lower bounds
      have enough := square_core_original_difference_ge_two P r part ac bc cc qa qb qc ra sq qt qs ts
        d sep noThree (by omega : 2 ≤ bond.firstLayer+1) interior.le
      change 2 ≤ -charge P (fun g : Face G => decide (6*(bond.firstLayer+1) ≤ height P r (corner g))) true at enough
      omega
    · obtain ⟨e,et,eh,old,band,_⟩ := span.2 true
      have diff : bond.shore (tail P e) ≠ bond.shore (head P e) := by simp [et,eh]
      have cross : BondEdge bond.shore e := by
        cases co : P.part (src G e) <;> simpa [BondEdge,tail,head,co,ne_comm] using diff
      exact square_core_no_spanning_bond P r part ac bc cc ra sq qt qs ts d rep bond span.1 cross old band
  · exact square_core_no_terminal_bond P r part ac bc cc qa qb qc ra sq qt qs ts d rep bond top

/-- The entire same-height double integer saddle case attains the
balanced complete-forcing budget. -/
theorem same_height_integer_exact {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) {q t : Face G}
    (qt : q ≠ t) (qs : 2 ≤ arity P r q) (ts : 2 ≤ arity P r t)
    (eq : height P r (corner q) = height P r (corner t)) (sep : ¬Disk.AdjacentSquares G)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x)) :
    cfSize G (2*A.length+B.length) := by
  rcases same_height_integer_exact_or_ranked_bonds P r part ac bc cc qa qb qc ra sq sep noThree
    qs ts qt eq with done|⟨d,⟨rep,⟨bond⟩⟩,_⟩
  · exact done
  · exact False.elim (square_core_no_matched_bond P r part ac bc cc qa qb qc ra sq qt qs ts d rep sep noThree bond)

/-- The remaining balanced quota only involves the shared fractional
peak. A lower omission must span two equal saddle floors. An
upper omission must occur before an applicable peak threshold. -/
def BalancedQuotaRemainder (G : Map n) (A B C : List (List (Fin n))) : Prop :=
  ¬Disk.AdjacentSquares G ∧
  (¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧ largeShore R ∧ largeShore (fun x => !R x)) ∧
  ∃ (P : Bipartition G) (r : Face G), r.val ∈ A ∧ r.val.length = 4 ∧ saddles P r = ∅ ∧
    ∃ (u v w : Fin n) (p t : Face G), u ≠ v ∧ p.val ∈ B ∧ t.val ∈ C ∧
      MixedExit P r u p w ∧ MixedExit P r v t w ∧
      ∃ cut : GuardedRelayResidual P r A B C u v w p t,
        let k := cut.bond.firstLayer
        let floor := min (level P r u) (level P r v)
        let late := max (level P r u) (level P r v)
        (k+1 = floor ∧ level P r u = level P r v ∧
          ∃ e : Edge G, cut.bond.shore (left G e) ≠ cut.bond.shore (right G e) ∧
            selected P r e ∧ oldEdgeLayer P r e = floor) ∨
        k = floor ∨ (floor < k ∧ k ≤ late) ∨
        (late < k ∧ (6*k < height P r (corner p) ∨
          6*k < height P r (corner t) ∨ k < level P r w))

theorem balanced_quota_exact_or_refined_remainder {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2) :
    cfSize G (2*A.length+B.length) ∨ BalancedQuotaRemainder G A B C := by
  rcases exact_or_remaining_source_geometry part ac bc cc qa qb qc with done|⟨sep,noThree,P,r,ra,sq,cases⟩
  · exact .inl done
  rcases cases with ⟨q,t,qt,qs,ts,eq⟩|⟨none,common|mixed⟩
  · exact .inl (same_height_integer_exact P r part ac bc cc qa qb qc ra sq qt qs ts eq sep noThree)
  · obtain ⟨v,critical,exit⟩ := common
    exact .inl (common_fractional_exact P r part ac bc cc qa qb qc ra sq none critical exit sep noThree)
  · obtain ⟨u,v,w,p,t,uv,pB,tC,first,second⟩ := mixed
    rcases mixed_relay_forces_or_saddle_peak_remainder P r part ac bc cc qa qb qc ra sq
        none sep noThree uv pB tC first second with done|⟨cut,window⟩
    · exact .inl done
    · exact .inr ⟨sep,noThree,P,r,ra,sq,none,u,v,w,p,t,uv,pB,tC,first,second,cut,window⟩

#print axioms square_core_no_matched_bond
#print axioms same_height_integer_exact
#print axioms balanced_quota_exact_or_refined_remainder

end HeZhang.FacialMap.Sphere.Branch222
