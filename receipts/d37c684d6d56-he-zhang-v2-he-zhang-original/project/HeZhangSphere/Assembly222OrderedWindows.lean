import HeZhangSphere.Assembly222OrderedCandidate
import HeZhangSphere.Takeover222CompleteEntry
import HeZhangSphere.Takeover222CompleteLate
import HeZhangSphere.Takeover222CompleteEarlyWhiteFinal
import HeZhangSphere.RelayNight222MiddleFloorDoubleFinal
import HeZhangSphere.RelayNight222MiddleFloorWhiteBounded
import HeZhangSphere.Assembly222HeightBound

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330

variable {n : ℕ} {G : Map n}

/-- A crossed old edge exists on the original layer immediately
following the first withdrawal. -/
def CrossesFirstSuccessor {A B C : List (List (Fin n))} {P : Bipartition G} {r : Face G}
    {u v w : Fin n} {p t : Face G} (cut : GuardedRelayResidual P r A B C u v w p t) : Prop :=
  ∃ e : Edge G, cut.bond.shore (left G e) ≠ cut.bond.shore (right G e) ∧
    selected P r e ∧ oldEdgeLayer P r e = cut.bond.firstLayer+1

/-- Every remaining matched omission on the actual ordered candidate
starts at its first saddle floor and crosses an outer source withdrawal. -/
def FirstSaddleOmission (P : Bipartition G) (r : Face G)
    {A B C : List (List (Fin n))} (u v w : Fin n) (p t : Face G) : Prop :=
  level P r u ≤ level P r v ∧
  (level P r u = level P r v → P.part u = true → P.part v = true) ∧
  ∃ cut : GuardedRelayResidual P r A B C u v w p t,
    Nonempty (RelayNight222Sources P r u v cut) ∧ FullRelayRecord P r cut ∧
    RelaySaddleEntries P r u v w p t cut.ab cut.ca ∧
    RelayNight222SourceOrigins P r (A := A) (B := B) u v w p t cut.va cut.vc cut.ab cut.bt cut.ca ∧
    (∃ outerP outerT innerU innerV,
      (∀ e ∈ cut.bt, RelayNight222MiddleTrace P r u v w p t outerP outerT innerU innerV e) ∧
      RelayNight222OuterStart P r u w p outerP ∧ RelayNight222OuterStart P r v w t outerT ∧
      RelayNight222SharedStarts P r (classColor A B) 1 2 u v w innerU innerV ∧
      RelayNight222InnerSeed P r u w innerU ∧ RelayNight222InnerSeed P r v w innerV) ∧
    (cut.bond.firstLayer = level P r u ∧ RelayNight222FirstWindow P r cut ∧
      level P r u = level P r v ∧ P.part u = false ∧ P.part v = true ∧ CrossesFirstSuccessor cut)

private theorem first_saddle_omission {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (P : Bipartition G) (r : Face G) (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    (sep : ¬Disk.AdjacentSquares G)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x))
    {u v w : Fin n} {p t : Face G} (different : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (omission : OrderedRelayWithInnerSeeds P r (A := A) (B := B) (C := C) u v w p t) :
    FirstSaddleOmission P r (A := A) (B := B) (C := C) u v w p t := by
  obtain ⟨order,colorOrder,cut,⟨source⟩,full,entries,origins,
    ⟨a,b,c,d,trace,startP,startT,innerStarts,seedU,seedV⟩,window⟩ := omission
  refine ⟨order,colorOrder,cut,⟨source⟩,full,entries,origins,
    ⟨a,b,c,d,trace,startP,startT,innerStarts,seedU,seedV⟩,?_⟩
  rcases window with ⟨firstAt,withdrawal,notBothBlack,notEarlyBlack⟩|⟨early,late⟩
  · refine ⟨firstAt,withdrawal,?_⟩
    have frontier :
        (∀ e : Edge G, cut.bond.shore (left G e) ≠ cut.bond.shore (right G e) →
          level P r (src G e) ≤ cut.bond.firstLayer ∧
          level P r (dst G e) ≤ cut.bond.firstLayer) ∨ CrossesFirstSuccessor cut := by
      by_cases crosses : CrossesFirstSuccessor cut
      · exact .inr crosses
      · left
        intro e cross
        have noOld (d : Edge G) (dCross : cut.bond.shore (left G d) ≠ cut.bond.shore (right G d))
            (old : selected P r d) : oldEdgeLayer P r d ≠ cut.bond.firstLayer+1 :=
          fun layer => crosses ⟨d,dCross,old,layer⟩
        obtain ⟨srcLow,dstLow⟩ := cut.bond.bound_of_no_old_at P r (Nat.lt_succ_self _) noOld cross
        exact ⟨Nat.lt_succ_iff.mp srcLow,Nat.lt_succ_iff.mp dstLow⟩
    rcases order.lt_or_eq with less|same
    · have color : P.part u = true := by
        cases hue : P.part u
        · exact (notEarlyBlack ⟨less,hue⟩).elim
        · rfl
      exact (cut.no_unequal_first_white_outer_source_cut P r part ac bc cc qa qb qc ra sq none
        noThree different pb tc first second color source trace startP startT innerStarts seedU firstAt less).elim
    · have lateAt : cut.bond.firstLayer = level P r v := firstAt.trans same
      cases color : P.part u
      · cases other : P.part v
        · exact (notBothBlack ⟨same,color,other⟩).elim
        · have third : ∃ q : Face G, Third P r q u := by
            cases first.port with
            | third _ _ _ _ third _ _ _ _ => exact ⟨_,third⟩
            | twoThirds two _ _ _ _ _ _ _ =>
              have white := P.cross _ _ two.across
              simp [two.fan.1,color] at white
          obtain ⟨_,third⟩ := third
          obtain ⟨_,origin,cross,old,layer⟩ := withdrawal
          exact ⟨same,rfl,rfl,frontier.resolve_left (fun bounded =>
            cut.no_bounded_same_first_third_white_source_cut P r part ac bc cc qa qb qc
              ra sq none sep noThree different pb tc first second source third
              firstAt lateAt other origin old cross layer bounded)⟩
      · have other := colorOrder same color
        exact (cut.no_same_first_two_white_cut P r part ac bc cc qa qb qc ra sq none noThree
          different pb tc first second source firstAt lateAt color other origins trace
          startP startT seedU seedV).elim
  · exact (cut.no_strict_late_first P r part ac bc cc qa qb qc ra sq none noThree
      different pb tc first second source full entries trace startP startT innerStarts seedV early late).elim

def BalancedQuotaOrderedWindows (G : Map n) (A B C : List (List (Fin n))) : Prop :=
  ¬Disk.AdjacentSquares G ∧
  (¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
    largeShore R ∧ largeShore (fun x => !R x)) ∧
  ∃ (P : Bipartition G) (r : Face G), r.val ∈ A ∧ r.val.length = 4 ∧ saddles P r = ∅ ∧
    ∃ (u v w : Fin n) (p t : Face G), u ≠ v ∧ p.val ∈ B ∧ t.val ∈ C ∧
      MixedExit P r u p w ∧ MixedExit P r v t w ∧
      (FirstSaddleOmission P r (A := A) (B := B) (C := C) u v w p t ∨
       FirstSaddleOmission P r (A := A) (B := C) (C := B) v u w t p)

/-- All other balanced inputs already admit a forcing set of the
original budget. The residual retains the source and middle-walk data
from the very same candidate to which all exclusions apply. -/
theorem balanced_quota_exact_or_ordered_saddles {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2) :
    cfSize G (2*A.length+B.length) ∨ BalancedQuotaOrderedWindows G A B C := by
  rcases exact_or_remaining_source_geometry part ac bc cc qa qb qc with done|⟨sep,noThree,P,r,ra,sq,cases⟩
  · exact .inl done
  rcases cases with ⟨q,t,qt,qs,ts,eq⟩|⟨none,common|mixed⟩
  · exact .inl (same_height_integer_exact P r part ac bc cc qa qb qc ra sq qt qs ts eq sep noThree)
  · obtain ⟨v,critical,exit⟩ := common
    exact .inl (common_fractional_exact P r part ac bc cc qa qb qc ra sq none critical exit sep noThree)
  · obtain ⟨u,v,w,p,t,different,pb,tc,first,second⟩ := mixed
    rcases mixed_relay_forces_or_ordered_windows_with_inner_seeds P r part ac bc cc qa qb qc ra sq none
        sep noThree different pb tc first second with done|ordered|swapped
    · exact .inl done
    · exact .inr ⟨sep,noThree,P,r,ra,sq,none,u,v,w,p,t,different,pb,tc,first,second,
        .inl (first_saddle_omission part ac bc cc qa qb qc P r ra sq none sep noThree
          different pb tc first second ordered)⟩
    · have perm : (A ++ C ++ B).Perm G.faces := by
        simpa only [List.append_assoc] using
          ((List.perm_append_comm : (C ++ B).Perm (B ++ C)).append_left A).trans
            (by simpa only [List.append_assoc] using part)
      exact .inr ⟨sep,noThree,P,r,ra,sq,none,u,v,w,p,t,different,pb,tc,first,second,
        .inr (first_saddle_omission perm ac cc bc qa qc qb P r ra sq none sep noThree
          different.symm tc pb second first swapped)⟩

#print axioms balanced_quota_exact_or_ordered_saddles

end HeZhang.FacialMap.Sphere.Branch222
