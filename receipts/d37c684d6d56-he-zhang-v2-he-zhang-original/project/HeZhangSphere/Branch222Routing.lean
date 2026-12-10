import HeZhangSphere.Branch222Exits
import HeZhangSphere.Branch222Integer

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600 Branch330
variable {n : ℕ} {G : Map n} {A B C : List (List (Fin n))}

/-- The actual structural routes from a balanced A square. The fields
are conclusions of the distance and quota analysis. -/
inductive BalancedRoute (P : Bipartition G) (r : Face G) (A B C : List (List (Fin n))) : Prop where
  | oneInteger (t : Face G) (saddle : 2 ≤ arity P r t)
      (unique : ∀ g : Face G, 2 ≤ arity P r g → g = t)
  | twoInteger (t u : Face G) (different : t ≠ u) (first : 2 ≤ arity P r t) (second : 2 ≤ arity P r u)
  | common (none : saddles P r = ∅) (v : Fin n) (critical : Critical P r (center v))
      (exit : CommonExit P r v (2*A.length+B.length))
  | relay (none : saddles P r = ∅) (v u w : Fin n) (p t : Face G) (different : v ≠ u)
      (first : Critical P r (center v)) (second : Critical P r (center u))
      (pB : p.val ∈ B) (tC : t.val ∈ C) (peaks : p ≠ t)
      (left : MixedExit P r v p w) (right : MixedExit P r u t w)

variable (part : (A ++ B ++ C).Perm G.faces)
variable (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
variable (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
include part ac bc cc qa qb qc

theorem balanced_source_geometry (P : Bipartition G) (r : Face G) (ra : r.val ∈ A) (sq : r.val.length = 4) :
    BalancedRoute P r A B C := by
  classical
  by_cases emp : saddles P r = ∅
  · have has : ∃ u : Fin n, Critical P r (center u) := by
      by_contra! none
      have lb := no_fractional_stop_budget P r sq none
      have old := (no_integer_saddle_profile P r part ac bc cc qa qb qc ra sq emp).2.2.2.2
      have sizes := balanced_sizes part ac bc cc qa qb qc
      have a := color_incidence G A (fun f hf => part.mem_iff.mp (by simp [hf])) ac
      omega
    obtain ⟨v,cv⟩ := has
    by_cases other : ∃ u : Fin n, v ≠ u ∧ Critical P r (center u)
    · obtain ⟨u,vu,cu⟩ := other
      rcases two_fractional_geometry P r part ac bc cc qa qb qc ra sq emp vu cv cu with either|⟨p,t,w,pb,tc,pt,mixed⟩
      · exact either.elim (BalancedRoute.common emp v cv) (BalancedRoute.common emp u cu)
      · rcases mixed with ⟨first,second⟩|⟨first,second⟩
        · exact .relay emp v u w p t vu cv cu pb tc pt first second
        · exact .relay emp u v w p t vu.symm cu cv pb tc pt first second
    · have unique (u : Fin n) (cu : Critical P r (center u)) : u = v :=
        Classical.byContradiction (fun ne => other ⟨u,fun eq => ne eq.symm,cu⟩)
      rcases fractional_geometry P r part ac bc cc qa qb qc ra sq emp cv with direct|⟨p,w,mixed⟩
      · exact .common emp v cv direct
      · exact False.elim (no_fractional_peak_of_single_stop P r part ac bc cc qa qb qc ra sq emp unique w mixed.fractional)
  · obtain ⟨t,ts⟩ := Finset.nonempty_iff_ne_empty.mpr emp
    have saddle := (Finset.mem_filter.mp ts).2
    by_cases pair : ∃ u : Face G, t ≠ u ∧ 2 ≤ arity P r u
    · obtain ⟨u,tu,other⟩ := pair
      exact .twoInteger t u tu saddle other
    · exact .oneInteger t saddle (fun g ar => Classical.byContradiction (fun diff => pair ⟨g,fun e => diff e.symm,ar⟩))

#print axioms balanced_source_geometry
end HeZhang.FacialMap.Sphere.Branch222
