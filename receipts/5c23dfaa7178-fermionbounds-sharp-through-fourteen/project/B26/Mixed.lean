import B26.FirstTwo
import B26.Locked

/-!
Relations among the first two mixed moments of a three-form, its
partner, and their exterior product. All states are complex.
-/
namespace B26.Color
open Finset B26.Fock
noncomputable section
variable {ι : Type} [LinearOrder ι] [Fintype ι]
variable {p q : ℕ} {x y : State ι}

lemma cut_self (hx : Degree p x) (hn : Fock.sq x = 1) : rightCut x x = vacuum := by
  have h : Degree 0 (rightCut x x) :=
    rightCut_degree hx (by rwa [add_zero])
  have e := inner_rightCut x vacuum x
  rw [innerC_empty vac_deg, vac_right, innerC_self, hn] at e
  funext s
  by_cases hs : s = ∅
  · subst s
    simpa [vacuum] using e
  simp [h s (mt card_eq_zero.mp hs),vacuum,hs]

lemma cut_single {v : State ι} (hv : Degree 1 v) (u : State ι) :
    rightCut v u = annihilate (fun i => ann i v ∅) u := by
  let e (i : ι) := ann i v ∅
  have h (w : State ι) : ip w (rightCut v u) = ip w (annihilate e u) := by
    rw [cut_adjoint,← adj_c]
    have he := number hv
    rw [Nat.cast_one,one_smul] at he
    have he' := congrArg (fun z => wedge z w) he
    rw [← he',wedge_lsum,create]
    simp_rw [cre_wedge_l,fun i => wedge_empty (ann_deg hv i),cre_scale]
    rfl
  let w := (-1:ℝ) • annihilate e u + rightCut v u
  have hz : Fock.sq w = 0 := by
    change ip ((-1:ℝ) • annihilate e u + rightCut v u) w = 0
    rw [ip_add,ip_smul,ip_comm _ w,ip_comm _ w,h w]
    ring
  have hh := (sq_zero_iff w).mp hz
  unfold w at hh
  rwa [neg_one_smul,add_comm,← sub_eq_add_neg,sub_eq_zero] at hh

theorem Maximizes.single (h : Maximizes (p+1) (q+1) x y) {v : State ι}
    (hv : Degree 1 v) :
    Fock.sq (rightCut v (wedge x y)) =
      Fock.sq (wedge x y) * (Fock.sq (rightCut v x) + Fock.sq (rightCut v y)) := by
  simp only [cut_single hv]
  let e (i : ι) := ann i v ∅
  change ip (annihilate e (wedge x y)) (annihilate e (wedge x y)) = _
  rw [← adj_c,occupied_product h.dx,ip_add,
    best_left h.dx h.dy h.nx h.ny h.bound (occ_degree h.dx e),
    best_right h.dx h.dy h.nx h.ny h.bound (occ_degree h.dy e),adj_c,adj_c,mul_add]
  rfl

def firstMoment (y x : State ι) : ℝ := ordered 2 y y x x / 2

theorem Maximizes.moment (h : Maximizes 3 (p+1) y x) :
    firstMoment y (wedge y x) =
      Fock.sq (wedge y x) * (firstMoment y y + firstMoment y x) := by
  have hi (i j : ι) := h.single (ann_deg (ann_deg h.dx i) j)
  simp only [firstMoment,ordered,← cut_adjoint,← show ∀ u : State ι,
    Fock.sq u = ip u u from fun _ => rfl,hi,sum_add_distrib,← mul_sum]
  ring

lemma two_order {v : State ι} (hv : Degree 2 v) (x : State ι) :
    Fock.sq (wedge v x) = Fock.sq v * Fock.sq x - cutOverlap x v +
      Fock.sq (rightCut v x) := by
  rw [alternating_all hv]
  simp only [sum_range_succ,sum_range_zero,ordered_full hv,ordered_one,ordered_diag]
  norm_num [Nat.factorial]
  ring

theorem self_three (hy : Degree 3 y) (hn : Fock.sq y = 1) :
    selfEnergy y = 3 - firstMoment y y := by
  have h := three_order hy y
  rw [odd_square hy (by decide),cut_self hy hn,vac_sq,hn,
    (sq_zero_iff _).mpr rfl] at h
  have e (i : ι) : Fock.sq (wedge y (ann i y)) =
      Fock.sq (ann i y) - ordered 1 (ann i y) (ann i y) y y +
      Fock.sq (rightCut (ann i y) y) := by
    rw [wedge_swap hy (ann_deg hy i), show (-1:ℝ)^(3*2) = 1 by norm_num,
      one_smul,two_order (ann_deg hy i),ordered_one,hn,mul_one]
  have a := ann_trace hy
  rw [hn,mul_one] at a
  norm_num at a
  rw [selfEnergy]
  simp only [e,sum_add_distrib,sum_sub_distrib,a]
  change 3 - ordered 2 y y y y + cutOverlap y y = _
  unfold firstMoment
  linarith only [h]

theorem Maximizes.mixed (h : Maximizes 3 (p+1) y x) :
    cutOverlap (wedge y x) y = Fock.sq (wedge y x) *
      (2 - selfEnergy y + firstMoment y x + Fock.sq (wedge y x)) := by
  have e := three_order h.dx (wedge y x)
  rw [odd_double h.dx (by decide), (sq_zero_iff _).mpr rfl,h.right,sq_scale,h.ny,h.nx,
    ← firstMoment,h.moment] at e
  rw [self_three h.dx h.nx]
  linarith only [e]

end
end B26.Color
