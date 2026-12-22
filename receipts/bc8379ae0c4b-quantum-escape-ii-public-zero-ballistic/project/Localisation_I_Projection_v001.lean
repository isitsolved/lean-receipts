module
public import Mathlib.Analysis.InnerProductSpace.MeanErgodic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Tactic.Linarith
/-!
# The projection onto all invariant vectors in the trace Hilbert space
The integer-time averages converge to the projection for the *whole*
real action. In particular we do not identify time-one invariance with
invariance under all times.
-/
@[expose] public section
noncomputable section
namespace Ballistic
open Filter Set
open scoped Topology RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The application uses the real Hilbert space of self-adjoint fields.
D is integrated current, J is instantaneous current. -/
structure Action (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  T : ℝ → E →L[ℝ] E
  zero : ∀ x, T 0 x = x
  mul : ∀ t s x, T t (T s x) = T (t+s) x
  ip : ∀ t x y, ⟪T t x,T t y⟫ = ⟪x,y⟫
  J : E
  D : ℝ → E
  start : D 0 = 0
  deriv : ∀ t, HasDerivAt D (T t J) t

namespace Action
variable (a : Action E)

def fixed : Submodule ℝ E where
  carrier := {x | ∀ t, a.T t x = x}
  zero_mem' := fun t => map_zero _
  add_mem' := fun {x y} hx hy t => by rw [map_add,hx t,hy t]
  smul_mem' := fun c x hx t => by rw [map_smul,hx t]

theorem norm (t : ℝ) (x : E) : ‖a.T t x‖ = ‖x‖ := by
  have hh := a.ip t x x
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hh
  nlinarith [norm_nonneg (a.T t x),norm_nonneg x]

theorem add (s t : ℝ) : a.D (s+t) = a.D s + a.T s (a.D t) := by
  have hd : ∀ u, HasDerivAt (fun r => a.D (s+r) - a.T s (a.D r)) 0 u := by
    intro u
    have h₁ := (a.deriv (s+u)).scomp u ((hasDerivAt_id' u).const_add s)
    have h₂ := (a.T s).hasFDerivAt.comp_hasDerivAt u (a.deriv u)
    simpa only [Function.comp_def,one_smul,a.mul,sub_self] using! h₁.sub h₂
  have eq := is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt)
    (fun r => (hd r).deriv) t 0
  rw [add_zero,a.start,map_zero,sub_zero] at eq
  exact sub_eq_iff_eq_add.mp eq

theorem unit_pair {y : E} (hy : y ∈ a.fixed) : ⟪a.D 1,y⟫ = ⟪a.J,y⟫ := by
  have hd : ∀ t, HasDerivAt (fun s => ⟪a.D s,y⟫ - s*⟪a.J,y⟫) 0 t := by
    intro t
    have eq : ⟪a.T t a.J,y⟫ = ⟪a.J,y⟫ := by
      simpa only [show a.T t y = y from hy t] using a.ip t a.J y
    have h := (a.deriv t).inner ℝ (hasDerivAt_const t y)
    simpa only [inner_zero_right,zero_add,eq,one_mul,sub_self] using!
      h.sub ((hasDerivAt_id' t).mul_const ⟪a.J,y⟫)
  have eq := is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt)
    (fun r => (hd r).deriv) 1 0
  simpa [a.start,sub_eq_zero] using eq

def mean (t : ℝ) := t⁻¹ • a.D t

theorem average (n : ℕ) : birkhoffAverage ℝ (a.T 1) id n (a.D 1) = a.mean n := by
  have iter : ∀ k : ℕ, (a.T 1)^[k] (a.D 1) = a.T k (a.D 1) := by
    intro k
    induction k with
    | zero => simp [a.zero]
    | succ k ih => rw [Function.iterate_succ_apply',ih,a.mul,Nat.cast_succ,add_comm]
  have sum : ∀ k : ℕ, ∑ i ∈ Finset.range k, a.T i (a.D 1) = a.D k := by
    intro k
    induction k with
    | zero => simp [a.start]
    | succ k ih => rw [Finset.sum_range_succ,ih,Nat.cast_succ,a.add]
  simp only [birkhoffAverage,birkhoffSum,id,iter,sum,mean]

theorem invariant {v : E} (hv : Tendsto (fun n : ℕ => a.mean n) atTop (𝓝 v)) :
    v ∈ a.fixed := by
  intro s
  have hs := (((a.T s).continuous.tendsto v).comp hv).sub hv
  have vanish : Tendsto (fun n : ℕ => a.T s (a.mean n) - a.mean n) atTop (𝓝 0) := by
    have bound : ∀ n : ℕ, ‖a.T s (a.mean n) - a.mean n‖ ≤
        ‖(n:ℝ)⁻¹‖ * (‖a.D s‖ + ‖a.D s‖) := by
      intro n
      have e : a.T s (a.D n) - a.D n = a.T n (a.D s) - a.D s := by
        rw [sub_eq_sub_iff_add_eq_add, add_comm (a.T s _), ← a.add,
          add_comm (a.T _ _), ← a.add,add_comm]
      rw [mean,map_smul,← smul_sub,norm_smul,e]
      exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans_eq (by rw [a.norm])) (norm_nonneg _)
    apply squeeze_zero_norm bound
    simpa using ((tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop
      (R := ℝ))).norm.mul_const (‖a.D s‖ + ‖a.D s‖))
  exact sub_eq_zero.mp (tendsto_nhds_unique hs vanish)

variable [CompleteSpace E]

instance fixedComplete : CompleteSpace a.fixed := by
  have hh : IsClosed (↑a.fixed : Set E) := by
    change IsClosed {x | ∀ t, a.T t x = x}
    rw [ofPred_forall]
    exact isClosed_iInter fun t => isClosed_eq (a.T t).continuous continuous_id
  exact hh.completeSpace_coe

def Q := a.fixed.starProjection a.J

theorem mean_limit : Tendsto (fun n : ℕ => a.mean n) atTop (𝓝 a.Q) := by
  let S := (a.T 1).eqLocus (1 : E →L[ℝ] E)
  let : CompleteSpace S := ((a.T 1).isClosed_eqLocus 1).completeSpace_coe
  have hn : ‖a.T 1‖ ≤ 1 := (a.T 1).opNorm_le_bound zero_le_one fun x => by rw [a.norm,one_mul]
  have h : Tendsto (fun n : ℕ => a.mean n) atTop (𝓝 (S.starProjection (a.D 1))) :=
    ((a.T 1).tendsto_birkhoffAverage_orthogonalProjection hn (a.D 1)).congr a.average
  have eq : a.Q = S.starProjection (a.D 1) := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (a.invariant h)
    intro y hy
    have h1 : y ∈ S := hy 1
    have he := (Submodule.mem_orthogonal' S _).mp
      (Submodule.sub_starProjection_mem_orthogonal (K := S) (a.D 1)) y h1
    rwa [inner_sub_left,← a.unit_pair hy,← inner_sub_left]
  rw [eq]; exact h

theorem neg_error (t : ℝ) : ‖a.mean (-t) - a.Q‖ = ‖a.mean t - a.Q‖ := by
  have fix : a.T t a.Q = a.Q := a.invariant a.mean_limit t
  have e : a.T t (a.D (-t)) = -a.D t := by
    have h := a.add t (-t)
    rw [add_neg_cancel,a.start] at h
    exact eq_neg_of_add_eq_zero_right h.symm
  rw [← a.norm t (a.mean (-t) - a.Q),map_sub,fix,mean,map_smul,e,inv_neg,
    neg_smul,smul_neg,neg_neg]
  rfl

theorem signed_error (r : ℝ) (hr : |r| = 1) :
    Tendsto (fun n : ℕ => ‖a.mean (r*(n+1:ℝ)) - a.Q‖^2) atTop (𝓝 0) := by
  have h := (tendsto_iff_norm_sub_tendsto_zero.mp a.mean_limit).comp (tendsto_add_atTop_nat 1)
  have h0 : Tendsto (fun n : ℕ => ‖a.mean (n+1:ℝ) - a.Q‖^2) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one,zero_pow (by decide : 2 ≠ 0)] using h.pow 2
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hr with rfl|rfl
  · simpa only [one_mul] using h0
  · simpa only [neg_mul,one_mul,a.neg_error] using h0

#print axioms mean_limit
#print axioms signed_error
end Action
end Ballistic
