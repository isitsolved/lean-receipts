module
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# Two-sided comparison without spectral cutoffs
The inner product is linear in its second argument. U(t) = exp(-itH).
Use the two reversed currents V₁V₂e and V₂V₁e as test vectors.
The common readout is allowed to converge only along two cofinal sequences.
-/
@[expose] public section
noncomputable section
namespace Ballistic
open Filter
open scoped Topology ComplexConjugate ComplexInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Only the listed consequences of unitary time evolution and conjugation are used. -/
structure Flow (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (K : E → E) where
  U : ℝ → E →L[ℂ] E
  init : ∀ x, U 0 x = x
  ip : ∀ t x y, ⟪U t x, U t y⟫ = ⟪x, y⟫
  rev : ∀ t x y, ⟪K x, U t (K y)⟫ = ⟪y, U t x⟫

variable {K : E → E}

/-- Odd, symmetric and invariant candidate velocity. -/
structure Velocity (F : Flow E K) where
  V : E →L[ℂ] E
  symm : ∀ x y, ⟪V x, y⟫ = ⟪x, V y⟫
  odd : ∀ x, K (V x) = -(V (K x))
  comm : ∀ t x, V (F.U t x) = F.U t (V x)

variable {F G : Flow E K} {e : E} {b : ℝ}

/-- Weak rank-one derivative identity. Derived from common-domain dynamics separately. -/
def Cross (F G : Flow E K) (e : E) (b : ℝ) : Prop :=
  ∀ x y t, HasDerivAt (fun s => ⟪F.U s x, G.U s y⟫)
    ((-Complex.I * (b : ℂ)) * (conj ⟪e, F.U t x⟫ * ⟪e, G.U t y⟫)) t

def Seen {F : Flow E K} (A : Velocity F) (R : ℝ → E → E) (s : ℕ → ℝ) : Prop :=
  ∀ x, Tendsto (fun n => R (s n) (F.U (s n) x) - F.U (s n) (A.V x)) atTop (𝓝 0)

theorem Flow.norm (F : Flow E K) (t : ℝ) (x : E) : ‖F.U t x‖ = ‖x‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ) (F.U t x), F.ip, ← norm_eq_sqrt_re_inner]

theorem Velocity.blind (A : Velocity F) (he : K e = e) (t : ℝ) :
    ⟪e, F.U t (A.V e)⟫ = 0 := by
  have h := F.rev t e (A.V e)
  rw [A.odd, he, map_neg, inner_neg_right, A.symm, A.comm] at h
  exact neg_eq_self.mp h

theorem Cross.silent (c : Cross F G e b) (x : E)
    (h : (∀ t, ⟪e, F.U t x⟫ = 0) ∨ (∀ t, ⟪e, G.U t x⟫ = 0)) (t : ℝ) :
    F.U t x = G.U t x := by
  have hd : ∀ s, HasDerivAt (fun r => ⟪F.U r x, G.U r x⟫) 0 s := by
    intro s
    rcases h with h|h <;> simpa only [h s, map_zero, zero_mul, mul_zero] using c x x s
  have hi := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  rw [F.init,G.init] at hi
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [inner_sub_left, inner_sub_right, inner_sub_right, F.ip, G.ip, hi,
    ← inner_conj_symm (G.U t x) (F.U t x), hi, inner_conj_symm]
  simp

theorem Cross.swap (c : Cross F G e b) : Cross G F e (-b) := by
  intro x y t
  have hd := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (c y x t)
  convert hd using 1
  · funext s; exact (inner_conj_symm (G.U s x) (F.U s y)).symm
  · change _ = conj _
    simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg,
      neg_neg, starRingEnd_self_apply]
    ring

theorem Seen.matching {A : Velocity F} {B : Velocity G}
    {R : ℝ → E → E} {s : ℕ → ℝ}
    (ha : Seen A R s) (hb : Seen B R s) (x : E)
    (h : ∀ t, F.U t x = G.U t x) :
    Tendsto (fun n => G.U (s n) (B.V x) - F.U (s n) (A.V x)) atTop (𝓝 0) := by
  have hv := (ha x).sub (hb x)
  simpa only [h, sub_sub_sub_cancel_left, sub_zero] using hv

/-- Opposite time ends need only be sampled on cofinal sequences. -/
theorem noPulse {z h : ℝ → ℂ} {a : ℂ} {p m : ℕ → ℝ} (hb : b ≠ 0)
    (hd : ∀ t, HasDerivAt z ((-Complex.I * (b : ℂ)) * (conj (h t) * h t)) t)
    (hp : Tendsto p atTop atTop) (hm : Tendsto m atTop atBot)
    (lp : Tendsto (fun n => z (p n)) atTop (𝓝 a))
    (lm : Tendsto (fun n => z (m n)) atTop (𝓝 a)) (t : ℝ) : h t = 0 := by
  let L := (-b) • Complex.imCLM
  have derivL (s : ℝ) : HasDerivAt (fun r => L (z r)) (b^2 * Complex.normSq (h s)) s := by
    have d := L.hasFDerivAt.comp_hasDerivAt s (hd s)
    rw [← Complex.normSq_eq_conj_mul_self] at d
    convert d using 1
    · rfl
    simp [L,Complex.mul_im]
    ring
  have mono := monotone_of_hasDerivAt_nonneg derivL (fun r =>
    mul_nonneg (sq_nonneg b) (Complex.normSq_nonneg (h r)))
  have heq : (fun r => L (z r)) = fun _ => L a := by
    funext s
    apply le_antisymm
    · apply ge_of_tendsto ((L.continuous.tendsto a).comp lp)
      filter_upwards [hp.eventually (eventually_ge_atTop s)] with n hn
      exact mono hn
    · apply le_of_tendsto ((L.continuous.tendsto a).comp lm)
      filter_upwards [hm.eventually (eventually_le_atBot s)] with n hn
      exact mono hn
  have d := derivL t
  rw [heq] at d
  have hz := d.unique (hasDerivAt_const t (L a))
  exact Complex.normSq_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hb))

theorem Seen.endpoint {A : Velocity F} {B : Velocity G}
    {R : ℝ → E → E} {s : ℕ → ℝ}
    (ha : Seen A R s) (hb : Seen B R s) (x y : E)
    (h : ∀ t, F.U t y = G.U t y) :
    Tendsto (fun n => ⟪F.U (s n) x, G.U (s n) (B.V y)⟫) atTop (𝓝 ⟪x,A.V y⟫) := by
  have hv := ha.matching hb y h
  have hu : Tendsto (fun n => ⟪F.U (s n) x, G.U (s n) (B.V y) - F.U (s n) (A.V y)⟫)
      atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun n =>
      ‖x‖ * ‖G.U (s n) (B.V y) - F.U (s n) (A.V y)‖)
    · intro n
      exact (norm_inner_le_norm (𝕜 := ℂ) _ _).trans_eq (by rw [F.norm])
    · simpa only [norm_zero, mul_zero] using hv.norm.const_mul ‖x‖
  simpa only [inner_sub_right, F.ip, sub_add_cancel, zero_add] using hu.add_const ⟪x,A.V y⟫

/-- This is the positivity step. Both site amplitudes agree as complex numbers. -/
theorem Cross.equalAmplitude (c : Cross F G e b) (he : K e = e)
    (A : Velocity F) (B : Velocity G) (t : ℝ) :
    ⟪e,F.U t (A.V (B.V e))⟫ = ⟪e,G.U t (B.V (A.V e))⟫ := by
  have hx := c.silent (B.V e) (Or.inr (B.blind he)) t
  have hv := G.rev t (B.V e) (A.V e)
  rw [A.odd, B.odd, he, map_neg, inner_neg_left, inner_neg_right, neg_neg] at hv
  rw [← A.comm, ← A.symm, hx, ← hv, B.symm, B.comm]

theorem Cross.kill (c : Cross F G e b) (he : K e = e) (hb : b ≠ 0)
    (A : Velocity F) (B : Velocity G)
    {R : ℝ → E → E} {p m : ℕ → ℝ}
    (hp : Tendsto p atTop atTop) (hm : Tendsto m atTop atBot)
    (ap : Seen A R p) (bp : Seen B R p)
    (am : Seen A R m) (bm : Seen B R m) :
    A.V e = 0 := by
  have h := c.silent (A.V e) (Or.inl (A.blind he))
  let x := A.V (B.V e)
  let y := B.V (A.V e)
  have hd : ∀ t, HasDerivAt (fun s => ⟪F.U s x, G.U s y⟫)
      ((-Complex.I * (b : ℂ)) * (conj ⟪e,G.U t y⟫ * ⟪e,G.U t y⟫)) t := by
    intro t
    have d := c (A.V (B.V e)) (B.V (A.V e)) t
    rw [c.equalAmplitude he A B t] at d
    exact d
  have hy : ∀ t, ⟪e,G.U t y⟫ = 0 :=
    noPulse (h := fun t => ⟪e,G.U t y⟫) hb hd hp hm
      (ap.endpoint bp x (A.V e) h) (am.endpoint bm x (A.V e) h)
  have hz : ⟪e,y⟫ = 0 := by simpa only [G.init] using hy 0
  have hmatch := (ap.matching bp (A.V e) h).norm
  change Tendsto (fun n => ‖G.U (p n) y - F.U (p n) (A.V (A.V e))‖) atTop (𝓝 ‖(0:E)‖) at hmatch
  have heq : y = A.V (A.V e) := by
    have hv : Tendsto (fun _ : ℕ => ‖y - A.V (A.V e)‖) atTop (𝓝 (0 : ℝ)) := by
      simpa only [← c.silent y (Or.inr hy), ← map_sub, F.norm, norm_zero] using hmatch
    exact sub_eq_zero.mp (norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hv))
  rw [heq, ← A.symm] at hz
  exact inner_self_eq_zero.mp hz

/-- Both velocities vanish at the perturbed site and on its time orbits. -/
theorem twoSided (c : Cross F G e b) (he : K e = e) (hb : b ≠ 0)
    (A : Velocity F) (B : Velocity G)
    {R : ℝ → E → E} {p m : ℕ → ℝ}
    (hp : Tendsto p atTop atTop) (hm : Tendsto m atTop atBot)
    (ap : Seen A R p) (bp : Seen B R p)
    (am : Seen A R m) (bm : Seen B R m) :
    A.V e = 0 ∧ B.V e = 0 ∧ ∀ t, A.V (F.U t e) = 0 ∧ B.V (G.U t e) = 0 := by
  have h := c.kill he hb A B hp hm ap bp am bm
  have k := c.swap.kill he (neg_ne_zero.mpr hb) B A hp hm bp ap bm am
  exact ⟨h,k,fun t => by rw [A.comm,B.comm,h,k,map_zero,map_zero]; exact ⟨rfl,rfl⟩⟩

#print axioms twoSided
end Ballistic
