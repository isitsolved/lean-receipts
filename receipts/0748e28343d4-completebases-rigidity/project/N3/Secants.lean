import N3.Tangent
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Compactness and isolation

A normalized difference of two distinct families satisfies the exact
secant equations. If both endpoints tend to the same limit, a limit of
the normalized differences gives a nonzero tangent there.
-/
noncomputable section
namespace N3
open Matrix Filter Topology
open scoped Matrix.Norms.Elementwise

variable {I D : Type} [Fintype D] [DecidableEq D] [Fintype I]
abbrev ArrayP (I D : Type) := I → D → Mat D

structure Secant (P Q V : ArrayP I D) : Prop where
  within : ∀ i a b, V i a * P i b + Q i a * V i b = if a = b then V i a else 0
  across : ∀ i j, i ≠ j → ∀ a b, (V i a * P j b + Q i a * V j b).trace = 0

theorem Frame.secant {P Q : ArrayP I D} (hp : Frame P) (hq : Frame Q) (u : ℝ) :
    Secant P Q (u • (Q - P)) := by
  have eq (i : I) (a : D) (j : I) (b : D) :
      (u • (Q - P)) i a * P j b + Q i a * (u • (Q - P)) j b =
        u • (Q i a * Q j b - P i a * P j b) := by
    simp only [Pi.smul_apply, Pi.sub_apply, Matrix.smul_mul, Matrix.mul_smul, ← smul_add]
    congr 1
    noncomm_ring
  constructor
  · intro i a b
    rw [eq, hp.ortho, hq.ortho]
    split
    · rfl
    · rw [sub_zero, smul_zero]
  · intro i j hij a b
    rw [eq, trace_smul, trace_sub, hp.cross i j hij, hq.cross i j hij, sub_self, smul_zero]

omit [Fintype D] [DecidableEq D] [Fintype I] in
private theorem coord {U : ℕ → ArrayP I D} {A : ArrayP I D} (h : Tendsto U atTop (𝓝 A))
    (i : I) (a : D) : Tendsto (fun n => U n i a) atTop (𝓝 (A i a)) :=
  tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h i) a

omit [Fintype I] in
theorem Secant.limit {P Q V : ℕ → ArrayP I D} {A W : ArrayP I D}
    (hp : Tendsto P atTop (𝓝 A)) (hq : Tendsto Q atTop (𝓝 A)) (hv : Tendsto V atTop (𝓝 W))
    (hs : ∀ n, Secant (P n) (Q n) (V n)) : Tangent A W := by
  have drift (i : I) (a : D) (j : I) (b : D) :
      Tendsto (fun n => V n i a * P n j b + Q n i a * V n j b) atTop
        (𝓝 (W i a * A j b + A i a * W j b)) :=
    ((coord hv i a).mul (coord hp j b)).add ((coord hq i a).mul (coord hv j b))
  constructor
  · intro i a b
    have h := drift i a i b
    simp_rw [fun n => (hs n).within i a b] at h
    by_cases e : a = b
    · simp only [if_pos e] at h ⊢
      exact tendsto_nhds_unique h (coord hv i a)
    · simp only [if_neg e] at h ⊢
      exact tendsto_nhds_unique h tendsto_const_nhds
  · intro i j hij a b
    have h := (continuous_id.matrix_trace (n := D) (R := ℂ)).continuousAt.tendsto.comp
      (drift i a j b)
    simp only [Function.comp_def, id, fun n => (hs n).across i j hij a b] at h
    exact tendsto_nhds_unique h tendsto_const_nhds

private theorem compact_sub {E : Type} [MetricSpace E] {S : Set E} (hc : IsCompact S)
    {x : ℕ → E} (hx : ∀ n, x n ∈ S) :
    ∃ a ∈ S, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 a) :=
  hc.tendsto_subseq hx

/-- In a compact collection of complete families which agree on one basis
and one further ray, only finitely many distinct projector arrays occur. -/
theorem finite_frames [Nonempty D] {S : Set (ArrayP I D)} (hc : IsCompact S)
    (hf : ∀ A ∈ S, Frame A) {r s : I} (hrs : r ≠ s) (e : D)
    (hr : ∀ A ∈ S, ∀ B ∈ S, A r = B r)
    (hs : ∀ A ∈ S, ∀ B ∈ S, A s e = B s e) : S.Finite := by
  by_contra hi
  let f := Set.Infinite.natEmbedding S hi
  let x (n : ℕ) : ArrayP I D := (f n).1
  obtain ⟨A, ha, φ, hφ, ht⟩ := compact_sub hc (x := x) (fun n => (f n).2)
  let P := x ∘ φ
  let Q (n : ℕ) := P (n+1)
  have hp (n : ℕ) : P n ∈ S := (f (φ n)).2
  have hq (n : ℕ) : Q n ∈ S := hp (n+1)
  have ht' : Tendsto Q atTop (𝓝 A) := ht.comp (tendsto_add_atTop_nat 1)
  let u (n : ℕ) := ‖Q n - P n‖⁻¹
  let V (n : ℕ) := u n • (Q n - P n)
  have hn (n : ℕ) : V n ∈ Metric.sphere 0 1 := by
    have hne : Q n ≠ P n := by
      intro he
      have he' : f (φ (n+1)) = f (φ n) := Subtype.ext he
      exact Nat.succ_ne_self n (hφ.injective (f.injective he'))
    rw [Metric.mem_sphere, dist_zero_right]
    unfold V u
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀
      (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))]
  obtain ⟨W, hw, ψ, hψ, hv⟩ := compact_sub (isCompact_sphere _ _) hn
  have htang : Tangent A W := Secant.limit (ht.comp hψ.tendsto_atTop)
    (ht'.comp hψ.tendsto_atTop) hv
    (fun n => (hf _ (hp (ψ n))).secant (hf _ (hq (ψ n))) (u (ψ n)))
  have hz (i : I) (a : D) (he : ∀ n, Q n i a = P n i a) : W i a = 0 := by
    have hv' := coord hv i a
    simp only [Function.comp_apply, V, Pi.smul_apply, Pi.sub_apply, he, sub_self, smul_zero] at hv'
    exact tendsto_nhds_unique hv' tendsto_const_nhds
  have hw0 := (hf A ha).tangent_zero htang e hrs
    (fun a => hz r a fun n => congrFun (hr _ (hq n) _ (hp n)) a)
    (hz s e fun n => hs _ (hq n) _ (hp n))
  rw [hw0, Metric.mem_sphere, dist_self] at hw
  exact zero_ne_one hw

end N3
