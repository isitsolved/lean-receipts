import LeanFull.Cases

/-!
# Case C (ii)-(iii): the dimension count `C₂^⊥ = ev(Q R₁)`

Proof written by GPT (gpt-6.3-astra) from our task sheet; built here with the definitions of `quad`, `lin`, `Qf`
from `LeanFull.Cases` / `LeanFull.Nodes` (identical bodies).
-/

noncomputable section

open Finset

namespace Comon

theorem exists_lin_of_perp (S : Finset (Fin 3 → ℝ)) (γ : (Fin 3 → ℝ) → ℝ)
    (hcard : S.card ≤ 9)
    (hγ : ∀ v ∈ S, γ v ≠ 0)
    -- (i) evaluation of quadrics on `S` is injective
    (hinj : ∀ e : Fin 6 → ℝ, (∀ v ∈ S, quad e v = 0) → e = 0)
    -- the vectors `(Q(v) ℓ(v))_v` are orthogonal to all quadrics for the pairing `∑ γ_v x_v y_v`
    (hQperp : ∀ (e : Fin 6 → ℝ) (l : Fin 3 → ℝ), ∑ v ∈ S, γ v * quad e v * (Qf v * lin l v) = 0)
    -- the points off the conic span `ℝ³`
    (hspan : ∀ l : Fin 3 → ℝ, (∀ v ∈ S, Qf v ≠ 0 → lin l v = 0) → l = 0)
    (f : (Fin 3 → ℝ) → ℝ)
    (hfperp : ∀ e : Fin 6 → ℝ, ∑ v ∈ S, γ v * quad e v * f v = 0) :
    ∃ l : Fin 3 → ℝ, ∀ v ∈ S, f v = Qf v * lin l v := by
  classical
  -- Each quadric defines a weighted linear functional on functions on S.
  let A : (Fin 6 → ℝ) →ₗ[ℝ] Module.Dual ℝ (↥S → ℝ) :=
    LinearMap.mk₂ ℝ
      (fun (e : Fin 6 → ℝ) (u : ↥S → ℝ) =>
        ∑ v : ↥S, γ v.1 * quad e v.1 * u v)
      (by
        intro e e' u
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl ?_
        intro v _
        simp only [quad, Pi.add_apply]
        ring)
      (by
        intro c e u
        rw [smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro v _
        simp only [quad, Pi.smul_apply, smul_eq_mul]
        ring)
      (by
        intro e u w
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib])
      (by
        intro c e u
        rw [smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro v _
        simp only [Pi.smul_apply, smul_eq_mul]
        ring)

  -- Test a zero functional at the indicator of each point.
  have hA : Function.Injective A := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro e he
    apply hinj e
    intro v hv
    let x : ↥S := ⟨v, hv⟩
    let d : ↥S → ℝ := fun w => if w = x then 1 else 0
    have hz : A e d = 0 := by
      rw [he, LinearMap.zero_apply]
    change (∑ w : ↥S, γ w.1 * quad e w.1 * d w) = 0 at hz
    have hx : d x = 1 := by simp [d]
    rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ x), hx, mul_one] at hz
    · exact (mul_eq_zero.mp hz).resolve_left (hγ v hv)
    · intro w _ hw
      simp [d, hw]

  -- Evaluate Q times a linear form on S.
  let B : (Fin 3 → ℝ) →ₗ[ℝ] (↥S → ℝ) :=
    { toFun := fun l v => Qf v.1 * lin l v.1
      map_add' := by
        intro l m
        funext v
        simp only [lin, Pi.add_apply]
        ring
      map_smul' := by
        intro c l
        funext v
        simp only [lin, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
        ring }

  have hB : Function.Injective B := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro l hl
    apply hspan l
    intro v hv hq
    have hz : Qf v * lin l v = 0 := congrFun hl ⟨v, hv⟩
    exact (mul_eq_zero.mp hz).resolve_left hq

  -- Translate the original orthogonality condition to the coannihilator.
  have hperp (g : (Fin 3 → ℝ) → ℝ)
      (hg : ∀ e : Fin 6 → ℝ, ∑ v ∈ S, γ v * quad e v * g v = 0) :
      (fun v : ↥S => g v.1) ∈ (LinearMap.range A).dualCoannihilator := by
    rw [Submodule.mem_dualCoannihilator]
    rintro _ ⟨e, rfl⟩
    exact (Finset.sum_coe_sort S (fun v => γ v * quad e v * g v)).trans (hg e)

  have hle : LinearMap.range B ≤ (LinearMap.range A).dualCoannihilator := by
    rintro _ ⟨l, rfl⟩
    exact hperp (fun v => Qf v * lin l v) (fun e => hQperp e l)

  -- The coannihilator has dimension at most 9 - 6 = 3.
  -- The range of B already has dimension 3.
  have heq : LinearMap.range B = (LinearMap.range A).dualCoannihilator := by
    apply Submodule.eq_of_le_of_finrank_le hle
    have hd :=
      Subspace.finrank_add_finrank_dualCoannihilator_eq (LinearMap.range A)
    simp only [LinearMap.finrank_range_of_inj hA, Module.finrank_pi,
      Fintype.card_fin, Fintype.card_coe] at hd
    rw [LinearMap.finrank_range_of_inj hB, Module.finrank_pi, Fintype.card_fin]
    omega

  have hf := hperp f hfperp
  rw [← heq] at hf
  obtain ⟨l, hl⟩ := hf
  exact ⟨l, fun v hv => (congrFun hl ⟨v, hv⟩).symm⟩

end Comon

end
