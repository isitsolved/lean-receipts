import LeanFull.Cases

/-!
# A dimension count for the weighted pairing `⟨x, y⟩_γ = ∑_v γ_v x_v y_v` on `ℝ^S`

If `n` functions `φ_i` are linearly independent on `S`, and `r` functions `ψ_j`, linearly independent on `S`,
are `γ`-orthogonal to all of them, then `n + r ≤ |S|`. (Adapted from the coannihilator argument of
`LeanFull.LinAlg`.) Used in Step 1 of Section 4 (order 6).
-/

noncomputable section

open Finset

namespace Comon

theorem card_ge_of_perp (S : Finset Pt) (γ : Pt → ℝ) (hγ : ∀ v ∈ S, γ v ≠ 0) {n r : ℕ}
    (φ : Fin n → Pt → ℝ) (ψ : Fin r → Pt → ℝ)
    (hinj : ∀ e : Fin n → ℝ, (∀ v ∈ S, ∑ i, e i * φ i v = 0) → e = 0)
    (hperp : ∀ (e : Fin n → ℝ) (c : Fin r → ℝ),
      ∑ v ∈ S, γ v * (∑ i, e i * φ i v) * (∑ j, c j * ψ j v) = 0)
    (hψ : ∀ c : Fin r → ℝ, (∀ v ∈ S, ∑ j, c j * ψ j v = 0) → c = 0) :
    n + r ≤ S.card := by
  classical
  let A : (Fin n → ℝ) →ₗ[ℝ] Module.Dual ℝ (↥S → ℝ) :=
    LinearMap.mk₂ ℝ
      (fun (e : Fin n → ℝ) (u : ↥S → ℝ) => ∑ v : ↥S, γ v.1 * (∑ i, e i * φ i v.1) * u v)
      (by
        intro e e' u
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl ?_
        intro v _
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
        ring)
      (by
        intro c e u
        rw [smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro v _
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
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
  have hA : Function.Injective A := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro e he
    apply hinj e
    intro v hv
    let x : ↥S := ⟨v, hv⟩
    let d : ↥S → ℝ := fun w => if w = x then 1 else 0
    have hz : A e d = 0 := by
      rw [he, LinearMap.zero_apply]
    change (∑ w : ↥S, γ w.1 * (∑ i, e i * φ i w.1) * d w) = 0 at hz
    have hx : d x = 1 := by simp [d]
    rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ x), hx, mul_one] at hz
    · exact (mul_eq_zero.mp hz).resolve_left (hγ v hv)
    · intro w _ hw
      simp [d, hw]
  let B : (Fin r → ℝ) →ₗ[ℝ] (↥S → ℝ) :=
    { toFun := fun c v => ∑ j, c j * ψ j v.1
      map_add' := by
        intro c c'
        funext v
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro a c
        funext v
        simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro j _
        ring }
  have hB : Function.Injective B := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    apply hψ c
    intro v hv
    exact congrFun hc ⟨v, hv⟩
  have hle : LinearMap.range B ≤ (LinearMap.range A).dualCoannihilator := by
    rintro _ ⟨c, rfl⟩
    rw [Submodule.mem_dualCoannihilator]
    rintro _ ⟨e, rfl⟩
    exact (Finset.sum_coe_sort S (fun v => γ v * (∑ i, e i * φ i v) * (∑ j, c j * ψ j v))).trans
      (hperp e c)
  have hd := Subspace.finrank_add_finrank_dualCoannihilator_eq (LinearMap.range A)
  simp only [LinearMap.finrank_range_of_inj hA, Module.finrank_pi, Fintype.card_fin,
    Fintype.card_coe] at hd
  have hB' := Submodule.finrank_mono hle
  rw [LinearMap.finrank_range_of_inj hB, Module.finrank_pi, Fintype.card_fin] at hB'
  omega

end Comon

end
