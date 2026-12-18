import LeanFull.Section

/-!
# Clean decompositions, the conic, nodes, and the separation lemma (Lemmas 3 and 4, "Reduction")

Throughout, `S` is a finite set of points with weights `γ` that `Represents` the functional `Λ`
(Lemma 1 form of `H = ∑_{v∈S} γ_v v^{⊗5}`), and the decomposition is *clean*: nonzero points,
nonzero weights, pairwise non-proportional points (the note's "Reduction" paragraph).
-/

open MvPolynomial Finset

namespace Comon

/-- The note's reduction: nonzero points, nonzero weights, pairwise non-proportional points. -/
def IsClean (S : Finset Pt) (γ : Pt → ℝ) : Prop :=
  (∀ v ∈ S, v ≠ 0) ∧ (∀ v ∈ S, γ v ≠ 0) ∧ (∀ v ∈ S, ∀ w ∈ S, ∀ c : ℝ, w = c • v → w = v)

/-- `Q(v) = ac - b²` at `v`. -/
def Qf (v : Pt) : ℝ := v 0 * v 2 - v 1 ^ 2

noncomputable def Qp : MvPolynomial (Fin 3) ℝ := X 0 * X 2 - X 1 ^ 2

lemma eval_Qp (v : Pt) : eval v Qp = Qf v := by simp [Qp, Qf]

lemma res_Qp : res Qp = 0 := by simp [Qp]

lemma Qp_isHomogeneous : Qp.IsHomogeneous 2 :=
  ((isHomogeneous_X ℝ (0 : Fin 3)).mul (isHomogeneous_X ℝ (2 : Fin 3))).sub
    (isHomogeneous_X_pow (R := ℝ) (1 : Fin 3) 2)

/-- The linear form `l₀a + l₁b + l₂c`. -/
def lin (l : Fin 3 → ℝ) (v : Pt) : ℝ := l 0 * v 0 + l 1 * v 1 + l 2 * v 2

noncomputable def linP (l : Fin 3 → ℝ) : MvPolynomial (Fin 3) ℝ :=
  C (l 0) * X 0 + C (l 1) * X 1 + C (l 2) * X 2

lemma eval_linP (l : Fin 3 → ℝ) (v : Pt) : eval v (linP l) = lin l v := by simp [linP, lin]

lemma linP_isHomogeneous (l : Fin 3 → ℝ) : (linP l).IsHomogeneous 1 :=
  ((isHomogeneous_C_mul_X (l 0) 0).add (isHomogeneous_C_mul_X (l 1) 1)).add
    (isHomogeneous_C_mul_X (l 2) 2)

lemma res_linP (l : Fin 3 → ℝ) :
    res (linP l) = Polynomial.C (l 0) + Polynomial.C (l 1) * Polynomial.X +
      Polynomial.C (l 2) * Polynomial.X ^ 2 := by
  simp [linP, res, Polynomial.C_eq_algebraMap]

variable (S : Finset Pt)

/-- Off-conic points. -/
noncomputable def offC : Finset Pt := S.filter fun v => Qf v ≠ 0
/-- Nodes with `v₀ ≠ 0` (finite node parameter `v₁/v₀`). -/
noncomputable def nodesF : Finset Pt := S.filter fun v => Qf v = 0 ∧ v 0 ≠ 0
/-- Nodes with `v₀ = 0` (node parameter at infinity). -/
noncomputable def nodesI : Finset Pt := S.filter fun v => Qf v = 0 ∧ v 0 = 0
/-- The finite node parameters. -/
noncomputable def params : Finset ℝ := (nodesF S).image fun v => v 1 / v 0
/-- The product of the node factors, `∏ (t - τ)`. -/
noncomputable def nodePoly : Polynomial ℝ := ∏ τ ∈ params S, (Polynomial.X - Polynomial.C τ)

lemma card_split : S.card = (offC S).card + (nodesF S).card + (nodesI S).card := by
  have h2 : (nodesF S).card + (nodesI S).card = (S.filter fun v => Qf v = 0).card := by
    have := card_filter_add_card_filter_not (s := S.filter fun v => Qf v = 0) (fun v => v 0 ≠ 0)
    rw [filter_filter, filter_filter] at this
    simpa only [nodesF, nodesI, not_not] using this
  have h1 := card_filter_add_card_filter_not (s := S) (fun v => Qf v ≠ 0)
  simp only [not_not] at h1
  unfold offC
  omega

variable {S}

lemma card_nodesI_le_one {γ : Pt → ℝ} (hc : IsClean S γ) : (nodesI S).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro v hv w hw
  obtain ⟨hvS, hvQ, hv0⟩ := mem_filter.mp hv
  obtain ⟨hwS, hwQ, hw0⟩ := mem_filter.mp hw
  simp only [Qf] at hvQ hwQ
  have hv1 : v 1 = 0 := by rw [hv0] at hvQ; nlinarith
  have hw1 : w 1 = 0 := by rw [hw0] at hwQ; nlinarith
  have hv2 : v 2 ≠ 0 := by
    intro h2; apply hc.1 v hvS; funext k; fin_cases k <;> simp [hv0, hv1, h2]
  have := hc.2.2 v hvS w hwS (w 2 / v 2) (by
    funext k; fin_cases k <;> simp [hv0, hv1, hw0, hw1]; field_simp)
  exact this.symm

lemma card_params {γ : Pt → ℝ} (hc : IsClean S γ) : (params S).card = (nodesF S).card := by
  apply Finset.card_image_of_injOn
  intro v hv w hw h
  obtain ⟨hvS, hvQ, hv0⟩ := mem_filter.mp (mem_coe.mp hv)
  obtain ⟨hwS, hwQ, hw0⟩ := mem_filter.mp (mem_coe.mp hw)
  simp only [Qf] at hvQ hwQ
  simp only at h
  have h' : v 1 * w 0 = w 1 * v 0 := by field_simp at h; linarith
  have e2 : w 0 * v 0 * (w 2 * v 0 - w 0 * v 2) = 0 := by
    linear_combination v 0 ^ 2 * hwQ - w 0 ^ 2 * hvQ - (v 0 * w 1 + w 0 * v 1) * h'
  have e2' : w 2 * v 0 - w 0 * v 2 = 0 := by
    rcases mul_eq_zero.mp e2 with h0 | h0
    · exact absurd h0 (mul_ne_zero hw0 hv0)
    · exact h0
  have := hc.2.2 v hvS w hwS (w 0 / v 0) (by
    funext k; fin_cases k <;> simp <;> field_simp <;> linarith)
  exact this.symm

lemma nodePoly_monic : (nodePoly S).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun τ _ => Polynomial.monic_X_sub_C τ

lemma nodePoly_natDegree : (nodePoly S).natDegree = (params S).card := by
  unfold nodePoly
  rw [Polynomial.natDegree_prod_of_monic _ _ fun τ _ => Polynomial.monic_X_sub_C τ]
  simp

lemma nodePoly_roots : (nodePoly S).roots.toFinset = params S := by
  unfold nodePoly
  rw [Polynomial.roots_prod_X_sub_C]
  simp

lemma nodePoly_eval {τ : ℝ} (hτ : τ ∈ params S) : (nodePoly S).eval τ = 0 := by
  unfold nodePoly
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero hτ (by simp)

/-- A lifted form vanishes at every node, if its binary form vanishes at the finite node parameters and,
when there is a node at infinity, has no `t^{2j}` term (Lemma 3). -/
lemma sec_vanish_nodes (j : ℕ) (p : Polynomial ℝ) (hp : p.natDegree < 2 * j + 1)
    (hT : ∀ τ ∈ params S, p.eval τ = 0) (hinf : (nodesI S).Nonempty → p.coeff (2 * j) = 0)
    (v : Pt) (hv : v ∈ S) (hQ : Qf v = 0) : eval v (sec j p) = 0 := by
  by_cases h0 : v 0 = 0
  · rw [eval_sec_of_eq j p v h0 hQ, hinf ⟨v, by simp [nodesI, hv, hQ, h0]⟩, mul_zero]
  · rw [eval_sec_of_ne j p hp v h0 hQ, hT _ (mem_image.mpr ⟨v, by simp [nodesF, hv, hQ, h0], rfl⟩),
      mul_zero]

/-! ### Separation (Lemma 4 with `j = 3`, applied to the defect identity) -/

def dot (u w : Pt) : ℝ := u 0 * w 0 + u 1 * w 1 + u 2 * w 2

/-- The linear form `x ↦ ⟨w,w⟩⟨w₀,x⟩ - ⟨w,w₀⟩⟨w,x⟩`: zero at `w`, nonzero at `w₀` if `w ∦ w₀`. -/
def sepVec (w₀ w : Pt) : Fin 3 → ℝ := fun k => dot w w * w₀ k - dot w w₀ * w k

lemma lin_sepVec (w₀ w x : Pt) : lin (sepVec w₀ w) x = dot w w * dot w₀ x - dot w w₀ * dot w x := by
  simp [lin, sepVec, dot]; ring

lemma lin_sepVec_self (w₀ w : Pt) : lin (sepVec w₀ w) w = 0 := by
  rw [lin_sepVec]; simp [dot]; ring

lemma lin_sepVec_ne {γ : Pt → ℝ} (hc : IsClean S γ) {w₀ w : Pt} (h₀ : w₀ ∈ S) (hw : w ∈ S)
    (hne : w ≠ w₀) : lin (sepVec w₀ w) w₀ ≠ 0 := by
  rw [lin_sepVec]
  intro h
  have lag : dot w w * dot w₀ w₀ - dot w w₀ * dot w w₀ =
      (w₀ 0 * w 1 - w₀ 1 * w 0) ^ 2 + (w₀ 0 * w 2 - w₀ 2 * w 0) ^ 2 + (w₀ 1 * w 2 - w₀ 2 * w 1) ^ 2 := by
    simp [dot]; ring
  rw [h] at lag
  have s1 := sq_nonneg (w₀ 0 * w 1 - w₀ 1 * w 0)
  have s2 := sq_nonneg (w₀ 0 * w 2 - w₀ 2 * w 0)
  have s3 := sq_nonneg (w₀ 1 * w 2 - w₀ 2 * w 1)
  have m1 : w₀ 0 * w 1 - w₀ 1 * w 0 = 0 := by nlinarith
  have m2 : w₀ 0 * w 2 - w₀ 2 * w 0 = 0 := by nlinarith
  have m3 : w₀ 1 * w 2 - w₀ 2 * w 1 = 0 := by nlinarith
  apply hne
  have hw0ne : w₀ ≠ 0 := hc.1 w₀ h₀
  have hk : ∃ k, w₀ k ≠ 0 := by
    by_contra hall; push Not at hall; exact hw0ne (funext hall)
  obtain ⟨k, hk⟩ := hk
  apply hc.2.2 w₀ h₀ w hw (w k / w₀ k)
  funext i
  fin_cases k <;> fin_cases i <;> simp at hk ⊢ <;> field_simp <;> linarith

/-- Lemma 4 applied to the defect identity: if some point is off the conic, at least five are. -/
theorem five_le_offC {γ : Pt → ℝ} (hS : Represents S γ) (hc : IsClean S γ)
    (hO : (offC S).Nonempty) : 5 ≤ (offC S).card := by
  by_contra hlt
  push Not at hlt
  obtain ⟨w₀, hw₀⟩ := hO
  have hw₀S : w₀ ∈ S := (mem_filter.mp hw₀).1
  have hw₀Q : Qf w₀ ≠ 0 := (mem_filter.mp hw₀).2
  have hcard1 : 1 ≤ (offC S).card := card_pos.mpr ⟨w₀, hw₀⟩
  set G : MvPolynomial (Fin 3) ℝ :=
    (∏ w ∈ (offC S).erase w₀, linP (sepVec w₀ w)) * linP w₀ ^ (4 - (offC S).card) with hG
  have hGh : G.IsHomogeneous 3 := by
    have h1 := (IsHomogeneous.prod ((offC S).erase w₀) (fun w => linP (sepVec w₀ w)) (fun _ => 1)
      (fun w _ => linP_isHomogeneous _)).mul ((linP_isHomogeneous w₀).pow (4 - (offC S).card))
    have e : ∑ _w ∈ (offC S).erase w₀, (1 : ℕ) + 1 * (4 - (offC S).card) = 3 := by
      rw [sum_const, card_erase_of_mem hw₀, smul_eq_mul, mul_one]; omega
    rw [e] at h1; exact h1
  have hFh : (Qp * G).IsHomogeneous 5 := Qp_isHomogeneous.mul hGh
  have hres : (res (Qp * G)).coeff 4 = 0 := by rw [map_mul, res_Qp, zero_mul]; simp
  rw [← hS _ hFh] at hres
  rw [sum_eq_single w₀] at hres
  · rw [map_mul, eval_Qp] at hres
    have hGw : eval w₀ G ≠ 0 := by
      rw [hG, map_mul, map_pow, map_prod]
      refine mul_ne_zero (prod_ne_zero_iff.mpr fun w hw => ?_) (pow_ne_zero _ ?_)
      · rw [eval_linP]
        exact lin_sepVec_ne hc hw₀S (mem_filter.mp (mem_of_mem_erase hw)).1 (ne_of_mem_erase hw)
      · rw [eval_linP]
        intro h0
        have : dot w₀ w₀ = 0 := by simpa [lin, dot] using h0
        apply hc.1 w₀ hw₀S
        funext k
        have : w₀ 0 ^ 2 + w₀ 1 ^ 2 + w₀ 2 ^ 2 = 0 := by simp [dot] at this; nlinarith
        fin_cases k <;> simp <;> nlinarith [sq_nonneg (w₀ 0), sq_nonneg (w₀ 1), sq_nonneg (w₀ 2)]
    exact mul_ne_zero (hc.2.1 w₀ hw₀S) (mul_ne_zero hw₀Q hGw) hres
  · intro v hv hne
    rw [map_mul, eval_Qp]
    by_cases hQ : Qf v = 0
    · simp [hQ]
    · have hvO : v ∈ (offC S).erase w₀ := mem_erase.mpr ⟨hne, mem_filter.mpr ⟨hv, hQ⟩⟩
      have : eval v G = 0 := by
        rw [hG, map_mul, map_prod]
        rw [prod_eq_zero hvO (by rw [eval_linP]; exact lin_sepVec_self w₀ v), zero_mul]
      simp [this]
  · intro h; exact absurd hw₀S h

end Comon
