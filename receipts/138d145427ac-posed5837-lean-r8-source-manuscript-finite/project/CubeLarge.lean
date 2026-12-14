import CubeEdges
noncomputable section
open Polynomial Finset
namespace Trinomial.Cubic

set_option maxHeartbeats 1600000


namespace Data
variable {d q : ℕ} {A B : ℤ[X]} (h : Data d q A B)
include h

lemma large_first (hq : q = 5 ∨ q = 7) {j : ℕ} (hj : 0 < j) (hj' : 2*j ≤ 3*d)
    (hc : (diff A).coeff j ≠ 0) (hl : ∀ i < j, (diff A).coeff i = 0) :
    q = 5 ∧ j = d+1 ∧ (diff A).coeff j = 1 := by
  have e := (h.edges (i:=j) (by omega) hl).1
  have u := h.bound (by omega) (by omega) hj (by omega)
  rw [tri_coeff,if_neg (by omega : j ≠ 3*d+1),if_neg (by omega : j ≠ 2*d+1),
    if_neg hj.ne'] at e
  rcases hq with rfl|rfl <;> norm_num at e <;> split_ifs at e <;> omega

lemma five_absurd (he : 2 ≤ d) (hq : q = 5) (hc : (diff A).coeff (d+1) = 1)
    (hl : ∀ i < d+1, (diff A).coeff i = 0) : False := by
  subst q
  have ej := h.edges (i:=d+1) (by omega) hl
  rw [hc,show 3*d+1-(d+1) = 2*d by omega] at ej
  have ft : (tri d 5).coeff (2*d) = 0 := by rw [tri_coeff]; split_ifs <;> omega
  rw [ft] at ej
  let R := C (A.coeff 0) * A.reverse - A - X^(d+1)*A
  have hr : R*B = flip A B - tri d 5 - X^(d+1)*tri d 5 := by
    unfold R flip
    rw [h.hf]
    ring
  have hb : B.coeff 0 = 5 ∨ B.coeff 0 = -5 := by
    have e := h.const_prod
    rcases h.hu with u|u <;> rw [u] at e <;> norm_num at e <;> omega
  have eqn (i : ℕ) (hi : i ≤ 2*d) (hz : ∀ k < i, R.coeff k = 0) :
      (flip A B).coeff i - (tri d 5).coeff i -
      (if d+1 ≤ i then (tri d 5).coeff (i-(d+1)) else 0) = R.coeff i * B.coeff 0 := by
    have e := leading_conv B hz
    rw [hr,coeff_sub,coeff_sub,coeff_X_pow_mul'] at e
    exact e
  have hz (i : ℕ) (hi : i ≤ 2*d) : R.coeff i = 0 := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      have e := eqn i hi (fun k hk => ih k hk (by omega))
      by_cases ha : i < d+1
      · rw [if_neg (by omega : ¬ d+1 ≤ i),
          (h.edges (i:=i) (by omega) (fun k hk => hl k (by omega))).1,hl i ha] at e
        rcases hb with b|b <;> rw [b] at e <;> simp at e <;> omega
      rw [if_pos (by omega : d+1 ≤ i)] at e
      by_cases ha' : i = d+1
      · subst i
        have f0 : (tri d 5).coeff 0 = -5 := by simp [tri_coeff]
        rw [Nat.sub_self,f0,ej.1] at e
        rcases hb with b|b <;> rw [b] at e <;> norm_num at e <;> omega
      have f : (tri d 5).coeff i = 0 := by rw [tri_coeff]; split_ifs <;> omega
      have f' : (tri d 5).coeff (i-(d+1)) = 0 ∨ (tri d 5).coeff (i-(d+1)) = 1 := by
        rw [tri_coeff]; split_ifs <;> omega
      have u := h.bound (j:=i) (by decide) (by decide) (by omega) (by omega)
      rcases hb with b|b <;> rw [b] at e <;> omega
  have et := eqn (2*d) le_rfl (fun k hk => hz _ (by omega))
  rw [hz _ le_rfl,zero_mul,ej.2,ft,if_pos (by omega : d+1 ≤ 2*d), tri_coeff] at et
  split_ifs at et <;> omega

theorem large_symmetric (hq : q = 5 ∨ q = 7) : diff A = 0 := by
  by_contra hn
  obtain ⟨j,hj,hj',hc,hl⟩ := h.first hn
  obtain ⟨hq',rfl,hc'⟩ := h.large_first hq hj hj' hc hl
  exact h.five_absurd (by omega) hq' hc' hl

#print axioms large_symmetric

end Data
end Trinomial.Cubic
