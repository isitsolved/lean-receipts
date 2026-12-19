import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators

/-! The negative-slack estimate for the finite Gram comparison.
Only block sums, not the absolute values of tail entries, are used here. -/

namespace Erdos104.Negative
open Finset

variable {α : Type*} {V : Finset α}
    {D tail : α → α → ℝ} {r : α → ℝ} {R ε : ℝ}

/-- Inside a cell, nonnegative total tail and nonnegative off-diagonal D
protect the average slack up to the diameter error and one diagonal cost. -/
theorem oneCell (C : Finset α) (hR : 0 ≤ R)
    (diag : ∀ i ∈ C, -R ≤ D i i)
    (off : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → 0 ≤ D i j)
    (total : 0 ≤ ∑ i ∈ C, ∑ j ∈ C, tail i j)
    (upper : ∀ i ∈ C, ∀ j ∈ C, D i j + tail i j ≤ (r i + r j)/2 + ε) :
    -(∑ i ∈ C, r i) ≤ R + ε * C.card := by
  classical
  obtain hc|hc := C.eq_empty_or_nonempty
  · simpa [hc] using hR
  have pos : 0 < (C.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hc)
  have low (i) (hi : i ∈ C) : -R ≤ ∑ j ∈ C, D i j := by
    calc
      -R = ∑ j ∈ C, if i=j then -R else 0 :=
        (sum_ite_eq_of_mem _ i (fun _ => -R) hi).symm
      _ ≤ _ := by
        apply sum_le_sum
        intro j hj
        split
        · subst j
          exact diag _ hi
        · exact off _ hi _ hj (by assumption)
  have hl := sum_le_sum low
  rw [sum_const,nsmul_eq_mul] at hl
  have up (i) (hi : i ∈ C) (j) (hj : j ∈ C) :
      D i j + tail i j ≤ (2:ℝ)⁻¹*r i + (2:ℝ)⁻¹*r j + ε := by
    have h := upper i hi j hj
    linarith only [h]
  have hu := sum_le_sum (fun i hi => sum_le_sum (up i hi))
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at hu
  apply le_of_mul_le_mul_left _ pos
  linarith only [hl,total,hu]

/-- Bound by the number of occupied codes among negative-slack vertices only.
The partition need not be injective or surjective. -/
theorem partition {κ : Type*} [DecidableEq κ] (code : α → κ)
    (hR : 0 ≤ R) (hε : 0 ≤ ε)
    (diag : ∀ i ∈ V, -R ≤ D i i)
    (off : ∀ i ∈ V, ∀ j ∈ V, i ≠ j → 0 ≤ D i j)
    (total : ∀ C ⊆ V, 0 ≤ ∑ i ∈ C, ∑ j ∈ C, tail i j)
    (upper : ∀ i ∈ V, ∀ j ∈ V, code i = code j →
      D i j + tail i j ≤ (r i + r j)/2 + ε) :
    ∑ i ∈ V, max (-r i) 0 ≤
      ((V.filter fun i => r i < 0).image code).card * R + ε * V.card := by
  let T := V.filter fun i => r i < 0
  let I := T.image code
  let C := fun k => T.filter fun i => code i = k
  have sub (k) : C k ⊆ V := (filter_subset _ T).trans (filter_subset _ _)
  have bound (k) : ∑ i ∈ C k, -r i ≤ R + ε * (C k).card := by
    rw [sum_neg_distrib]
    apply oneCell (C k) hR (fun i hi => diag i (sub k hi))
      (fun i hi j hj => off i (sub k hi) j (sub k hj)) (total _ (sub k))
    intro i hi j hj
    exact upper i (sub k hi) j (sub k hj) ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  have maxsum : ∑ i ∈ V, max (-r i) 0 = ∑ i ∈ T, -r i := by
    unfold T
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    split
    · exact max_eq_left (neg_nonneg.mpr (le_of_lt (by assumption)))
    · exact max_eq_right (neg_nonpos.mpr (le_of_not_gt (by assumption)))
  have maps (i) (hi : i ∈ T) : code i ∈ I := mem_image_of_mem _ hi
  have hc : ∑ k ∈ I, ((C k).card : ℝ) = (T.card : ℝ) := by
    simpa [C] using sum_fiberwise_of_maps_to maps (fun _ => (1:ℝ))
  calc
    _ = ∑ k ∈ I, ∑ i ∈ C k, -r i :=
      maxsum.trans (sum_fiberwise_of_maps_to maps (fun i => -r i)).symm
    _ ≤ ∑ k ∈ I, (R + ε * (C k).card) := sum_le_sum (fun k _ => bound k)
    _ = I.card * R + ε * T.card := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,hc]
    _ ≤ _ := add_le_add (le_refl _)
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_filter_le _ _)) hε)

/-- A coarser version which just charges a known bound on the cell count. -/
theorem cells {κ : Type*} [DecidableEq κ] (code : α → κ) {m : ℕ}
    (size : ((V.filter fun i => r i < 0).image code).card ≤ m)
    (hR : 0 ≤ R) (hε : 0 ≤ ε)
    (diag : ∀ i ∈ V, -R ≤ D i i)
    (off : ∀ i ∈ V, ∀ j ∈ V, i ≠ j → 0 ≤ D i j)
    (total : ∀ C ⊆ V, 0 ≤ ∑ i ∈ C, ∑ j ∈ C, tail i j)
    (upper : ∀ i ∈ V, ∀ j ∈ V, code i = code j →
      D i j + tail i j ≤ (r i + r j)/2 + ε) :
    ∑ i ∈ V, max (-r i) 0 ≤ m * R + ε * V.card :=
  (partition code hR hε diag off total upper).trans
    (add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr size) hR) (le_refl _))

/-- A bounded interval admits a finite code without using floor, and also
when the interval and the mesh are zero. -/
theorem interval (M : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) :
    ∃ tag : ℝ → Fin (2*M+1), ∀ x y : ℝ, |x| ≤ M*δ → |y| ≤ M*δ →
      tag x = tag y → (x-y)^2 ≤ δ^2 := by
  have pick (x : ℝ) : ∃ k : Fin (2*M+1), |x| ≤ M*δ →
      (k.val:ℝ)*δ ≤ x + M*δ ∧ x + M*δ ≤ (k.val+1:ℝ)*δ := by
    by_cases hx : |x| ≤ M*δ
    · let S := (range (2*M+1)).filter fun k : ℕ => (k:ℝ)*δ ≤ x + M*δ
      have h : S.Nonempty := by
        refine ⟨0,mem_filter.mpr ⟨mem_range.mpr (Nat.succ_pos _),?_⟩⟩
        have hh := (abs_le.mp hx).1
        push_cast
        linarith only [hh]
      obtain ⟨k,hk,hm⟩ := S.exists_max_image id h
      have lt := mem_range.mp (mem_filter.mp hk).1
      refine ⟨⟨k,lt⟩,fun _ => ⟨(mem_filter.mp hk).2,?_⟩⟩
      change x + M*δ ≤ (k+1:ℝ)*δ
      by_cases hs : k+1 < 2*M+1
      · by_contra! hlt
        have hmem : k+1 ∈ S := mem_filter.mpr ⟨mem_range.mpr hs, by simpa using hlt.le⟩
        exact (Nat.not_succ_le_self k) (hm (k+1) hmem)
      · have he : k=2*M := by omega
        rw [he]
        push_cast
        linarith only [(abs_le.mp hx).2,hδ]
    · exact ⟨⟨0,Nat.succ_pos _⟩,fun h => (hx h).elim⟩
  choose tag htag using pick
  refine ⟨tag,fun x y hx hy he => ?_⟩
  have ha := htag x hx
  have hb := htag y hy
  rw [he] at ha
  rw [sq_le_sq,abs_of_nonneg hδ]
  apply abs_le.mpr
  constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2]

/-- The Euclidean squared diameter of each cell is at most d·δ². -/
theorem cube {d : ℕ} (u : α → Fin d → ℝ) (M : ℕ) (δ : ℝ) (hδ : 0 ≤ δ)
    (norm : ∀ i ∈ V, ∑ k, (u i k)^2 ≤ ((M:ℝ)*δ)^2) :
    ∃ code : α → Fin d → Fin (2*M+1), ∀ i ∈ V, ∀ j ∈ V, code i = code j →
      ∑ k, (u i k - u j k)^2 ≤ (d:ℝ)*δ^2 := by
  obtain ⟨tag,ht⟩ := interval M δ hδ
  have co (i) (hi : i ∈ V) (k : Fin d) : |u i k| ≤ M*δ := by
    have hs : (u i k)^2 ≤ ∑ t, (u i t)^2 := single_le_sum (f:=fun t => (u i t)^2)
      (fun _ _ => sq_nonneg _) (mem_univ k)
    simpa only [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) M) hδ)] using
      sq_le_sq.mp (hs.trans (norm i hi))
  refine ⟨fun i k => tag (u i k),fun i hi j hj he => ?_⟩
  calc
    _ ≤ ∑ _ : Fin d, δ^2 :=
      sum_le_sum fun k _ => ht _ _ (co i hi k) (co j hj k) (congrFun he k)
    _ = _ := by simp

/-- Direct squared-radius form. The first cost is one diagonal bound per
possible grid cell; the second is half the squared diameter times |V|. -/
theorem gridSq {d : ℕ} (u : α → Fin d → ℝ) (M : ℕ) (δ : ℝ)
    (hR : 0 ≤ R) (hδ : 0 ≤ δ) (span : R ≤ ((M:ℝ)*δ)^2)
    (norm : ∀ i ∈ V, ∑ k, (u i k)^2 ≤ R)
    (diag : ∀ i ∈ V, -R ≤ D i i)
    (off : ∀ i ∈ V, ∀ j ∈ V, i ≠ j → 0 ≤ D i j)
    (total : ∀ C ⊆ V, 0 ≤ ∑ i ∈ C, ∑ j ∈ C, tail i j)
    (decomp : ∀ i ∈ V, ∀ j ∈ V,
      D i j = (r i + r j)/2 + (∑ k, (u i k - u j k)^2)/2 - tail i j) :
    ∑ i ∈ V, max (-r i) 0 ≤
      (2*(M:ℝ)+1)^d * R + (d*δ^2/2) * V.card := by
  classical
  obtain ⟨code,hc⟩ := cube (V:=V) u M δ hδ (fun i hi => (norm i hi).trans span)
  have size : ((V.filter fun i => r i < 0).image code).card ≤ (2*M+1)^d := by
    simpa only [Fintype.card_fun,Fintype.card_fin] using
      card_le_univ ((V.filter fun i => r i < 0).image code)
  have up (i) (hi : i ∈ V) (j) (hj : j ∈ V) (he : code i = code j) :
      D i j + tail i j ≤ (r i + r j)/2 + d*δ^2/2 := by
    linarith only [hc i hi j hj he,decomp i hi j hj]
  have hn := div_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) (sq_nonneg δ))
    (by norm_num : (0:ℝ) ≤ 2)
  have h := cells code size hR hn diag off total up
  push_cast at h
  exact h

/-- Radius B and coordinate mesh δ. This bound is uniform in the number of
vertices and makes no nonnegativity assumption on the diagonal of D. -/
theorem grid {d : ℕ} (u : α → Fin d → ℝ) (B : ℝ) (M : ℕ) (δ : ℝ)
    (hB : 0 ≤ B) (hδ : 0 ≤ δ) (span : B ≤ M*δ)
    (norm : ∀ i ∈ V, ∑ k, (u i k)^2 ≤ B^2)
    (diag : ∀ i ∈ V, -(B^2) ≤ D i i)
    (off : ∀ i ∈ V, ∀ j ∈ V, i ≠ j → 0 ≤ D i j)
    (total : ∀ C ⊆ V, 0 ≤ ∑ i ∈ C, ∑ j ∈ C, tail i j)
    (decomp : ∀ i ∈ V, ∀ j ∈ V,
      D i j = (r i + r j)/2 + (∑ k, (u i k - u j k)^2)/2 - tail i j) :
    ∑ i ∈ V, max (-r i) 0 ≤
      (2*(M:ℝ)+1)^d * B^2 + (d*δ^2/2) * V.card :=
  gridSq u M δ (sq_nonneg B) hδ (pow_le_pow_left₀ hB span 2) norm diag off total decomp

/-- With mesh √R/(d+1), the per-vertex cost is absorbed by the same
1/√(d+1) term as the covariance tail; the remaining cost is constant
in the number of vertices. This holds also for d = 0 and R = 0. -/
theorem standard {d : ℕ} (u : α → Fin d → ℝ) (hR : 0 ≤ R)
    (norm : ∀ i ∈ V, ∑ k, (u i k)^2 ≤ R)
    (diag : ∀ i ∈ V, -R ≤ D i i)
    (off : ∀ i ∈ V, ∀ j ∈ V, i ≠ j → 0 ≤ D i j)
    (total : ∀ C ⊆ V, 0 ≤ ∑ i ∈ C, ∑ j ∈ C, tail i j)
    (decomp : ∀ i ∈ V, ∀ j ∈ V,
      D i j = (r i + r j)/2 + (∑ k, (u i k - u j k)^2)/2 - tail i j) :
    ∑ i ∈ V, max (-r i) 0 ≤
      (2*(d:ℝ)+3)^d * R + (V.card:ℝ) * R / Real.sqrt (d+1) := by
  let δ := Real.sqrt R / (d+1)
  have hd : 0 < (d:ℝ)+1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos
  have hδ : 0 ≤ δ := div_nonneg (Real.sqrt_nonneg _) hd.le
  have hs : (((d:ℝ)+1)*δ)^2 = R := by
    rw [show ((d:ℝ)+1)*δ = Real.sqrt R from mul_div_cancel₀ _ hd.ne', Real.sq_sqrt hR]
  have span : R ≤ (((d+1:ℕ):ℝ)*δ)^2 := by push_cast; exact hs.ge
  have hm := gridSq u (d+1) δ hR hδ span norm diag off total decomp
  push_cast at hm
  rw [show 2*((d:ℝ)+1)+1=2*(d:ℝ)+3 by ring] at hm
  have h₁ : (d:ℝ)*δ^2/2 ≤ R/(d+1) := by
    apply (le_div_iff₀ hd).mpr
    have h := mul_le_mul_of_nonneg_right (show (d:ℝ)/2 ≤ (d:ℝ)+1 by
      linarith only [hd]) (mul_nonneg (sq_nonneg δ) hd.le)
    linarith only [hs,h]
  have h₂ : Real.sqrt (d+1) ≤ (d:ℝ)+1 := by
    apply (Real.sqrt_le_iff.mpr ⟨hd.le,?_⟩)
    nlinarith only [Nat.cast_nonneg (α:=ℝ) d,sq_nonneg (d:ℝ)]
  have h₃ := div_le_div_of_nonneg_left hR (Real.sqrt_pos.mpr hd) h₂
  refine hm.trans (add_le_add (le_refl _) ?_)
  calc
    _ ≤ (R/Real.sqrt (d+1)) * V.card :=
      mul_le_mul_of_nonneg_right (h₁.trans h₃) (Nat.cast_nonneg _)
    _ = _ := by ring

end Erdos104.Negative
