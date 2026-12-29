import Proofs.GuPair

/-! # Strict ultra log-concavity under the relaxed slope condition

We apply the compensated argument to an even degree gamma expansion starting
with g₀ = 0. In particular, the boundary pair (0,1) supplies strictness.
-/
namespace GammaULC
open Finset Nat

set_option maxHeartbeats 750000

private theorem wt_first (A B : ℕ) {k : ℕ} (hk : k ≤ 1) :
    0 < wt (A+1) (B+1) k := by
  have eq : wt (A+1) (B+1) k = wt (k+(A+1-k)) (k+(B+1-k)) k := by
    congr 1 <;> omega
  rw [eq, wt_add]
  positivity

private theorem nc_strict_step (V : ℕ → ℝ) (hV : ∀ k, 0 ≤ V k) (h0 : V 0 = 0)
    (h1 : 0 < V 1) {A B : ℕ} (hs : Slope (A+B+2) V) (hAB : A ≤ B) :
    nc V A (B + 2) * nc V (A + 2) B < nc V (A + 1) (B + 1) ^ 2 := by
  rw [nc_eq V (show A < A + 3 by omega), nc_eq V (show A + 2 < A + 3 by omega),
    nc_eq V (show A + 1 < A + 3 by omega)]
  exact strict_compensated_sum (wt (A+1) (B+1)) (wt A (B+2)) (wt (A+2) B)
    V (A+3) ((A:ℝ)+B+2) (((B:ℝ)+2)/(A+1)) (by omega) h0 h1
    (wt_first A B (by omega)) (wt_first A B le_rfl) (by positivity) (by positivity)
    (fun _ hk => wt_zero_left (by omega))
    (fun _ _ hij hj => compensated_pair hAB hij hj V hV hs)

theorem nc_strict (V : ℕ → ℝ) (hV : ∀ k, 0 ≤ V k) (h0 : V 0 = 0)
    (h1 : 0 < V 1) {A B : ℕ} (hs : Slope (A+B+2) V) :
    nc V A (B + 2) * nc V (A + 2) B < nc V (A + 1) (B + 1) ^ 2 := by
  rcases le_total A B with h | h
  · exact nc_strict_step V hV h0 h1 hs h
  · rw [nc_symm V A, nc_symm V (A+2), nc_symm V (A+1), mul_comm]
    exact nc_strict_step V hV h0 h1 (by rw [Nat.add_comm B A]; exact hs) h

private theorem g_nonneg {N : ℕ} {g : ℕ → ℝ} (h0 : g 0 = 0)
    (hpos : ∀ k : ℕ, 1 ≤ k → k ≤ N → 0 < g k)
    (hs : ∀ k : ℕ, N < k → g k = 0) : ∀ k, 0 ≤ g k := by
  rintro (_|k)
  · exact h0.ge
  rcases Nat.lt_or_ge N (k+1) with h|h
  · exact (hs _ h).ge
  exact (hpos _ (by omega) h).le

/-- Strict form of the relaxed gamma transform. -/
theorem gamma_strict_relaxed (N : ℕ) (g : ℕ → ℝ) (h0 : g 0 = 0)
    (hpos : ∀ k : ℕ, 1 ≤ k → k ≤ N → 0 < g k)
    (hs : ∀ k : ℕ, N < k → g k = 0)
    (hex : ∀ i j : ℕ, 1 ≤ i → i < j → j < N →
      let V := fun k => g k / (((2*N).choose k : ℕ) : ℝ)
      ((2:ℝ)*N-i) * (V i * V (j+1) - V (i+1) * V j) ≤ 2 * ((j:ℝ)-i) * V i * V j)
    (i : ℕ) (hi : i + 2 ≤ 2*N) :
    let u := fun k => (gammaPoly (2*N) g).coeff k / (((2*N).choose k : ℕ) : ℝ)
    u i * u (i+2) < u (i+1)^2 := by
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le hi
  let V : ℕ → ℝ := fun k => g k / ((2*N).choose k:ℝ)
  have hv : ∀ k, 0 ≤ V k := fun k => div_nonneg (g_nonneg h0 hpos hs k) (by positivity)
  have hV0 : V 0 = 0 := by simp [V, h0]
  have hV1 : 0 < V 1 :=
    div_pos (hpos 1 le_rfl (by omega)) (by exact_mod_cast Nat.choose_pos (show 1 ≤ 2*N by omega))
  have he : Slope (2*N) V := by
    intro r j hr hj
    have hd : (0:ℝ) ≤ ((↑(2*N):ℝ)-r) :=
      sub_nonneg.mpr (by exact_mod_cast (show r ≤ 2*N by omega))
    have hd' : 0 ≤ (j:ℝ)-r := sub_nonneg.mpr (by exact_mod_cast hr.le)
    have hR := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hd') (hv r)) (hv j)
    by_cases h : r = 0 ∨ j = N
    · have hz : V r * V (j+1) = 0 := by
        rcases h with rfl|rfl
        · rw [hV0, zero_mul]
        · simp [V, hs _ (show j < j + 1 by omega)]
      rw [hz, zero_sub]
      exact (mul_nonpos_of_nonneg_of_nonpos hd
        (neg_nonpos.mpr (mul_nonneg (hv _) (hv _)))).trans hR
    push_cast
    exact hex r j (by omega) hr (by omega)
  have key := nc_strict V hv hV0 hV1 (A:=i) (B:=b) (by
    rw [show i+b+2 = 2*N by omega]; exact he)
  have hg : ∀ k, 2*N < 2*k → g k = 0 := fun k h => hs k (by omega)
  have e0 : 2*N = i + (b + 2) := by omega
  have e1 : 2*N = i + 1 + (b + 1) := by omega
  have c0 := coeff_nc (a := i) (b := b + 2) g (by rw [← e0]; exact hg)
  have c1 := coeff_nc (a := i + 1) (b := b + 1) g (by rw [← e1]; exact hg)
  have c2 := coeff_nc (a := i + 2) (b := b) g (by rw [← hb]; exact hg)
  rw [← e0] at c0
  rw [← e1] at c1
  rw [← hb] at c2
  dsimp only
  rw [c0, c1, c2]
  exact key

/-- Full order, including the support conditions. -/
theorem gamma_ulc_relaxed (N : ℕ) (g : ℕ → ℝ) (h0 : g 0 = 0)
    (hpos : ∀ k : ℕ, 1 ≤ k → k ≤ N → 0 < g k)
    (hs : ∀ k : ℕ, N < k → g k = 0)
    (hex : ∀ i j : ℕ, 1 ≤ i → i < j → j < N →
      let V := fun k => g k / (((2*N).choose k : ℕ) : ℝ)
      ((2:ℝ)*N-i) * (V i * V (j+1) - V (i+1) * V j) ≤ 2 * ((j:ℝ)-i) * V i * V j) :
    IsULC (2*N) (fun i => (gammaPoly (2*N) g).coeff i) where
  nonneg a := by
    rw [coeff_gammaPoly]
    exact sum_nonneg fun k _ => mul_nonneg (g_nonneg h0 hpos hs k) (by split_ifs <;> positivity)
  zero a ha := by
    by_contra hc
    obtain ⟨k, _, _, h, _⟩ := (coeff_ne_iff g (g_nonneg h0 hpos hs)).1 hc
    omega
  niz i j k hij hjk hi hk := by
    have e := g_nonneg h0 hpos hs
    obtain ⟨s, s1, s2, s3, s4⟩ := (coeff_ne_iff g e).1 hi
    obtain ⟨t, t1, t2, t3, t4⟩ := (coeff_ne_iff g e).1 hk
    refine (coeff_ne_iff g e).2 ?_
    rcases Nat.lt_or_ge (2*N) (j + s) with h | h
    · exact ⟨t, t1, by omega, by omega, t4⟩
    · exact ⟨s, s1, by omega, h, s4⟩
  lc a ha := (gamma_strict_relaxed N g h0 hpos hs hex a ha).le

end GammaULC
#print axioms GammaULC.gamma_strict_relaxed
#print axioms GammaULC.gamma_ulc_relaxed
