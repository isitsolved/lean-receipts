import RationalTail8Growth

/-!
§11. All series in the h-step transfer are absolutely convergent, and
both boundary sums tend to zero. The input assumption concerns only the
highest difference of the data.
-/
noncomputable section
open Finset Filter Topology Trinomial.Residues Trinomial.CommutatorError
namespace Trinomial.RationalTail

lemma term_bound {f : ℤ → ℝ} {h : ℕ} (hs : Summable (zDiff 12 h f))
    (n i j d p : ℕ) (he : i+d+1 = h) (hp : d+p = j+1) :
    ∃ M : ℝ, ∀ k : ℤ, 2*(n+j*12:ℕ) < |k| →
      ‖term f n i j k‖ ≤ M / |(k:ℝ)|^p := by
  obtain ⟨C,hC,hg⟩ := growth_of_summable hs i d he
  refine ⟨C*2^d*(24*(j:ℝ))^j,?_⟩
  intro k hk
  have hk' : 2*((n:ℝ)+j*12) < |(k:ℝ)| := by exact_mod_cast hk
  have h1 : (1:ℝ) ≤ |(k:ℝ)| := by exact_mod_cast (by omega : (1:ℤ) ≤ |k|)
  have hpos : (0:ℝ) < |(k:ℝ)| := by linarith
  have hb : |zDiff 12 i f k| ≤ C*2^d*|(k:ℝ)|^d := by
    rw [mul_assoc,← mul_pow]
    exact (hg k).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith) _) hC)
  rw [term,Real.norm_eq_abs,abs_mul,le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb (abs_nonneg _))
    (by positivity)).trans ?_
  have hx := kernel_decay j n k hk'
  rw [← hp,pow_add] at hx
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ C*2^d))
  ring

theorem summable_transfer {f : ℤ → ℝ} {h : ℕ} (hs : Summable (zDiff 12 h f))
    (n i j : ℕ) (he : i+j = h) : Summable (term f n i j) := by
  cases j with
  | zero =>
    rw [Nat.add_zero] at he
    subst i
    unfold term
    simpa only [G,diff,mul_comm] using conv_summable hs n
  | succ j =>
    obtain ⟨M,hM⟩ := term_bound hs n i (j+1) j 2 (by omega) rfl
    have hg : Summable (fun k : ℤ => 1 / (k:ℝ)^2) :=
      Real.summable_one_div_int_pow.mpr (by decide)
    refine Summable.of_norm_bounded_eventually (hg.mul_left M) ?_
    have hx : ∀ᶠ k : ℤ in cofinite, (2:ℤ)*↑(n+(j+1)*12) < |k| := by
      let L := (2:ℤ)*↑(n+(j+1)*12)
      apply eventually_cofinite.mpr
      refine (Set.finite_Icc (-L) L).subset ?_
      intro k hk
      exact abs_le.mp (le_of_not_gt hk)
    filter_upwards [hx] with k hk
    simpa only [← mul_div_assoc,mul_one,sq_abs] using hM k hk

theorem boundary_vanish {f : ℤ → ℝ} {h : ℕ} (hs : Summable (zDiff 12 h f))
    (n i j : ℕ) (he : i+j+1 = h) (x : ℕ → ℤ)
    (hx : Tendsto (fun m => |(x m:ℝ)|) atTop atTop) :
    Tendsto (fun m => CommutatorError.boundary f n i j (x m)) atTop (𝓝 0) := by
  obtain ⟨M,hM⟩ := term_bound hs (n+12) i j j 1 he rfl
  have ht : ∀ l ∈ range 12,
      Tendsto (fun m => term f (n+12) i j (x m+l)) atTop (𝓝 0) := by
    intro l _
    have hl : Tendsto (fun m => |((x m+l:ℤ):ℝ)|) atTop atTop := by
      apply tendsto_atTop.2
      intro B
      filter_upwards [hx.eventually (eventually_ge_atTop (B+|(l:ℝ)|))] with m hm
      push_cast
      have hh := abs_sub ((x m:ℝ)+l) (l:ℝ)
      rw [add_sub_cancel_right] at hh
      linarith
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_
      ((tendsto_const_nhds (x:=M)).div_atTop hl)
    filter_upwards [hl.eventually (eventually_gt_atTop
      ((2:ℝ)*↑(n+12+j*12:ℕ)))] with m hm
    have hk : (2:ℤ)*↑(n+12+j*12) < |x m+l| := by exact_mod_cast hm
    simpa only [pow_one] using hM _ hk
  simpa only [sum_const_zero,term,CommutatorError.boundary] using tendsto_finsetSum (range 12) ht

/-- Formula (25), including the two boundary limits and existence of
all the intermediate sums under a single highest-difference condition. -/
theorem transfer {f : ℤ → ℝ} {h : ℕ} (hs : Summable (zDiff 12 h f)) (n : ℕ) :
    convolution (zDiff 12 h f) n = ∑' k : ℤ, f k * G h n k := by
  refine formula25 f n h (summable_transfer hs n) ?_ ?_
  · intro i j he
    apply boundary_vanish hs n i j he
    simpa using (tendsto_natCast_atTop_atTop : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop)
  · intro i j he
    apply boundary_vanish hs n i j he
    simpa using (tendsto_natCast_atTop_atTop : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop)

#print axioms summable_transfer
#print axioms boundary_vanish
#print axioms transfer
end Trinomial.RationalTail
