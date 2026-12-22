import Localisation_II_Samples_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace
namespace LocalisationII.Scatter

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A : H →L[ℂ] H}

def powerAt (A : H →L[ℂ] H) (z y : H) (t : ℝ) : ℝ :=
  ‖⟪y,U A t z⟫_ℂ‖^2

@[fun_prop] theorem power_cont (A : H →L[ℂ] H) (z y : H) : Continuous (powerAt A z y) := by
  unfold powerAt
  fun_prop

def Smooth (A : H →L[ℂ] H) (z : H) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ (y : H) (a b : ℝ), a ≤ b → (∫ t in a..b, powerAt A z y t) ≤ C * ‖y‖^2

theorem samples_to_integral {f : ℝ → ℝ} (hf : Continuous f) (hp : ∀ x, 0 ≤ f x)
    {D : ℝ} (hh : ∀ x : ℝ, ∀ n : ℕ, ∑ j ∈ Finset.range n, f (x+j) ≤ D)
    (a b : ℝ) (hab : a ≤ b) : (∫ t in a..b, f t) ≤ D := by
  obtain ⟨n,hn⟩ := exists_nat_gt (b-a)
  have hv (N : ℕ) : (∫ x in a..a+1, ∑ j ∈ Finset.range N, f (x+j)) ≤ D := by
    have hc := continuous_finsetSum (Finset.range N)
      (f := fun (j : ℕ) (x : ℝ) => f (x+j)) fun j _ => hf.comp (continuous_id.add continuous_const)
    simpa using (intervalIntegral.integral_mono_on (μ := volume) (le_add_of_nonneg_right zero_le_one)
      (hc.intervalIntegrable a (a+1)) (intervalIntegrable_const (c := D)) (fun x _ => hh x N))
  refine (intervalIntegral.integral_mono_interval le_rfl hab (show b ≤ a+n by linarith)
    (Eventually.of_forall hp) (hf.intervalIntegrable _ _)).trans ?_
  have he := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (n := n) (a := fun j : ℕ => a+j) (f := f) (fun _ _ => hf.intervalIntegrable _ _)
  have h := hv n
  rw [intervalIntegral.integral_finsetSum (f := fun j : ℕ => fun x => f (x+j))
    (fun j _ => (hf.comp (continuous_id.add continuous_const)).intervalIntegrable _ _)] at h
  simp only [intervalIntegral.integral_comp_add_right, add_right_comm a (1:ℝ)] at h
  simpa only [Nat.cast_zero, Nat.cast_add, Nat.cast_one, add_zero, ← add_assoc] using
    (he ▸ (show (∑ j ∈ Finset.range n, ∫ x in a+j..a+↑(j+1:ℕ), f x) ≤ D from
      by simpa only [Nat.cast_add, Nat.cast_one, ← add_assoc] using h) :
      (∫ x in a+(↑(0:ℕ):ℝ)..a+n, f x) ≤ D)

theorem dense_smooth (h : IsSelfAdjoint A) (z : H) (ha : endpointMeasure h z ≪ volume)
    {ε : ℝ} (he : 0 < ε) : ∃ w : H, dist w z < ε ∧ ∃ C, Smooth A w C := by
  obtain ⟨w,hz,N,hb⟩ := smooth_approx h z ha he
  obtain ⟨C,hc,hb'⟩ := bessel h w N hb
  refine ⟨w,hz,C,hc,?_⟩
  intro y a b hab
  apply samples_to_integral (power_cont _ _ _) (fun t => sq_nonneg _) _ a b hab
  intro x n
  apply hb' y (Finset.range n) (fun j => x+j)
  intro i j hij
  refine ⟨(i:ℤ)-j, sub_ne_zero.mpr (by exact_mod_cast hij), ?_⟩
  push_cast
  ring

theorem Smooth.tail {z : H} {C : ℝ} (hs : Smooth A z C) (y : H)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t in atTop, ∀ b : ℝ, t ≤ b → (∫ u in t..b, powerAt A z y u) < ε := by
  let f := powerAt A z y
  have hi (a b : ℝ) : IntervalIntegrable f volume a b := (power_cont _ _ _).intervalIntegrable _ _
  let F := fun t : ℝ => ∫ x in (0:ℝ)..t, f x
  let S := F '' Ici 0
  have hb : BddAbove S := ⟨C*‖y‖^2, by
    rintro _ ⟨t,ht,rfl⟩
    exact hs.2 y 0 t ht⟩
  obtain ⟨_,⟨u,hu,rfl⟩,hlt⟩ := exists_lt_of_lt_csSup
    (show S.Nonempty from ⟨F 0,0,mem_Ici.mpr le_rfl,rfl⟩) (sub_lt_self _ he)
  filter_upwards [eventually_ge_atTop u] with t ht
  intro b htb
  have h1 : F b ≤ sSup S := le_csSup hb ⟨b,mem_Ici.mpr ((mem_Ici.mp hu).trans (ht.trans htb)),rfl⟩
  have h2 : F u ≤ F t := intervalIntegral.integral_mono_interval le_rfl hu ht
    (Eventually.of_forall (fun _ => sq_nonneg _)) (hi 0 t)
  have h3 : F t + (∫ x in t..b, f x) = F b :=
    intervalIntegral.integral_add_adjacent_intervals (hi 0 t) (hi t b)
  change (∫ x in t..b, f x) < ε
  linarith
end LocalisationII.Scatter
