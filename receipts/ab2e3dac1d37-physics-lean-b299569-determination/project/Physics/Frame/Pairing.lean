import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

section
/-! A radial route to the topology of the separating reflection. -/
namespace FieldTheory.Foundation
open Set Metric

section Radial
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Positive scaling preserves membership of a cone. Radial normalization then
exhibits its sphere section as a continuous image of the cone. -/
theorem radial_connected {C : Set E} {r : ℝ} (hr : 0 < r) (hz : (0:E) ∉ C)
    (scale : ∀ a : ℝ, 0 < a → ∀ x ∈ C, a • x ∈ C) (hC : IsConnected C) :
    IsConnected (sphere (0:E) r ∩ C) := by
  let f : E → E := fun x => (r * ‖x‖⁻¹) • x
  have cont : ContinuousOn f C := by
    intro x hx
    apply (ContinuousAt.smul (continuousAt_const.mul
      (ContinuousAt.inv₀ continuousAt_id.norm ?_)) continuousAt_id).continuousWithinAt
    exact norm_ne_zero_iff.mpr (fun h => hz (h ▸ hx))
  have image_eq : f '' C = sphere (0:E) r ∩ C := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hyn : 0 < ‖y‖ := norm_pos_iff.mpr (fun h => hz (h ▸ hy))
      refine ⟨?_, scale _ (by positivity) y hy⟩
      simp [f, norm_smul, hr.le,
        mul_assoc, inv_mul_cancel₀ hyn.ne']
    · intro hx
      exact ⟨x, hx.2, by simp [f, mem_sphere_zero_iff_norm.mp hx.1, mul_inv_cancel₀ hr.ne']⟩
  rw [← image_eq]
  exact hC.image f cont

/-- Codimension at least two cannot separate a positive-radius sphere. -/
theorem sphere_complement_connected {K : Submodule ℝ E}
    (codim : 1 < Module.rank ℝ (E ⧸ K)) {r : ℝ} (hr : 0 < r) :
    IsConnected (sphere (0:E) r ∩ (K : Set E)ᶜ) := by
  apply radial_connected hr
  · simp
  · intro a ha x hxa h
    apply hxa
    change x ∈ K
    simpa [smul_smul, inv_mul_cancel₀ ha.ne'] using K.smul_mem a⁻¹ h
  · exact isConnected_compl_of_one_lt_codim codim
end Radial

def components {E : Type*} [TopologicalSpace E] (S : Set E) : Set (Set E) :=
  (fun x => connectedComponentIn S x) '' S

def twoComponents {E : Type*} [TopologicalSpace E] (S : Set E) : Prop :=
  ∃ a b : Set E, a ≠ b ∧ components S = {a,b}

private theorem two_open_pieces {E : Type*} [TopologicalSpace E] {S U W : Set E}
    (uo : IsOpen U) (wo : IsOpen W) (disj : Disjoint U W) (cover : S ⊆ U ∪ W)
    (uconn : IsConnected (S ∩ U)) (wconn : IsConnected (S ∩ W)) : twoComponents S := by
  have each (x : E) (hx : x ∈ S ∩ U) : connectedComponentIn S x = S ∩ U := by
    apply Subset.antisymm
    · have hc := connectedComponentIn_subset S x
      have hd := isPreconnected_connectedComponentIn (x := x) (F := S)
      have hsub := hd.subset_left_of_subset_union uo wo disj (hc.trans cover)
        ⟨x, mem_connectedComponentIn hx.1, hx.2⟩
      exact fun _ h => ⟨hc h, hsub h⟩
    · exact uconn.2.subset_connectedComponentIn hx inter_subset_left
  have each' (x : E) (hx : x ∈ S ∩ W) : connectedComponentIn S x = S ∩ W := by
    apply Subset.antisymm
    · have hc := connectedComponentIn_subset S x
      have hd := isPreconnected_connectedComponentIn (x := x) (F := S)
      have hsub := hd.subset_right_of_subset_union uo wo disj (hc.trans cover)
        ⟨x, mem_connectedComponentIn hx.1, hx.2⟩
      exact fun _ h => ⟨hc h, hsub h⟩
    · exact wconn.2.subset_connectedComponentIn hx inter_subset_left
  obtain ⟨u, hu⟩ := uconn.1
  obtain ⟨w, hw⟩ := wconn.1
  refine ⟨S ∩ U, S ∩ W, ?_, ?_⟩
  · intro h
    exact Set.disjoint_left.mp disj hu.2 ((h ▸ hu).2)
  · ext A
    constructor
    · rintro ⟨x, hx, rfl⟩
      rcases cover hx with hx' | hx'
      · simp [each x ⟨hx,hx'⟩]
      · simp [each' x ⟨hx,hx'⟩]
    · intro h
      rcases h with h | h
      · change A = S ∩ U at h
        exact ⟨u, hu.1, (each u hu).trans h.symm⟩
      · change A ∈ ({S ∩ W} : Set (Set E)) at h
        exact ⟨w, hw.1, (each' w hw).trans (mem_singleton_iff.mp h).symm⟩

section Hyperplane
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem positive_half_sphere (L : E →L[ℝ] ℝ) (nonzero : Function.Surjective L)
    {r : ℝ} (hr : 0 < r) : IsConnected (sphere (0:E) r ∩ {x | 0 < L x}) := by
  apply radial_connected hr
  · simp
  · intro a ha x hx
    change 0 < L (a • x)
    rw [map_smul]
    exact mul_pos ha hx
  · obtain ⟨x, hx⟩ := nonzero 1
    exact ⟨⟨x, by change 0 < L x; rw [hx]; exact zero_lt_one⟩,
      ((convex_Ioi (𝕜 := ℝ) (0:ℝ)).linear_preimage L.toLinearMap).isPreconnected⟩

/-- A hyperplane meets the sphere in an equator with exactly two complementary
components, detected by the signs of its defining functional. -/
theorem hyperplane_separates_sphere (L : E →L[ℝ] ℝ) (surj : Function.Surjective L)
    {r : ℝ} (hr : 0 < r) :
    twoComponents (sphere (0:E) r ∩ (LinearMap.ker L.toLinearMap : Set E)ᶜ) := by
  let U : Set E := {x | 0 < L x}
  let W : Set E := {x | L x < 0}
  have cover : (LinearMap.ker L.toLinearMap : Set E)ᶜ = U ∪ W := by
    ext x
    change (¬ L x = 0) ↔ (0 < L x ∨ L x < 0)
    exact ⟨fun h => (lt_or_gt_of_ne h).symm, fun h => h.elim (fun hp => hp.ne') (fun hn => hn.ne)⟩
  apply two_open_pieces (U := U) (W := W) (isOpen_lt continuous_const L.continuous)
    (isOpen_lt L.continuous continuous_const)
  · exact Set.disjoint_left.mpr (fun _ hp hn => (lt_asymm (show 0 < L _ from hp) (show L _ < 0 from hn)).elim)
  · rw [cover]; exact inter_subset_right
  · rw [cover, inter_assoc]
    convert positive_half_sphere L surj hr using 1
    exact congrArg (sphere (0:E) r ∩ ·) (inter_eq_right.mpr subset_union_left)
  · rw [cover, inter_assoc, inter_eq_right.mpr subset_union_right]
    have negsurj : Function.Surjective (-L) := by
      intro a
      obtain ⟨x, hx⟩ := surj (-a)
      exact ⟨x, by simp [hx]⟩
    simpa [W] using positive_half_sphere (-L) negsurj hr

omit [NormedSpace ℝ E] in
private theorem no_two_of_preconnected {S : Set E} (conn : IsPreconnected S) :
    ¬ twoComponents S := by
  rintro ⟨a,b,ne,he⟩
  have hall : components S ⊆ {S} := by
    rintro A ⟨x, hx, rfl⟩
    simpa using conn.connectedComponentIn hx
  have ha : a ∈ components S := by simp [he]
  have hb : b ∈ components S := by simp [he]
  exact ne ((mem_singleton_iff.mp (hall ha)).trans (mem_singleton_iff.mp (hall hb)).symm)

/-- The sphere condition is precisely a single lost dimension of the fixed space. -/
theorem two_components_iff_codim_one [FiniteDimensional ℝ E] (K : Submodule ℝ E)
    {r : ℝ} (hr : 0 < r) :
    twoComponents (sphere (0:E) r ∩ (K : Set E)ᶜ) ↔ Module.finrank ℝ (E ⧸ K) = 1 := by
  constructor
  · intro h
    by_contra hn
    rcases Nat.eq_zero_or_pos (Module.finrank ℝ (E ⧸ K)) with hzero | hpos
    · have := (Module.finrank_eq_zero_iff_of_free ℝ (E ⧸ K)).mp hzero
      have ht : (K : Set E)ᶜ = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro x hx
        exact hx ((Submodule.Quotient.mk_eq_zero (p := K)).mp (Subsingleton.elim _ _))
      rw [ht, inter_empty] at h
      exact no_two_of_preconnected isPreconnected_empty h
    · have hdim : 1 < Module.finrank ℝ (E ⧸ K) := by omega
      have hrank : 1 < Module.rank ℝ (E ⧸ K) := by
        rw [← Module.finrank_eq_rank]
        exact_mod_cast hdim
      exact no_two_of_preconnected (sphere_complement_connected hrank hr).2 h
  · intro h
    obtain ⟨e⟩ := Module.nonempty_linearEquiv_of_finrank_eq_one h
    let F : E →ₗ[ℝ] ℝ := e.symm.toLinearMap.comp K.mkQ
    let L : E →L[ℝ] ℝ := ⟨F, F.continuous_of_finiteDimensional⟩
    have surj : Function.Surjective L := e.symm.surjective.comp K.mkQ_surjective
    have ker : LinearMap.ker L.toLinearMap = K := by
      ext x
      change e.symm (K.mkQ x) = 0 ↔ x ∈ K
      rw [← e.symm.map_zero, e.symm.injective.eq_iff, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
    rw [← ker]
    exact hyperplane_separates_sphere L surj hr

/-- Quotienting out the fixed space retains exactly the negative eigenspace. -/
def negative (T : E →ₗ[ℝ] E) := LinearMap.ker (T + LinearMap.id)
def fixed (T : E →ₗ[ℝ] E) := LinearMap.ker (T - LinearMap.id)

theorem mem_negative (T : E →ₗ[ℝ] E) (x : E) :
    x ∈ negative T ↔ T x = -x := add_eq_zero_iff_eq_neg

theorem mem_fixed (T : E →ₗ[ℝ] E) (x : E) :
    x ∈ fixed T ↔ T x = x := sub_eq_zero

theorem negative_is_range {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : E →ₗ[ℝ] E) (h : Function.Involutive T) :
    LinearMap.range (T - LinearMap.id) = LinearMap.ker (T + LinearMap.id) := by
  ext x
  change (∃ y, T y - y = x) ↔ T x + x = 0
  constructor
  · rintro ⟨y, rfl⟩
    rw [map_sub, h y]
    abel
  · intro hx
    have he := add_eq_zero_iff_eq_neg.mp hx
    refine ⟨(-1/2 : ℝ) • x, ?_⟩
    rw [map_smul, he]
    module

theorem separating_iff_negative_one [FiniteDimensional ℝ E]
    (T : E →ₗ[ℝ] E) (invol : Function.Involutive T) {r : ℝ} (hr : 0 < r) :
    twoComponents (sphere (0:E) r ∩ (fixed T : Set E)ᶜ) ↔
      Module.finrank ℝ (negative T) = 1 := by
  rw [two_components_iff_codim_one _ hr]
  have h := (T - LinearMap.id).quotKerEquivRange.finrank_eq
  rw [negative_is_range T invol] at h
  change Module.finrank ℝ (E ⧸ fixed T) = Module.finrank ℝ (negative T) at h
  rw [h]

end Hyperplane
end FieldTheory.Foundation
end

section
/-! ## Determination and the marked carrier
Here a determination is the complete image of a fibre, not an arbitrarily chosen witness.
-/
namespace FieldTheory.Foundation
open Set
open scoped BigOperators Matrix

def MU {S : Type*} (valid : S → Prop) (entails : S → S → Prop) : Prop :=
  ∃ p q, valid p ∧ entails p q

section Carrier
variable {n : ℕ}

/-- The labelled Gram matrix is forced, entry by entry, by the squared readings
and positivity on each certainty. The identity also realizes those readings. -/
theorem gram_identity (M : Matrix (Fin n) (Fin n) ℝ) :
    (∀ i, 0 < M i i) ∧ (∀ i j, (M i j)^2 = if i = j then 1 else 0) ↔ M = 1 := by
  constructor
  · rintro ⟨positive, square⟩
    ext i j
    by_cases h : i = j
    · subst j
      simp
      have hs := square i i
      simp at hs
      rcases hs with hs | hs
      · exact hs
      · linarith [positive i]
    · simp [h]
      have hs := square i j
      simpa [h] using hs
  · rintro rfl
    simp only [Matrix.one_apply, ↓reduceIte, zero_lt_one, implies_true, true_and]
    intro i j
    split <;> norm_num
end Carrier

section Reflection
variable {m : ℕ}
local notation "I" => Fin (m+3)
local notation "V" => (I → ℝ)

noncomputable def mean (x : V) : ℝ := (∑ j, x j) / (m+3 : ℕ)
noncomputable def theta (x : V) : V := fun i => x i - 2 * mean x

def PermInvariant (M : Matrix I I ℝ) : Prop :=
  ∀ (p : Equiv.Perm I) i j, M (p i) (p j) = M i j

theorem uniform_entries (M : Matrix I I ℝ) (h : PermInvariant M) :
    ∃ a b : ℝ, ∀ i j, M i j = if i = j then a else b := by
  refine ⟨M 0 0, M 0 1, ?_⟩
  intro i j
  by_cases e : i = j
  · subst j
    simpa using (h (Equiv.swap 0 i) 0 0)
  · let p : Equiv.Perm I := Equiv.swap 0 i
    have hi : p 0 = i := Equiv.swap_apply_left 0 i
    have hj : p 1 ≠ i := by
      rw [← hi, ne_eq, p.injective.eq_iff]
      intro hzero
      have hv : (1:ℕ) = 0 := congrArg Fin.val hzero
      omega
    let r : Equiv.Perm I := Equiv.swap (p 1) j
    have r0 : r i = i := Equiv.swap_apply_of_ne_of_ne (Ne.symm hj) e
    have r1 : r (p 1) = j := Equiv.swap_apply_left _ _
    simpa [Equiv.trans_apply, hi, r0, r1, e] using (h (p.trans r) 0 1)

theorem uniform_action (M : Matrix I I ℝ) {a b : ℝ}
    (h : ∀ i j, M i j = if i = j then a else b) (x : V) (i : I) :
    (M *ᵥ x) i = (a-b) * x i + b * (∑ j, x j) := by
  simp only [Matrix.mulVec, dotProduct, h]
  calc
    _ = ∑ j, ((if i = j then (a-b) * x j else 0) + b * x j) := by
      apply Finset.sum_congr rfl
      intro j _
      split_ifs <;> ring
    _ = _ := by simp [Finset.sum_add_distrib, Finset.mul_sum]

def oneline (T : V → V) : Prop :=
  (∃ x : V, x ≠ 0 ∧ T x = -x) ∧
  ∀ u v : V, u ≠ 0 → T u = -u → T v = -v → ∃ r : ℝ, ∀ i, v i = r * u i

theorem unique_counting_reflection (M : Matrix I I ℝ) (perm : PermInvariant M)
    (invol : Function.Involutive fun x => M *ᵥ x)
    (negline : oneline fun x => M *ᵥ x) :
    ∀ x, M *ᵥ x = theta x := by
  obtain ⟨a, b, h⟩ := uniform_entries M perm
  let d := a-b
  let s := d + b * (m+3 : ℕ)
  have hs : (0:ℝ) < (m+3 : ℕ) := by positivity
  have hzero (x : V) (hx : ∑ j, x j = 0) (i : I) :
      (M *ᵥ x) i = d * x i := by rw [uniform_action M h, hx, mul_zero, add_zero]
  let u : V := fun i => (if i = 0 then 1 else 0) - (if i = 1 then 1 else 0)
  let v : V := fun i => (if i = 0 then 1 else 0) - (if i = 2 then 1 else 0)
  have hu : ∑ i, u i = 0 := by simp [u, Finset.sum_sub_distrib]
  have hv : ∑ i, v i = 0 := by simp [v, Finset.sum_sub_distrib]
  have h01 : (0 : I) ≠ 1 := fun h => by
    have : (0:ℕ) = 1 := congrArg Fin.val h
    omega
  have h02 : (0 : I) ≠ 2 := fun h => by
    have : (0:ℕ) = 2 := congrArg Fin.val h
    omega
  have h12 : (1 : I) ≠ 2 := fun h => by
    have : (1:ℕ) = 2 := congrArg Fin.val h
    omega
  have hu0 : u 0 = 1 := by simp [u, h01]
  have hu2 : u 2 = 0 := by simp [u, Ne.symm h02, Ne.symm h12]
  have hv2 : v 2 = -1 := by simp [v, Ne.symm h02]
  have sumMu : ∑ j, (M *ᵥ u) j = 0 := by
    simp [hzero u hu, ← Finset.mul_sum, hu]
  have hd2 : d*d = 1 := by
    have hh := congrFun (invol u) (0:I)
    change (M *ᵥ (M *ᵥ u)) 0 = u 0 at hh
    simpa [hzero _ sumMu, hzero u hu, hu0] using hh
  have hd : d = 1 := by
    by_contra hn
    have hneg : d = -1 := by
      have hh := (mul_eq_zero.mp (show (d-1)*(d+1)=0 by nlinarith [hd2])).resolve_left (sub_ne_zero.mpr hn)
      linarith
    have un : M *ᵥ u = -u := by ext i; simp [hzero u hu, hneg]
    have vn : M *ᵥ v = -v := by ext i; simp [hzero v hv, hneg]
    have une : u ≠ 0 := by
      intro he
      have hh := congrFun he (0:I)
      simp [hu0] at hh
    obtain ⟨r, hr⟩ := negline.2 u v une un vn
    have hh := hr 2
    rw [hu2, hv2, mul_zero] at hh
    norm_num at hh
  have constAct (r : ℝ) (i : I) : (M *ᵥ (fun _ => r)) i = s*r := by
    rw [uniform_action M h]
    simp [s, d, Finset.sum_const]
    ring
  have hs2 : s*s = 1 := by
    have hc : (M *ᵥ (fun _ => 1)) = fun _ => s := funext fun i => by simp [constAct]
    have hh := congrFun (invol (fun _ => 1)) (0:I)
    change (M *ᵥ (M *ᵥ (fun _ => 1))) 0 = 1 at hh
    rw [hc, constAct] at hh
    exact hh
  have hsn : s ≠ 1 := by
    intro he
    have hb : b = 0 := by
      have hh := show s = d + b * (m+3 : ℕ) from rfl
      rw [he, hd] at hh
      rcases mul_eq_zero.mp (show b * (m+3 : ℕ) = 0 by linarith) with hb | hb
      · exact hb
      · exact (ne_of_gt hs hb).elim
    obtain ⟨x, hn, hx⟩ := negline.1
    apply hn
    ext i
    have hi := congrFun hx i
    change (M *ᵥ x) i = -x i at hi
    rw [uniform_action M h, show a-b=d by rfl, hd, hb] at hi
    change x i = 0
    simp at hi
    linarith
  have hsm : s = -1 := by
    have hh : (s-1)*(s+1)=0 := by nlinarith [hs2]
    have he := (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr hsn)
    linarith
  intro x
  ext i
  rw [uniform_action M h, show a-b=d by rfl, hd, one_mul, theta, mean]
  have hb : b * (m+3 : ℕ) = -2 := by
    have hh := show s = d + b * (m+3 : ℕ) from rfl
    rw [hsm, hd] at hh
    linarith
  have hb' : b = -2 / (m+3 : ℕ) := (eq_div_iff (ne_of_gt hs)).mpr hb
  rw [hb']
  ring

theorem mean_theta (x : V) : mean (theta x) = -mean x := by
  have hn : (0:ℝ) < (m+3 : ℕ) := by positivity
  simp [mean, theta, Finset.sum_sub_distrib, Finset.sum_const]
  field_simp
  ring

theorem theta_involutive : Function.Involutive (theta (m := m)) := by
  intro x
  funext i
  rw [theta, mean_theta, theta]
  ring

noncomputable def euclidean (x y : V) : ℝ := ∑ i, x i * y i
noncomputable def lorentz (x y : V) : ℝ := euclidean (theta x) y

theorem lorentz_recovers_euclidean (x y : V) : lorentz (theta x) y = euclidean x y := by
  rw [lorentz, theta_involutive x]

theorem lorentz_symmetric (x y : V) : lorentz x y = lorentz y x := by
  simp only [lorentz, euclidean, theta, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [show (∑ i, x i * y i) = ∑ i, y i * x i by simp only [mul_comm]]
  unfold mean
  ring

theorem theta_isometry (x y : V) : euclidean (theta x) (theta y) = euclidean x y := by
  change lorentz x (theta y) = _
  rw [lorentz_symmetric, lorentz_recovers_euclidean]
  simp [euclidean, mul_comm]

open Matrix in
noncomputable def euclideanAction (M : Matrix I I ℝ) :
    EuclideanSpace ℝ I →ₗ[ℝ] EuclideanSpace ℝ I :=
  (EuclideanSpace.equiv (𝕜 := ℝ) (ι := I)).symm.toLinearEquiv.toLinearMap.comp
    (M.mulVecLin.comp (EuclideanSpace.equiv (𝕜 := ℝ) (ι := I)).toLinearEquiv.toLinearMap)

/-- The two-component condition on the actual Euclidean sphere forces the
counting reflection; this uses no choice of preferred label. -/
theorem separating_counting_reflection (M : Matrix I I ℝ) (perm : PermInvariant M)
    (invol : Function.Involutive (euclideanAction M)) {r : ℝ} (hr : 0 < r)
    (h : twoComponents (Metric.sphere (0 : EuclideanSpace ℝ I) r ∩
      (fixed (euclideanAction M) : Set (EuclideanSpace ℝ I))ᶜ)) :
    ∀ x, M *ᵥ x = theta x := by
  let e : EuclideanSpace ℝ I ≃L[ℝ] V := EuclideanSpace.equiv I ℝ
  let T := euclideanAction M
  have Tcoord (x : V) : T (e.symm x) = e.symm (M *ᵥ x) := by
    change e.symm (M *ᵥ e (e.symm x)) = e.symm (M *ᵥ x)
    rw [e.apply_symm_apply]
  have matrix_invol : Function.Involutive fun x => M *ᵥ x := by
    intro x
    apply e.symm.injective
    change e.symm (M *ᵥ (M *ᵥ x)) = e.symm x
    rw [← Tcoord, ← Tcoord]
    exact invol (e.symm x)
  have hn (x : V) : M *ᵥ x = -x ↔ e.symm x ∈ negative T := by
    rw [mem_negative, Tcoord, ← map_neg, e.symm.injective.eq_iff]
  obtain ⟨basis⟩ := Module.nonempty_linearEquiv_of_finrank_eq_one
    ((separating_iff_negative_one T invol hr).mp h)
  have b0 : (basis 1 : EuclideanSpace ℝ I) ≠ 0 := by
    have hh : basis 1 ≠ 0 := by simp
    exact fun h => hh (Subtype.ext h)
  have col (x : negative T) :
      (x : EuclideanSpace ℝ I) = (basis.symm x) • (basis 1 : EuclideanSpace ℝ I) := by
    have h := basis.map_smul (basis.symm x) (1:ℝ)
    rw [smul_eq_mul, mul_one, basis.apply_symm_apply] at h
    exact congrArg Subtype.val h
  apply unique_counting_reflection M perm matrix_invol
  refine ⟨⟨e (basis 1), ?_, (hn _).mpr (by simpa only [e.symm_apply_apply] using (basis 1).property)⟩, ?_⟩
  · exact fun h => b0 (e.injective (h.trans e.map_zero.symm))
  · intro u v une hu hv
    let u' : negative T := ⟨e.symm u, (hn _).mp hu⟩
    let v' : negative T := ⟨e.symm v, (hn _).mp hv⟩
    have c0 : basis.symm u' ≠ 0 := by
      intro hc
      apply une
      have he := col u'
      rw [hc, zero_smul] at he
      exact e.symm.injective (he.trans e.symm.map_zero.symm)
    have equivEq (x : V) (hx : M *ᵥ x = -x) :
        x = basis.symm ⟨e.symm x, (hn x).mp hx⟩ • e (basis 1) := by
      have h := congrArg e (col ⟨e.symm x, (hn x).mp hx⟩)
      simpa using h
    refine ⟨basis.symm v' / basis.symm u', fun i => ?_⟩
    have hh (x : V) (hx : M *ᵥ x = -x) :
        x i = basis.symm ⟨e.symm x, (hn x).mp hx⟩ * (e (basis 1)) i :=
      congrFun (equivEq x hx) i
    rw [hh u hu, hh v hv]
    change _ = basis.symm v' / basis.symm u' * (basis.symm u' * e (basis 1) i)
    field_simp
    ring

noncomputable def thetaMatrix : Matrix I I ℝ :=
  Matrix.of fun i j => if i = j then 1 - 2 / (m+3 : ℕ) else -(2 / (m+3 : ℕ))

theorem thetaMatrix_action (x : V) : thetaMatrix *ᵥ x = theta x := by
  ext i
  rw [uniform_action thetaMatrix (fun _ _ => rfl), theta, mean]
  ring

theorem thetaMatrix_permutation : PermInvariant (thetaMatrix (m := m)) := by
  intro p i j
  change (if p i = p j then _ else _) = if i = j then _ else _
  simp [p.injective.eq_iff]

theorem thetaMatrix_realizes {r : ℝ} (hr : 0 < r) :
    Function.Involutive (euclideanAction (thetaMatrix (m := m))) ∧
    twoComponents (Metric.sphere (0 : EuclideanSpace ℝ I) r ∩
      (fixed (euclideanAction (thetaMatrix (m := m))) : Set (EuclideanSpace ℝ I))ᶜ) := by
  let e : EuclideanSpace ℝ I ≃L[ℝ] V := EuclideanSpace.equiv I ℝ
  let T := euclideanAction (thetaMatrix (m := m))
  have Tcoord (x : V) : T (e.symm x) = e.symm (theta x) := by
    change e.symm (thetaMatrix *ᵥ e (e.symm x)) = e.symm (theta x)
    rw [e.apply_symm_apply, thetaMatrix_action]
  have invol : Function.Involutive T := by
    intro x
    obtain ⟨y, rfl⟩ := e.symm.surjective x
    rw [Tcoord, Tcoord, theta_involutive y]
  let F : EuclideanSpace ℝ I →ₗ[ℝ] ℝ :=
    (∑ j : I, LinearMap.proj j).comp e.toLinearEquiv.toLinearMap
  let L : EuclideanSpace ℝ I →L[ℝ] ℝ := ⟨F, F.continuous_of_finiteDimensional⟩
  have Lapply (x : V) : L (e.symm x) = ∑ i, x i := by simp [L,F]
  have hn : (0:ℝ) < (m+3 : ℕ) := by positivity
  have surj : Function.Surjective L := by
    intro a
    refine ⟨e.symm (fun _ => a / (m+3 : ℕ)), ?_⟩
    rw [Lapply]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have ke : fixed T = LinearMap.ker L.toLinearMap := by
    ext x
    obtain ⟨y, rfl⟩ := e.symm.surjective x
    rw [mem_fixed, Tcoord, e.symm.injective.eq_iff]
    change theta y = y ↔ L (e.symm y) = 0
    rw [Lapply]
    constructor
    · intro h
      have hh := congrFun h (0:I)
      change y 0 - 2 * mean y = y 0 at hh
      have hh' : mean y = 0 := by linarith
      exact (div_eq_zero_iff.mp hh').resolve_right hn.ne'
    · intro h
      funext i
      simp [theta, mean, h]
  exact ⟨invol, by rw [ke]; exact hyperplane_separates_sphere L surj hr⟩

/-- Existence and exclusion in one statement: the admissible reflection set is
a singleton for every calibrated positive radius. -/
theorem reflection_determination {r : ℝ} (hr : 0 < r) :
    {M : Matrix I I ℝ | PermInvariant M ∧ Function.Involutive (euclideanAction M) ∧
      twoComponents (Metric.sphere (0 : EuclideanSpace ℝ I) r ∩
        (fixed (euclideanAction M) : Set (EuclideanSpace ℝ I))ᶜ)} =
      {thetaMatrix} := by
  ext M
  constructor
  · rintro ⟨p, inv, sep⟩
    apply Set.mem_singleton_iff.mpr
    apply Matrix.ext_iff_mulVec.mpr
    intro x
    rw [thetaMatrix_action, separating_counting_reflection M p inv hr sep]
  · intro h
    obtain rfl := Set.mem_singleton_iff.mp h
    exact ⟨thetaMatrix_permutation, thetaMatrix_realizes hr⟩

/-- Adding orthogonality to the stated grounds leaves the answer unchanged:
the unique member already preserves the dot product. -/
theorem orthogonal_reflection_determination {r : ℝ} (hr : 0 < r) :
    {M : Matrix I I ℝ | PermInvariant M ∧ Function.Involutive (euclideanAction M) ∧
      twoComponents (Metric.sphere (0 : EuclideanSpace ℝ I) r ∩
        (fixed (euclideanAction M) : Set (EuclideanSpace ℝ I))ᶜ) ∧
      ∀ x y, euclidean (M *ᵥ x) (M *ᵥ y) = euclidean x y} = {thetaMatrix} := by
  ext M
  constructor
  · rintro ⟨p, inv, sep, _⟩
    apply Set.mem_singleton_iff.mpr
    apply Matrix.ext_iff_mulVec.mpr
    intro x
    rw [thetaMatrix_action, separating_counting_reflection M p inv hr sep]
  · intro h
    obtain rfl := Set.mem_singleton_iff.mp h
    obtain ⟨inv, sep⟩ := thetaMatrix_realizes (m := m) hr
    exact ⟨thetaMatrix_permutation, inv, sep, fun x y => by
      rw [thetaMatrix_action, thetaMatrix_action, theta_isometry]⟩

end Reflection
end FieldTheory.Foundation
end

section
/-! The reflected adjoint on the shared scalar and Cartan carrier. -/

namespace FieldTheory.RealForm

variable {Z T : Type*}

/-! The fixed matrices are precisely the real matrices skew for the signed
form. Marking a single negative line gives the Lorentz signature. -/

open Complex

def sign (b : Bool) : ℝ := if b then -1 else 1

def wickEntry (bi bj : Bool) (a : ℝ) : ℂ :=
  if bi = bj then a else if bi then (a : ℂ) * Complex.I else -(a : ℂ) * Complex.I

def unwound (bi bj : Bool) (z : ℂ) : ℝ :=
  if bi = bj then z.re else if bi then z.im else -z.im

def survivesTwist (bi bj : Bool) (z : ℂ) : Prop :=
  if bi = bj then z.im = 0 else z.re = 0

theorem twist_iff_real_imaginary (bi bj : Bool) (z : ℂ) :
    (if bi = bj then star z else -star z) = z ↔ survivesTwist bi bj z := by
  cases bi <;> cases bj <;>
    simp only [survivesTwist, Bool.false_eq_true, Bool.true_eq_false, ite_false, ite_true]
  all_goals
    constructor
    · intro h
      first
      | have h := congrArg Complex.re h
        simp at h
        linarith
      | have h := congrArg Complex.im h
        simp at h
        linarith
    · intro h
      apply Complex.ext <;> simp [h]

theorem unwound_wick (bi bj : Bool) (a : ℝ) :
    unwound bi bj (wickEntry bi bj a) = a := by
  cases bi <;> cases bj <;> simp [unwound, wickEntry, Complex.mul_im]

theorem wick_unwound (bi bj : Bool) (z : ℂ) (h : survivesTwist bi bj z) :
    wickEntry bi bj (unwound bi bj z) = z := by
  cases bi <;> cases bj <;> apply Complex.ext <;>
    simp_all [survivesTwist, unwound, wickEntry, Complex.mul_re, Complex.mul_im]

theorem wick_skew_iff (bi bj : Bool) (a b : ℝ) :
    wickEntry bi bj a + wickEntry bj bi b = 0 ↔ sign bi * a + sign bj * b = 0 := by
  cases bi <;> cases bj <;> rw [Complex.ext_iff] <;>
    simp [wickEntry, sign, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im] <;>
    constructor <;> intro h <;> linarith

/-- The Wick matrix map is invertible on the fixed-point skew matrices. -/
theorem fixed_skew_iff_signed {ι : Type*} (negative : ι → Bool) (Z : ι → ι → ℂ) :
    (∀ i j, Z i j + Z j i = 0 ∧
      (if negative i = negative j then star (Z i j) else -star (Z i j)) = Z i j) ↔
      ∃! A : ι → ι → ℝ,
        (∀ i j, Z i j = wickEntry (negative i) (negative j) (A i j)) ∧
        ∀ i j, sign (negative i) * A i j + sign (negative j) * A j i = 0 := by
  constructor
  · intro h
    let A := fun i j => unwound (negative i) (negative j) (Z i j)
    have hZ i j : Z i j = wickEntry (negative i) (negative j) (A i j) :=
      (wick_unwound _ _ _ ((twist_iff_real_imaginary _ _ _).mp (h i j).2)).symm
    refine ⟨A, ⟨hZ, ?_⟩, ?_⟩
    · intro i j
      apply (wick_skew_iff _ _ _ _).mp
      rw [← hZ i j, ← hZ j i]
      exact (h i j).1
    · intro A' h'
      funext i j
      change A' i j = unwound (negative i) (negative j) (Z i j)
      rw [h'.1 i j, unwound_wick]
  · rintro ⟨A, ⟨hZ, hA⟩, _⟩ i j
    constructor
    · rw [hZ i j, hZ j i]
      exact (wick_skew_iff _ _ _ _).mpr (hA i j)
    · apply (twist_iff_real_imaginary _ _ _).mpr
      rw [hZ i j]
      cases negative i <;> cases negative j <;>
        simp [survivesTwist, wickEntry, Complex.mul_re]

theorem wick_mul_entry (a b c : Bool) (x y : ℝ) :
    wickEntry a b x * wickEntry b c y = wickEntry a c (x * y) := by
  cases a <;> cases b <;> cases c <;> simp [wickEntry] <;>
     simp [mul_assoc, mul_left_comm, Complex.I_mul_I] <;> ring

theorem wick_add_entry (a b : Bool) (x y : ℝ) :
    wickEntry a b (x+y) = wickEntry a b x + wickEntry a b y := by
  cases a <;> cases b <;> simp [wickEntry, add_mul]
  exact add_comm _ _

theorem wick_neg_entry (a b : Bool) (x : ℝ) :
    wickEntry a b (-x) = -wickEntry a b x := by
  cases a <;> cases b <;> simp [wickEntry]

def wickMatrix {ι : Type*} (negative : ι → Bool) (M : Matrix ι ι ℝ) : Matrix ι ι ℂ :=
  fun i j => wickEntry (negative i) (negative j) (M i j)

/-- The same entry map is multiplicative: the middle sign cancels before
summing. This identifies the bracket, not just the vector space. -/
theorem wick_matrix_mul {ι : Type*} [Fintype ι] (negative : ι → Bool)
    (A B : Matrix ι ι ℝ) :
    wickMatrix negative (A*B) = wickMatrix negative A * wickMatrix negative B := by
  classical
  ext i j
  simp only [wickMatrix, Matrix.mul_apply, wick_mul_entry]
  generalize (Finset.univ : Finset ι) = u
  induction u using Finset.induction_on with
  | empty => cases negative i <;> cases negative j <;> simp [wickEntry]
  | @insert k u hk ih =>
    simp only [Finset.sum_insert hk, wick_add_entry, ih]

theorem wick_matrix_bracket {ι : Type*} [Fintype ι] (negative : ι → Bool)
    (A B : Matrix ι ι ℝ) :
    wickMatrix negative (A*B-B*A) =
      wickMatrix negative A * wickMatrix negative B -
        wickMatrix negative B * wickMatrix negative A := by
  rw [← wick_matrix_mul, ← wick_matrix_mul]
  ext i j
  simp [wickMatrix, sub_eq_add_neg, wick_add_entry, wick_neg_entry]

end FieldTheory.RealForm
end
