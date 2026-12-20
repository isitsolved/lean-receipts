import B26.Constant
import Mathlib.Analysis.Complex.Basic

/-!
Use adjacent orbitals within each site. A row is specified by the singleton
sites D, a choice E ⊆ D of the first orbital, and a set of double sites S.
A compatible column has the opposite singleton choices and double sites T.
If the state has only empty and double sites the vacant sites are
(U ∖ D) ∖ (S ∪ T). The coefficient matrix is block diagonal after relabeling
columns and absorbing the fermionic sign into each row.
-/
namespace B26
open Finset
noncomputable section
variable {ι : Type*} [DecidableEq ι]

abbrev Coeff (ι : Type*) := Finset ι → ℂ

def mag (x : Coeff ι) (s : Finset ι) : ℝ := ‖x s‖

def mass (U : Finset ι) (x : Coeff ι) : ℝ := energy U (mag x)

def block (V : Finset ι) (x y z : Coeff ι) : ℂ :=
  ∑ s ∈ V.powerset, ∑ t ∈ (V \ s).powerset, x s * y t * z ((V \ s) \ t)

omit [DecidableEq ι] in
lemma mass_nn (U : Finset ι) (x : Coeff ι) : 0 ≤ mass U x := energy_nn _ _

omit [DecidableEq ι] in
lemma mass_le {V U : Finset ι} (h : V ⊆ U) (z : Coeff ι) : mass V z ≤ mass U z :=
  sum_le_sum_of_subset_of_nonneg (powerset_mono.mpr h) fun _ _ _ => sq_nonneg _

lemma block_le (V : Finset ι) (x y z : Coeff ι) :
    ‖block V x y z‖ ≤ triple V (mag x) (mag y) (mag z) := by
  unfold block triple mag
  refine (norm_sum_le _ _).trans (sum_le_sum fun s _ => ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun t _ => ?_)
  simp

def Sized (V : Finset ι) (s k : ℕ) (x : Coeff ι) :=
  ∀ t ⊆ V, 2*t.card+s ≠ k → x t = 0

omit [DecidableEq ι] in
lemma Sized.mag_supported {V U : Finset ι} {s k a : ℕ} {x : Coeff ι}
    (h : Sized U s k x) (hsub : V ⊆ U) (he : k = 2*a+s) :
    Supported V a (mag x) := by
  intro t ht hn
  simp [mag,h t (ht.trans hsub) (by omega)]

/-- In a sector of s split pairs, the two remaining degrees have each
dropped by s. The bound uses integer division, so it applies to either parity. -/
theorem block_bound {U V : Finset ι} {s k l c : ℕ} {x y z : Coeff ι}
    (hsub : V ⊆ U) (he : 2*V.card + 2*s = k + l + 2*c)
    (hx : Sized V s k x) (hy : Sized V s l y) (hz : Sized U 0 (2*c) z) :
    ‖block V x y z‖^2 ≤
      (yang (k/2) (l/2) c * mass U z * mass V x) * mass V y := by
  by_cases ex : ∃ a b, k = 2*a+s ∧ l = 2*b+s
  · obtain ⟨a,b,hk,hl⟩ := ex
    have h := block_le V x y z
    have h' := pair_bound V a b c (mag x) (mag y) (mag z) (by omega)
      (hx.mag_supported Subset.rfl hk) (hy.mag_supported Subset.rfl hl)
      (hz.mag_supported hsub (by omega)) ((norm_nonneg _).trans h)
    refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (h'.trans ?_)
    change yang a b c * mass V x * mass V y * mass V z ≤ _
    rw [show yang a b c * mass V x * mass V y * mass V z =
        yang a b c * mass V z * mass V x * mass V y by ring]
    apply mul_le_mul_of_nonneg_right _ (mass_nn ..)
    apply mul_le_mul_of_nonneg_right _ (mass_nn ..)
    exact mul_le_mul (yang_mono c (by omega) (by omega))
      (mass_le hsub z) (mass_nn ..) (yang_pos ..).le
  · have hn : block V x y z = 0 := by
      refine sum_eq_zero fun t ht => sum_eq_zero fun u hu => ?_
      by_cases h : 2*t.card+s = k
      · have hh : 2*u.card+s ≠ l := fun e => ex ⟨t.card,u.card,h.symm,e.symm⟩
        rw [hy u ((mem_powerset.mp hu).trans sdiff_subset) hh]
        simp
      · rw [hx t (mem_powerset.mp ht) h]
        simp
    rw [hn, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (mul_nonneg (mul_nonneg (yang_pos ..).le (mass_nn ..))
      (mass_nn ..)) (mass_nn ..)

end
end B26
