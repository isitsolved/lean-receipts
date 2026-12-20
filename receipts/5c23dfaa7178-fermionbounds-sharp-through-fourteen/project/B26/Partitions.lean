import B26.Scalar
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp

/-!
The three inputs give coefficients on sets of occupied pair sites.
A complementary triple of sets is counted once, in the order specified.
-/
namespace B26
noncomputable section
open Finset
variable {ι : Type*} [DecidableEq ι]

def fac (n : ℕ) : ℝ := n.factorial

@[simp] lemma fac_zero : fac 0 = 1 := by simp [fac]

lemma fac_pos (n : ℕ) : 0 < fac n := by
  unfold fac; exact_mod_cast Nat.factorial_pos n

lemma fac_succ (n : ℕ) : fac (n+1) = ((n:ℝ)+1) * fac n := by
  simp [fac, Nat.factorial_succ]

def weight (n a : ℕ) := fac a * fac (n-a) / fac n

def factor (n a b c : ℕ) := fac a * fac b * fac c / fac n

lemma weight_pos (n a : ℕ) : 0 < weight n a :=
  div_pos (mul_pos (fac_pos _) (fac_pos _)) (fac_pos _)

lemma factor_pos (n a b c : ℕ) : 0 < factor n a b c :=
  div_pos (mul_pos (mul_pos (fac_pos _) (fac_pos _)) (fac_pos _)) (fac_pos _)

def Supported (U : Finset ι) (a : ℕ) (f : Finset ι → ℝ) :=
  ∀ s ⊆ U, s.card ≠ a → f s = 0

def takeSite (i : ι) (f : Finset ι → ℝ) (s : Finset ι) := f (insert i s)

def energy (U : Finset ι) (f : Finset ι → ℝ) := ∑ s ∈ U.powerset, f s ^ 2

def rms (U : Finset ι) (a : ℕ) (f : Finset ι → ℝ) :=
  Real.sqrt (weight U.card a * energy U f)

def triple (U : Finset ι) (f g h : Finset ι → ℝ) :=
  ∑ s ∈ U.powerset, ∑ t ∈ (U \ s).powerset, f s * g t * h ((U \ s) \ t)

variable {U : Finset ι} {a b c : ℕ} {f g h : Finset ι → ℝ} {i : ι}

omit [DecidableEq ι] in
lemma energy_nn (U : Finset ι) (f : Finset ι → ℝ) : 0 ≤ energy U f :=
  sum_nonneg fun _ _ => sq_nonneg _

omit [DecidableEq ι] in
lemma rms_nn (U : Finset ι) (a : ℕ) (f : Finset ι → ℝ) : 0 ≤ rms U a f :=
  Real.sqrt_nonneg _

omit [DecidableEq ι] in
lemma rms_sq (U : Finset ι) (a : ℕ) (f : Finset ι → ℝ) :
    (rms U a f)^2 = weight U.card a * energy U f :=
  Real.sq_sqrt (mul_nonneg (weight_pos _ _).le (energy_nn _ _))

lemma Supported.skip (hf : Supported (insert i U) a f) : Supported U a f :=
  fun s hs => hf s (hs.trans (subset_insert _ _))

lemma Supported.take (hf : Supported (insert i U) a f) (hi : i ∉ U) :
    Supported U (a-1) (takeSite i f) := by
  intro s hs hn
  apply hf (insert i s) (insert_subset_insert i hs)
  rw [card_insert_of_notMem (notMem_mono hs hi)]
  omega

lemma Supported.zero_take (hf : Supported (insert i U) 0 f) (s : Finset ι) (hs : s ⊆ U) :
    takeSite i f s = 0 := hf _ (insert_subset_insert i hs) (card_ne_zero_of_mem (mem_insert_self _ _))

lemma energy_insert (hi : i ∉ U) :
    energy (insert i U) f = energy U f + energy U (takeSite i f) :=
  sum_powerset_insert hi (fun s => f s ^ 2)

private lemma del_site (hi : i ∉ U) (s : Finset ι) :
    insert i U \ insert i s = U \ s := by
  ext j
  by_cases e : j = i
  · subst j; simp [hi]
  · simp [e]

lemma triple_insert (hi : i ∉ U) :
    triple (insert i U) f g h =
    triple U (takeSite i f) g h + triple U f (takeSite i g) h + triple U f g (takeSite i h) := by
  unfold triple
  rw [sum_powerset_insert hi, add_comm, add_assoc]
  congr 1
  · exact sum_congr rfl fun s _ => by rw [del_site hi]; rfl
  · rw [← sum_add_distrib]
    refine sum_congr rfl fun s hs => ?_
    have hi' := notMem_mono (mem_powerset.mp hs) hi
    have hi'' : i ∉ U \ s := notMem_mono sdiff_subset hi
    rw [insert_sdiff_of_notMem _ hi', sum_powerset_insert hi'',add_comm]
    congr 1
    · exact sum_congr rfl fun t _ => by rw [del_site hi'']; rfl
    · refine sum_congr rfl fun t ht => ?_
      rw [insert_sdiff_of_notMem _ (notMem_mono (mem_powerset.mp ht) hi'')]
      rfl


lemma w_left (d a : ℕ) :
    (d+1:ℝ) * weight (d+1) (a+1) = (a+1:ℝ) * weight d a := by
  unfold weight
  rw [Nat.succ_sub_succ_eq_sub, fac_succ a, fac_succ d]
  have hn : (d:ℝ)+1 ≠ 0 := by positivity
  have h := fac_pos d
  field_simp

lemma w_right {d a : ℕ} (hle : a ≤ d) :
    (d+1:ℝ) * weight (d+1) a = (d+1-(a:ℝ)) * weight d a := by
  unfold weight
  rw [show d+1-a = d-a+1 by omega, fac_succ (d-a), fac_succ d, Nat.cast_sub hle]
  have hn : (d:ℝ)+1 ≠ 0 := by positivity
  have h := fac_pos d
  field_simp
  ring

lemma rms_insert (hi : i ∉ U) (hf : Supported (insert i U) a f) :
    (U.card+1:ℝ) * rms (insert i U) a f ^ 2 =
      (a:ℝ) * rms U (a-1) (takeSite i f) ^ 2 +
      (U.card+1-(a:ℝ)) * rms U a f ^ 2 := by
  simp only [rms_sq, card_insert_of_notMem hi, energy_insert hi]
  rw [mul_add, mul_add, add_comm]
  congr 1
  · cases a with
    | zero =>
      have e : energy U (takeSite i f) = 0 := by
        refine sum_eq_zero fun s hs => ?_
        rw [hf.zero_take s (mem_powerset.mp hs)]; norm_num
      simp [e]
    | succ a =>
      rw [← mul_assoc, w_left, mul_assoc]
      simp
  · by_cases h : a ≤ U.card
    · rw [← mul_assoc, w_right h, mul_assoc]
    · have e : energy U f = 0 := by
        refine sum_eq_zero fun s hs => ?_
        have hsub := mem_powerset.mp hs
        rw [hf.skip s hsub (by have := card_le_card hsub; omega)]
        norm_num
      simp [e]

lemma factor_left (d a b c : ℕ) :
    (d+1:ℝ) * factor (d+1) (a+1) b c = (a+1:ℝ) * factor d a b c := by
  unfold factor
  rw [fac_succ a, fac_succ d]
  have hn : (d:ℝ)+1 ≠ 0 := by positivity
  have h := fac_pos d
  field_simp

lemma factor_mid (d a b c : ℕ) :
    (d+1:ℝ) * factor (d+1) a (b+1) c = (b+1:ℝ) * factor d a b c := by
  unfold factor
  rw [fac_succ b, fac_succ d]
  have hn : (d:ℝ)+1 ≠ 0 := by positivity
  have h := fac_pos d
  field_simp

lemma factor_right (d a b c : ℕ) :
    (d+1:ℝ) * factor (d+1) a b (c+1) = (c+1:ℝ) * factor d a b c := by
  unfold factor
  rw [fac_succ c, fac_succ d]
  have hn : (d:ℝ)+1 ≠ 0 := by positivity
  have h := fac_pos d
  field_simp

end
end B26
