import B26.PivotCode

/-!
# The linear form for the middle cut with four holes

Clearing the factor five in 12/5 and the least common multiple ten
of the binomial denominators gives 50 times the averaged difference.
-/

namespace B26.Color.FourHoles
open Finset

def separate (t : Tab) : ℤ :=
  if t.u.c = 0 ∧ t.v.c = 0 ∧ t.w.a = 0 ∧ t.w.b = 0 then (-1)^t.v.a else 0

def merged (t : Tab) : ℤ := if t.w.a = 0 then (-1)^t.v.a else 0

def invBin (k : ℕ) : ℤ := ↑(10 / Nat.choose 5 k : ℕ)

def difference (t : Tab) : ℤ := invBin t.v.a * (12 * separate t - 5 * merged t)

def gapCode (n : ℕ) : Packed :=
  sumWith (·+·) 0 (grid 5) fun t => Packed.term t.number (↑n * difference t)

noncomputable section

lemma separate_power (t : Tab) (z : ℂ) :
    t.power (probe z) = (separate t : ℂ) * z ^ t.v.a := by
  simp [Tab.power, probe, rotate, mm, adj, pivot, s23, eye, shear, separate, neg_pow z,
    zero_pow_eq]
  split_ifs <;> simp_all

lemma merged_power (t : Tab) (z : ℂ) :
    t.power (mm (probe z) link) = (merged t : ℂ) * z ^ t.v.a := by
  simp [Tab.power, probe, rotate, mm, adj, pivot, s23, eye, shear, link, merged,
    neg_pow z, zero_pow_eq]

lemma invBin_eq (k : ℕ) (hk : k ≤ 5) : (invBin k : ℝ) = 10 / (Nat.choose 5 k : ℝ) := by
  interval_cases k <;> norm_num [invBin, Nat.choose]

variable {P Q S : Poly Three} {w c d : ℕ → ℝ}

lemma coeff_moment (h : Shape 5 5 4 P Q S)
    (f : ℂ → Mat ℂ) (u : Tab → ℤ)
    (hu : ∀ t z, t.power (f z) = (u t : ℂ) * z ^ t.v.a)
    (hc : ∀ z, evaluate (f z) P = ∑ j ∈ range 6, (c j : ℂ) * z ^ j)
    {k : ℕ} (hk : k ∈ range 6) :
    c k = ∑ t ∈ (grid 5).toFinset,
      if k = t.v.a then (u t : ℝ) * realCoeff P t else 0 := by
  have p : (fun z : ℂ => ∑ j ∈ range 6, (c j : ℂ) * z ^ j) =
      fun z => ∑ t ∈ (grid 5).toFinset,
        (tabCoeff P t * (u t : ℂ)) * z ^ t.v.a := by
    funext z
    rw [← hc, h.expansion]
    simp only [hu, mul_assoc]
  have e := congrArg (extract k) p
  rw [extract_sum, extract_sum, sum_eq_single_of_mem k hk] at e
  · rw [if_pos rfl,one_mul] at e
    have g := congrArg Complex.re e
    rw [Complex.ofReal_re, Complex.re_sum] at g
    refine g.trans (sum_congr rfl fun t _ => ?_)
    by_cases a : k = t.v.a <;> simp [a, Complex.mul_re, tabCoeff, realCoeff, mul_comm]
  · intro j _ he
    rw [if_neg (Ne.symm he),zero_mul]

lemma average_eq (h : Shape 5 5 4 P Q S)
    (f : ℂ → Mat ℂ) (u : Tab → ℤ)
    (hu : ∀ t z, t.power (f z) = (u t : ℂ) * z ^ t.v.a)
    (hc : ∀ z, evaluate (f z) P = ∑ j ∈ range 6, (c j : ℂ) * z ^ j) :
    10 * average 5 c =
      ∑ t ∈ (grid 5).toFinset, (invBin t.v.a : ℝ) * (u t : ℝ) * realCoeff P t := by
  unfold average
  simp only [mul_sum]
  have eq : ∀ k ∈ range (5+1), 10 * (c k / (Nat.choose 5 k : ℝ)) =
      ∑ t ∈ (grid 5).toFinset,
        if k = t.v.a then (invBin k : ℝ) * (u t : ℝ) * realCoeff P t else 0 := by
    intro k hk
    rw [coeff_moment h f u hu hc hk, sum_div, mul_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [invBin_eq k (Nat.le_of_lt_succ (mem_range.mp hk))]
    split <;> ring
  rw [sum_congr rfl eq, sum_comm]
  refine sum_congr rfl fun t ht => ?_
  have hr := (mem_tables.mp (List.mem_toFinset.mp ht)).1
  have hv : t.v.a + t.v.b + t.v.c = 5 := congrArg Row.b hr
  rw [sum_ite_eq', if_pos (mem_range.mpr (by omega))]

theorem gap_rep (h : Shape 5 5 4 P Q S) (hw : Coordinates 5 P w)
    (hc : Moments 5 P c) (hd : MergedMoments 5 P d) (n : ℕ) :
    Packed.Represents w (gapCode n)
      ((n:ℝ) * (12 * (10 * average 5 c) - 5 * (10 * average 5 d))) := by
  rw [average_eq h probe separate separate_power hc.2.2,
    average_eq h (fun z => mm (probe z) link) merged merged_power hd,
    mul_sum, mul_sum, ← sum_sub_distrib, mul_sum,
    List.sum_toFinset _ (show (grid 5).Nodup from tables_nodup ..), ← sumWith_add]
  refine Packed.sumWith_rep fun t ht => ?_
  have e := Packed.term_rep w t.number ((n:ℤ) * difference t)
  rw [hw _ ht] at e
  convert e using 1
  unfold difference
  push_cast
  ring

theorem gap_le (h : Shape 5 5 4 P Q S) (hw : Coordinates 5 P w)
    (hc : Moments 5 P c) (hd : MergedMoments 5 P d) {n : ℕ} (hn : 0 < n)
    {p : Packed} (hpos : PositiveCode w p) (he : agrees p (gapCode n) = true) :
    average 5 d ≤ yang (5/2) (5/2) (4/2) * average 5 c := by
  obtain ⟨x,hx,hp⟩ := hpos
  simp only [agrees, Bool.and_eq_true, decide_eq_true_eq] at he
  rw [hp.eq (gap_rep h hw hc hd n) he.1 he.2] at hx
  have hdiff := nonneg_of_mul_nonneg_right hx (by exact_mod_cast hn)
  have hy : yang (5/2) (5/2) (4/2) = 12/5 := by norm_num [yang,fac,Nat.factorial]
  rw [hy]
  linarith

end
end B26.Color.FourHoles
