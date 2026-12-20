import B26.TableExpansion
import B26.GramCode

/-!
# Recovering coefficients from the two-by-two corner

With fixed margins the first two entries of each of the first two rows
determine the table. Put ones in the last column and last row. Negating
the four free variables turns the particle–hole substitution into an
ordinary binomial transform, up to a sign on the recovered coefficient.
-/

namespace B26.Color
open Finset
open scoped ComplexConjugate

def Tab.cornerSize (t : Tab) := t.u.a + t.u.b + t.v.a + t.v.b

def Tab.binom (t s : Tab) : ℕ :=
  t.u.a.choose s.u.a * t.u.b.choose s.u.b *
    (t.v.a.choose s.v.a * t.v.b.choose s.v.b)

/-- Interchange the last two colors. -/
def Tab.rot (t : Tab) : Tab :=
  ⟨⟨t.u.a,t.u.c,t.u.b⟩, ⟨t.w.a,t.w.c,t.w.b⟩, ⟨t.v.a,t.v.c,t.v.b⟩⟩

noncomputable section
open Polynomial

/-- Only applied to polynomial functions. -/
def extract (k : ℕ) (f : ℂ → ℂ) :=
  (Function.invFun (fun p : ℂ[X] => fun z => p.eval z) f).coeff k

lemma extract_eval (k : ℕ) (p : ℂ[X]) : extract k (fun z => p.eval z) = p.coeff k := by
  have inj : Function.Injective (fun p : ℂ[X] => fun z => p.eval z) :=
    fun _ _ h => Polynomial.funext fun z => congrFun h z
  exact congrArg (fun q : ℂ[X] => q.coeff k) (Function.leftInverse_invFun inj p)

variable {α : Type}

lemma extract_sum (k : ℕ) (s : Finset α) (f : α → ℂ) (m : α → ℕ) :
    extract k (fun z => ∑ i ∈ s, f i * z ^ m i) =
      ∑ i ∈ s, (if k = m i then (1:ℂ) else 0) * f i := by
  have h := extract_eval k (∑ i ∈ s, C (f i) * X ^ m i)
  simpa only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, finsetSum_coeff, coeff_C_mul,
    coeff_X_pow, mul_comm (G:=ℂ)] using h

lemma extract_shift (k : ℕ) (s : Finset α) (f : α → ℂ) (m : α → ℕ) :
    extract k (fun z => ∑ i ∈ s, f i * (z+1) ^ m i) =
      ∑ i ∈ s, ((m i).choose k : ℂ) * f i := by
  have h := extract_eval k (∑ i ∈ s, C (f i) * (X + 1) ^ m i)
  simpa only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_add, eval_one, eval_X,
    finsetSum_coeff, coeff_C_mul, coeff_X_add_one_pow, mul_comm (G:=ℂ)] using h

def cornerCoeff (s : Tab) (F : ℂ → ℂ → ℂ → ℂ → ℂ) : ℂ :=
  extract s.u.a fun a => extract s.u.b fun b =>
    extract s.v.a fun c => extract s.v.b fun d => F a b c d

lemma corner_plain {s : Tab} {m : ℕ} (hs : s ∈ grid m) (f : Tab → ℂ) :
    cornerCoeff s (fun a b c d => ∑ t ∈ (grid m).toFinset,
      f t * a ^ t.u.a * b ^ t.u.b * c ^ t.v.a * d ^ t.v.b) = f s := by
  simp only [cornerCoeff, extract_sum, ← mul_assoc]
  rw [sum_eq_single_of_mem s (List.mem_toFinset.mpr hs)]
  · simp
  intro t ht he
  by_cases a : s.u.a = t.u.a
  · by_cases b : s.u.b = t.u.b
    · by_cases c : s.v.a = t.v.a
      · have d : s.v.b ≠ t.v.b := fun e =>
          he (Tab.corner_unique hs (List.mem_toFinset.mp ht) a b c e).symm
        simp [d]
      · simp [c]
    · simp [b]
  · simp [a]

lemma corner_shift (s : Tab) (l : Finset Tab) (f : Tab → ℂ) (g : Tab → Tab) :
    cornerCoeff s (fun a b c d => ∑ t ∈ l, f t *
      (a+1) ^ (g t).u.a * (b+1) ^ (g t).u.b *
      (c+1) ^ (g t).v.a * (d+1) ^ (g t).v.b) =
      ∑ t ∈ l, ((g t).binom s : ℂ) * f t := by
  simp only [cornerCoeff, extract_shift, ← mul_assoc, Tab.binom, Nat.cast_mul]

def chart (a b c d : ℂ) : Mat ℂ := fun i j =>
  if i = 0 then (if j = 0 then -a else if j = 1 then -b else 1)
  else if i = 1 then (if j = 0 then -c else if j = 1 then -d else 1)
  else 1

lemma chart_plain (t : Tab) (a b c d : ℂ) :
    t.power (chart a b c d) = (-1 : ℂ) ^ t.cornerSize *
      a ^ t.u.a * b ^ t.u.b * c ^ t.v.a * d ^ t.v.b := by
  simp [chart, Tab.power, Tab.cornerSize, neg_pow a, neg_pow b, neg_pow c, neg_pow d, pow_add]
  ring

lemma chart_pivot {t : Tab} (hc : t.cols.a = 5) (hd : t.cols.b = 5)
    (a b c d : ℂ) :
    t.power (pivot (chart a b c d)) =
      (a+1) ^ t.u.a * (b+1) ^ t.u.b * (c+1) ^ t.v.a * (d+1) ^ t.v.b := by
  have h : (-1:ℂ) ^ (t.u.a+t.v.a+t.w.a) * (-1:ℂ) ^ (t.u.b+t.v.b+t.w.b) = 1 := by
    change (-1:ℂ) ^ t.cols.a * (-1:ℂ) ^ t.cols.b = 1
    rw [hc,hd]
    norm_num
  simp only [pow_add] at h
  have key (x : ℂ) (n : ℕ) : (-x-1)^n = (-1)^n * (x+1)^n := by
    rw [← neg_pow, show -x-1 = -(x+1) by ring]
  simp [chart, pivot, Tab.power, key]
  calc
    _ = ((-1:ℂ)^t.u.a * (-1:ℂ)^t.v.a * (-1:ℂ)^t.w.a *
        ((-1:ℂ)^t.u.b * (-1:ℂ)^t.v.b * (-1:ℂ)^t.w.b)) *
        ((a+1) ^ t.u.a * (b+1) ^ t.u.b * (c+1) ^ t.v.a * (d+1) ^ t.v.b) := by ring
    _ = _ := by rw [h, one_mul]

lemma power_rotate (t : Tab) (M : Mat ℂ) : t.power (rotate M) = t.rot.power M := by
  simp [Tab.power, Tab.rot, rotate, mm, adj, s23, eye]
  ring

lemma chart_extract {s : Tab} {P : Poly Three} {m : ℕ}
    (hs : s ∈ grid m) (hp : bidegree 5 5 m P) :
    cornerCoeff s (fun a b c d => evaluate (chart a b c d) P) =
      tabCoeff P s * (-1:ℂ)^s.cornerSize := by
  simp only [hp.expansion, chart_plain, ← mul_assoc]
  exact corner_plain hs (fun t => tabCoeff P t * (-1:ℂ)^t.cornerSize)

lemma pivot_extract {P Q : Poly Three} (hq : bidegree 5 5 9 Q)
    (g : Tab → Tab) (hg : ∀ t ∈ grid 5, (g t).cols.a = 5 ∧ (g t).cols.b = 5)
    (h : ∀ A : Mat ℂ, A 2 2 = 1 → evaluate A Q =
      ∑ t ∈ (grid 5).toFinset, tabCoeff P t * (g t).power (pivot A))
    {s : Tab} (hs : s ∈ grid 9) :
    realCoeff Q s = ((-1:ℝ)^s.cornerSize) *
      ∑ t ∈ (grid 5).toFinset, ((g t).binom s : ℝ) * realCoeff P t := by
  have e : (fun a b c d => evaluate (chart a b c d) Q) =
      fun a b c d => ∑ t ∈ (grid 5).toFinset, tabCoeff P t *
        (a+1) ^ (g t).u.a * (b+1) ^ (g t).u.b *
        (c+1) ^ (g t).v.a * (d+1) ^ (g t).v.b := by
    funext a b c d
    rw [h _ (by simp [chart])]
    refine sum_congr rfl fun t ht => ?_
    obtain ⟨c₁,c₂⟩ := hg t (List.mem_toFinset.mp ht)
    rw [chart_pivot c₁ c₂]
    ring
  have e' := congrArg (cornerCoeff s) e
  rw [chart_extract hs hq, corner_shift] at e'
  have aux : tabCoeff Q s = (-1:ℂ)^s.cornerSize *
      ∑ t ∈ (grid 5).toFinset, ((g t).binom s : ℂ) * tabCoeff P t := by
    rw [← e', mul_left_comm, ← mul_pow, neg_one_mul, neg_neg, one_pow, mul_one]
  have hsign : (-1:ℂ)^s.cornerSize = ((-1:ℝ)^s.cornerSize : ℝ) := by push_cast; rfl
  rw [hsign] at aux
  have g' := congrArg Complex.re aux
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at g'
  simpa [tabCoeff, realCoeff, Complex.mul_re, Complex.re_sum] using g'

end
end B26.Color
