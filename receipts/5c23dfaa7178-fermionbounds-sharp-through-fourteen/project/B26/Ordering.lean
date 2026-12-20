import B26.Centered

/-!
Fermionic normal ordering with complex coefficients. All the sums are
over ordered sequences of orbitals. The reciprocal factorial removes
the repetitions of each unordered choice.
-/
namespace B26.Color
open Finset B26.Fock
noncomputable section
variable {ι : Type} [LinearOrder ι] [Fintype ι]
variable {p q k : ℕ} {u v : State ι}

def ordered : ℕ → State ι → State ι → State ι → State ι → ℝ
  | 0, u, v, s, t => ip (wedge u (rightCut v s)) t
  | k+1, u, v, s, t => ∑ j, ordered k (ann j u) (ann j v) s t

lemma ordered_neg (k : ℕ) (u v s t : State ι) :
    ordered k (-u) v s t = -ordered k u v s t := by
  induction k generalizing u v with
  | zero =>
    rw [ordered, ordered, ← neg_one_smul ℝ u, wedge_singleL, ip_smul, neg_one_mul]
  | succ k ih =>
    have h (j : ι) : ann j (-u) = -ann j u := by
      funext a
      by_cases ha : j ∈ a <;> simp [ann, ha]
    simp only [ordered,h,ih,sum_neg_distrib]

lemma ordered_pull (hu : Degree p u) (k : ℕ) (hk : k ≤ p) (v s t : State ι) :
    ∑ i, ordered k (ann i u) v s (ann i t) =
      (-1:ℝ)^k * ((p:ℝ)-k) * ordered k u v s t := by
  induction k generalizing p u v with
  | zero =>
    simp only [ordered, ← adjoint, ← cre_wedge_l, ← ip_sum, ← wedge_lsum, number hu,
      wedge_singleL, ip_smul, pow_zero, Nat.cast_zero, sub_zero, one_mul]
  | succ k ih =>
    obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show p ≠ 0 by omega)
    rw [ordered, show (∑ i, ordered (k+1) (ann i u) v s (ann i t)) =
        ∑ i, ∑ j, ordered k (ann j (ann i u)) (ann j v) s (ann i t) by rfl, sum_comm, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp_rw [fun i => eq_neg_of_add_eq_zero_left (ann_anti j i u), ordered_neg]
    rw [sum_neg_distrib, ih (ann_deg hu j) (by omega), pow_succ]
    push_cast
    ring

def normalCoeff (p q k : ℕ) : ℝ :=
  (-1:ℝ)^((p-k)*(q-k)) / (k.factorial : ℝ)

lemma normal_step (p q k : ℕ) :
    ((k:ℝ)+1) * normalCoeff (p+1) (q+1) (k+1) = normalCoeff p q k := by
  rw [normalCoeff,normalCoeff,Nat.succ_sub_succ_eq_sub,Nat.succ_sub_succ_eq_sub,
    Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  field_simp

lemma normal_sign (p q k : ℕ) (h : k ≤ p) (h' : p ≤ q) :
    (-1:ℝ)^(q+1) * normalCoeff p (q+1) k * (-1:ℝ)^k =
      normalCoeff (p+1) (q+1) k := by
  have hpow : (p-k)*(q+1-k)+(q+1)+k = (p+1-k)*(q+1-k)+2*k := by
    rw [show p+1-k=p-k+1 by omega,add_mul,one_mul]
    omega
  unfold normalCoeff
  rw [mul_comm _ (_ / _), div_mul_eq_mul_div, div_mul_eq_mul_div, ← pow_add,
    ← pow_add,hpow,pow_add,pow_mul]
  norm_num

lemma order_step (hu : Degree (p+1) u) (hv : Degree (q+1) v) (s t : State ι) :
    ((p:ℝ)+1) * ip (wedge u s) (wedge v t) =
      (∑ i, ip (wedge (ann i u) s) (wedge (ann i v) t)) +
      (-1:ℝ)^(q+1) * ∑ i, ip (wedge (ann i u) s) (wedge v (ann i t)) := by
  have h : ((p:ℝ)+1) • u = ∑ i, cre i (ann i u) := by
    rw [number hu,Nat.cast_add,Nat.cast_one]
  rw [← ip_smul,← wedge_singleL,h,wedge_lsum,ip_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [cre_wedge_l,adjoint,ann_wedge hv,ip_comm,ip_add,ip_comm (wedge (ann i v) t),
    show (-1:ℂ)^(q+1) = Complex.ofReal ((-1:ℝ)^(q+1)) by push_cast; rfl,
    Complex.coe_smul,ip_smul,ip_comm (wedge v (ann i t))]

lemma normal_sum_step (hu : Degree (p+1) u) (hpq : p ≤ q) (v s t : State ι) :
    ((p:ℝ)+1) * (∑ l ∈ range (p+2),
        normalCoeff (p+1) (q+1) l * ordered l u v s t) =
      (∑ i, ∑ l ∈ range (p+1), normalCoeff p q l *
        ordered l (ann i u) (ann i v) s t) +
      (-1:ℝ)^(q+1) * ∑ i, ∑ l ∈ range (p+1), normalCoeff p (q+1) l *
        ordered l (ann i u) v s (ann i t) := by
  let f (l : ℕ) := normalCoeff (p+1) (q+1) l * ordered l u v s t
  have h : ((p:ℝ)+1) * (∑ l ∈ range (p+2), f l) =
      (∑ l ∈ range (p+2), (l:ℝ) * f l) +
      ∑ l ∈ range (p+2), ((p:ℝ)+1-l) * f l := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun l _ => by ring
  rw [h]
  congr 1
  · rw [sum_range_succ', sum_comm (s := univ) (t := range (p+1))]
    simp only [Nat.cast_zero,zero_mul,add_zero]
    refine sum_congr rfl fun l _ => ?_
    dsimp only [f]
    rw [Nat.cast_add,Nat.cast_one,← mul_sum,← mul_assoc,normal_step,ordered]
  · rw [sum_range_succ,sum_comm (s := univ) (t := range (p+1)),mul_sum]
    simp only [Nat.cast_add,Nat.cast_one,sub_self,zero_mul,add_zero]
    refine sum_congr rfl fun l hl => ?_
    have hl' := Nat.le_of_lt_succ (mem_range.mp hl)
    dsimp only [f]
    rw [← mul_sum,ordered_pull hu l (by omega),Nat.cast_add,Nat.cast_one,
      show normalCoeff (p+1) (q+1) l =
       (-1:ℝ)^(q+1) * normalCoeff p (q+1) l * (-1:ℝ)^l from (normal_sign p q l hl' hpq).symm]
    ring

theorem normal_order (hu : Degree p u) (hv : Degree q v) (hpq : p ≤ q) (s t : State ι) :
    ip (wedge u s) (wedge v t) =
      ∑ l ∈ range (p+1), normalCoeff p q l * ordered l u v s t := by
  induction p generalizing q u v t with
  | zero =>
    simp only [zero_add, sum_range_one,normalCoeff,Nat.zero_sub,zero_mul,pow_zero,
      Nat.factorial_zero,Nat.cast_one,div_one,one_mul,ordered, wedge_empty hu]
    have e : innerC (u ∅ • s) (wedge v t) = innerC (u ∅ • rightCut v s) t := by
      rw [innerC_smul,innerC_smul,← innerC_flip,← innerC_flip t, ← inner_rightCut]
    simpa only [innerC, Complex.re_sum, ip] using congrArg Complex.re e
  | succ p ih =>
    obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show q ≠ 0 by omega)
    apply mul_left_cancel₀ (show (p:ℝ)+1 ≠ 0 by positivity)
    rw [order_step hu hv,normal_sum_step hu (by omega : p ≤ q)]
    congr 1
    · exact sum_congr rfl fun i _ => ih (ann_deg hu i) (ann_deg hv i) (by omega) _
    · exact congrArg (_ * ·) (sum_congr rfl fun i _ => ih (ann_deg hu i) hv (by omega) _)

lemma ordered_diag (u x : State ι) :
    ordered 0 u u x x = Fock.sq (rightCut u x) := by
  rw [ordered, ← cut_adjoint]
  rfl

lemma ordered_one (u x : State ι) :
    ordered 1 u u x x = cutOverlap x u := by
  simp only [ordered, ← cut_adjoint, cutOverlap, Fock.sq]

lemma ordered_nn (k : ℕ) (u x : State ι) : 0 ≤ ordered k u u x x := by
  induction k generalizing u with
  | zero => rw [ordered_diag]; exact sq_nn _
  | succ k ih => rw [ordered]; exact sum_nonneg fun i _ => ih _

lemma ordered_full (hu : Degree p u) (x : State ι) :
    ordered p u u x x = (p.factorial:ℝ) * Fock.sq u * Fock.sq x := by
  induction p generalizing u with
  | zero =>
    have he := normal_order hu hu (le_refl 0) x x
    simp only [zero_add,sum_range_one,normalCoeff,Nat.zero_sub,zero_mul,pow_zero,
      Nat.factorial_zero,Nat.cast_one,div_one,one_mul] at he
    change Fock.sq (wedge u x) = ordered 0 u u x x at he
    rw [← he,wedge_empty hu, Nat.factorial_zero,Nat.cast_one,one_mul,sq_eq,
      sq_eq,sq_eq,sum_eq_single_of_mem ∅ (mem_univ _) (f := fun i => ‖u i‖^2) (by
        intro a _ ha
        simp [hu a (mt card_eq_zero.mp ha)]),mul_sum]
    simp [mul_pow]
  | succ p ih =>
    rw [ordered]
    simp_rw [fun j => ih (ann_deg hu j)]
    rw [← sum_mul,← mul_sum,ann_trace hu,Nat.factorial_succ,Nat.cast_mul]
    ring

/-- Mixed marginal traces in descending order, without a division by the
number of ordered enumerations of the removed orbitals. -/
theorem alternating_all (hu : Degree p u) (x : State ι) :
    Fock.sq (wedge u x) =
      ∑ l ∈ range (p+1), ((-1:ℝ)^(p-l) / (l.factorial:ℝ)) * ordered l u u x x := by
  unfold Fock.sq
  rw [normal_order hu hu (le_refl _)]
  refine sum_congr rfl fun i _ => ?_
  rw [normalCoeff,pow_mul]
  have pow (n : ℕ) : ((-1:ℝ)^n)^n = (-1:ℝ)^n := by
    rcases Nat.even_or_odd n with h|h
    · rw [h.neg_one_pow,one_pow]
    · rw [h.neg_one_pow,h.neg_one_pow]
  rw [pow]

theorem three_order (hu : Degree 3 u) (x : State ι) :
    Fock.sq (wedge u x) =
      Fock.sq u * Fock.sq x - ordered 2 u u x x / 2 + cutOverlap x u -
        Fock.sq (rightCut u x) := by
  rw [alternating_all hu]
  simp only [sum_range_succ,sum_range_zero,ordered_full hu,ordered_one,ordered_diag]
  norm_num [Nat.factorial]
  ring

end
end B26.Color
