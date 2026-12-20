import B26.Wedge

/-! Transfer an occupied orbital across a cut. -/
namespace B26.Fock
noncomputable section
open Finset Balance
variable {ι : Type*} [LinearOrder ι]

lemma wedge_line (a : ℝ) (x y z : State ι) :
    wedge (a • x + y) z = a • wedge x z + wedge y z := by
  funext s
  simp only [wedge,Pi.add_apply,Pi.smul_apply,Complex.real_smul,mul_add,add_mul,
    sum_add_distrib,mul_sum]
  congr 1
  refine sum_congr rfl fun t _ => ?_
  ring

lemma wedge_lsum {α : Type*} (A : Finset α) (f : α → State ι) (z : State ι) :
    wedge (∑ i ∈ A, f i) z = ∑ i ∈ A, wedge (f i) z := by
  funext s
  simp only [wedge,Finset.sum_apply,mul_sum,sum_mul]
  rw [sum_comm]

lemma wedge_singleL (a : ℝ) (x z : State ι) :
    wedge (a • x) z = a • wedge x z := by
  have h : wedge (0 : State ι) z = 0 := by funext s; simp [wedge]
  simpa only [h,add_zero] using wedge_line a x 0 z

lemma wedge_singleR (a : ℝ) (x z : State ι) :
    wedge x (a • z) = a • wedge x z := by
  funext s
  simp only [wedge,Pi.smul_apply,Complex.real_smul,mul_sum]
  refine sum_congr rfl fun t _ => ?_
  ring

lemma wedge_rsum {α : Type*} (A : Finset α) (f : α → State ι) (x : State ι) :
    wedge x (∑ i ∈ A, f i) = ∑ i ∈ A, wedge x (f i) := by
  funext s
  simp only [wedge,Finset.sum_apply,mul_sum]
  rw [sum_comm]

variable [Fintype ι]
/-- B is an upper bound for the squared norm of the exterior product on
this cut. Both states range over the full complex exterior powers. -/
def Bound (ι : Type*) [LinearOrder ι] [Fintype ι] (p q : ℕ) (B : ℝ) :=
  ∀ x y : State ι, Degree p x → Degree q y →
    sq (wedge x y) ≤ B * sq x * sq y

lemma wedge_raise {p : ℕ} {x : State ι} (hx : Degree p x) (e : ι → ℝ) (y : State ι) :
    wedge x (raise e y) = ((-1:ℝ)^p) • raise e (wedge x y) := by
  unfold raise
  rw [wedge_rsum,smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [wedge_singleR,cre_wedge_r hx,smul_comm]

lemma raise_sq {p : ℕ} {x : State ι} (hx : Degree p x) (e : ι → ℝ) (y : State ι) :
    sq (wedge x (raise e y)) = sq (raise e (wedge x y)) := by
  rw [wedge_raise hx]
  generalize raise e (wedge x y) = v
  unfold sq
  rw [ip_smul,ip_comm v,ip_smul,← mul_assoc, ← mul_pow]
  simp

def term (x y z : State ι) (e : ι → ℝ) :=
  ip (raise e (wedge (lower e x) y)) z

lemma term_quad (x y z : State ι) : IsQuad (term x y z) := by
  intro i j _
  refine ⟨ip (wedge (ann i x) y) (ann j z) + ip (wedge (ann j x) y) (ann i z),?_⟩
  intro t
  simp only [term, adj, lower_line, lower_unit,wedge_line]
  generalize wedge (ann i x) y = a
  generalize wedge (ann j x) y = b
  generalize ann i z = c
  generalize ann j z = d
  rw [ip_add, ip_smul, ip_comm a (t • c + d),ip_comm b (t • c + d),
    ip_add, ip_add, ip_smul, ip_smul,ip_comm c a,ip_comm d a,ip_comm c b,ip_comm d b]
  ring

lemma lower_quad (x : State ι) : IsQuad (fun e => sq (lower e x)) := by
  intro i j _
  refine ⟨2*ip (lower (unitVec i) x) (lower (unitVec j) x), fun t => ?_⟩
  simp only [lower_line,sq_expand]

lemma raise_quad (x : State ι) : IsQuad (fun e => sq (raise e x)) := by
  intro i j _
  refine ⟨2*ip (raise (unitVec i) x) (raise (unitVec j) x),fun t => ?_⟩
  simp only [raise_line,sq_expand]

lemma term_trace {p : ℕ} {x : State ι} (hx : Degree p x) (y z : State ι) :
    ∑ i, term x y z (unitVec i) = (p:ℝ) * ip (wedge x y) z := by
  simp only [term,lower_unit,raise_unit,← cre_wedge_l]
  rw [← ip_sum,← wedge_lsum, number hx,wedge_singleL,ip_smul]

lemma local_step {p q : ℕ} {x y : State ι} {B μ : ℝ} (hx : Degree (p+1) x)
    (hy : Degree q y) (hB : Bound ι p (q+1) B) (z : State ι) (e : ι → ℝ)
    (hm : sq (lower e x) = μ * len e) :
    term x y z e ^ 2 ≤ B * μ * sq (raise e y) * sq (lower e z) := by
  have H := hB _ _ (lower_deg hx e) (raise_deg hy e)
  rw [raise_sq (lower_deg hx e),hm] at H
  have h := project_bound (nilpotent e (wedge (lower e x) y)) z
  unfold term
  rcases (show 0 ≤ len e from sum_nonneg fun _ _ => sq_nonneg _).eq_or_lt with he|he
  · have h0 : e = 0 := by
      funext i
      have hi := single_le_sum (s := univ) (f := fun j => (e j)^2)
        (fun _ _ => sq_nonneg _) (mem_univ i)
      change e i = 0
      unfold len at he
      nlinarith
    subst e
    simp [raise,lower,ip,sq]
  · apply le_of_mul_le_mul_left _ he
    refine h.trans ?_
    refine (mul_le_mul_of_nonneg_right H (sq_nn _)).trans_eq ?_
    ring

end
end B26.Fock
