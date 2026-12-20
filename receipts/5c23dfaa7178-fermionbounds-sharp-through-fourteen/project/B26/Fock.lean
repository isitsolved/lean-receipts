import B26.Balance

/-! Fermionic Fock coordinates. The orbital ordering fixes all shuffle signs.
The real pairing is the real part of the Hermitian inner product. The
states themselves have unrestricted complex coefficients. -/
namespace B26.Fock
open Finset
open scoped ComplexConjugate
noncomputable section
variable {ι : Type*}
abbrev State (ι : Type*) := Finset ι → ℂ
def Degree (p : ℕ) (x : State ι) := ∀ s, s.card ≠ p → x s = 0
variable [Fintype ι]

def ip (x y : State ι) : ℝ := ∑ s, (conj (x s) * y s).re
def sq (x : State ι) : ℝ := ip x x

lemma sq_eq (x : State ι) : sq x = ∑ s, ‖x s‖^2 := by
  simp [sq, ip, Complex.sq_norm, Complex.normSq_apply]

lemma sq_nn (x : State ι) : 0 ≤ sq x := by
  rw [sq_eq]
  exact sum_nonneg fun _ _ => sq_nonneg _

lemma ip_comm (x y : State ι) : ip x y = ip y x := by
  unfold ip
  refine sum_congr rfl fun s _ => ?_
  simp [Complex.mul_re]; ring

lemma ip_add (x y z : State ι) : ip (x+y) z = ip x z + ip y z := by
  simp [ip,add_mul,sum_add_distrib]

lemma ip_smul (a : ℝ) (x y : State ι) : ip (a • x) y = a * ip x y := by
  simp [ip,Complex.real_smul,mul_assoc,mul_sum]

lemma ip_sum {α : Type*} (s : Finset α) (f : α → State ι) (z : State ι) :
    ip (∑ i ∈ s, f i) z = ∑ i ∈ s, ip (f i) z := by
  simp only [ip, Finset.sum_apply, map_sum, sum_mul, Complex.re_sum]
  rw [sum_comm]

lemma sq_expand (a : ℝ) (x y : State ι) :
    sq (a • x + y) = sq x * a^2 + (2 * ip x y)*a + sq y := by
  unfold sq
  rw [ip_add, ip_smul, ip_comm x (a • x + y),ip_comm y (a • x + y),
    ip_add, ip_add, ip_smul, ip_smul, ip_comm y x]
  ring

lemma ip_sq (x y : State ι) : ip x y ^ 2 ≤ sq x * sq y := by
  rw [sq_eq,sq_eq]
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => sq_nonneg _) (fun _ _ => sq_nonneg _)
  intro s _
  rw [← Complex.norm_conj (x s), ← mul_pow, ← norm_mul]
  rw [Complex.sq_norm,Complex.normSq_apply]
  nlinarith [sq_nonneg (conj (x s) * y s).im]

variable [LinearOrder ι]

def phase (i : ι) (s : Finset ι) : ℂ := (-1 : ℂ) ^ (s.filter (· < i)).card

def ann (i : ι) (x : State ι) : State ι :=
  fun s => if i ∈ s then 0 else phase i s * x (insert i s)

def cre (i : ι) (x : State ι) : State ι :=
  fun s => if i ∈ s then phase i s * x (s.erase i) else 0

omit [Fintype ι] in
lemma phase_sq (i : ι) (s : Finset ι) : phase i s * phase i s = 1 := by
  unfold phase
  rw [← mul_pow]
  simp

omit [Fintype ι] in
lemma phase_insert (i : ι) (s : Finset ι) : phase i (insert i s) = phase i s := by
  simp [phase,filter_insert]

omit [Fintype ι] in
lemma phase_erase (i : ι) (s : Finset ι) : phase i (s.erase i) = phase i s := by
  by_cases h : i ∈ s
  · simpa [insert_erase h] using (phase_insert i (s.erase i)).symm
  simp [erase_eq_of_notMem h]

omit [Fintype ι] in
lemma phase_new (i j : ι) (s : Finset ι) (h : j ∉ s) :
    phase i (insert j s) = (if j < i then -1 else 1) * phase i s := by
  have hh : j ∉ s.filter (· < i) := by simp [h]
  by_cases hj : j < i
  · simp [phase,filter_insert,hj,card_insert_of_notMem hh,pow_succ]
  · simp [phase,filter_insert,hj]

omit [Fintype ι] in
lemma occ (i : ι) (x : State ι) (s : Finset ι) :
    cre i (ann i x) s = if i ∈ s then x s else 0 := by
  by_cases h : i ∈ s
  · simp [cre, ann, h, phase_erase, insert_erase h, ← mul_assoc,phase_sq]
  · simp [cre,h]

omit [Fintype ι] in
lemma emptyOcc (i : ι) (x : State ι) (s : Finset ι) :
    ann i (cre i x) s = if i ∈ s then 0 else x s := by
  by_cases h : i ∈ s
  · simp [ann,h]
  · simp [ann,cre,h,phase_insert,erase_insert h,← mul_assoc,phase_sq]

lemma adjoint (i : ι) (x y : State ι) : ip (cre i x) y = ip x (ann i y) := by
  unfold ip
  have lhs : ∀ s : Finset ι, (conj (cre i x s)*y s).re =
      if i ∈ s then (conj (phase i s*x (s.erase i))*y s).re else 0 := by
    intro s; by_cases h : i ∈ s <;> simp [cre,h]
  have rhs : ∀ s : Finset ι, (conj (x s)*ann i y s).re =
      if i ∉ s then (conj (x s)*(phase i s*y (insert i s))).re else 0 := by
    intro s; by_cases h : i ∈ s <;> simp [ann,h]
  simp only [lhs,rhs,← sum_filter]
  refine sum_bij' (fun s _ => s.erase i) (fun s _ => insert i s)
    (fun s _ => by simp) (fun s _ => by simp)
    (fun s h => insert_erase (mem_filter.mp h).2)
    (fun s h => erase_insert (mem_filter.mp h).2) ?_
  intro s h
  have hh : conj (phase i s) = phase i s := by simp [phase]
  rw [phase_erase,insert_erase (mem_filter.mp h).2,map_mul,hh]
  congr 1; ring

end
end B26.Fock
