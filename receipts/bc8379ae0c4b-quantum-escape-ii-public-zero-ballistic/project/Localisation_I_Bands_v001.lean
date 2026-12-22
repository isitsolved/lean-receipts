module
public import Localisation_I_CellTrace_v001
@[expose] public section
noncomputable section
namespace Ballistic.Cell
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology ComplexConjugate ComplexInnerProductSpace lp

variable {d : Spec}

theorem matrix_bound (A : Hop d) (i k : Index d) : ‖matrix A i k‖ ≤ |d.cap| := by
  refine (lp.norm_apply_le_norm (by simp) (A.L (site k)) i).trans ?_
  apply (A.L.le_of_opNorm_le A.bound _).trans_eq
  rw [site,lp.norm_single (by simp),norm_one,mul_one]

def pieceV (A : Hop d) (a : Index d) (x : Vec d) : Vec d :=
  ⟨fun i => matrix A i (i+a) * x (i+a),
    (lp.memℓp (|d.cap| • tr a x)).mono' fun i => by
      change ‖matrix A i (i+a) * x (i+a)‖ ≤ ‖|d.cap| • x (i+a)‖
      rw [norm_mul,norm_smul,Real.norm_eq_abs,abs_abs]
      exact mul_le_mul_of_nonneg_right (matrix_bound _ _ _) (norm_nonneg _)⟩

def piece (A : Hop d) (a : Index d) : Op (Index d) :=
  LinearMap.mkContinuous (𝕜 := ℂ)
    { toFun := pieceV A a
      map_add' := fun x y => lp.ext (funext fun i => mul_add _ _ _)
      map_smul' := fun z x => lp.ext (funext fun i => mul_left_comm _ _ _) } |d.cap|
    (by
      intro x
      change ‖pieceV A a x‖ ≤ |d.cap| * ‖x‖
      have e : |d.cap| * ‖x‖ = ‖|d.cap| • tr a x‖ := by
        rw [norm_smul,Real.norm_eq_abs,abs_abs,tr_norm]
      rw [e,← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
      refine hasSum_le ?_ (hasSquares _) (hasSquares _)
      intro i
      apply pow_le_pow_left₀ (norm_nonneg _)
      change ‖matrix A i (i+a) * x (i+a)‖ ≤ ‖|d.cap| • x (i+a)‖
      rw [norm_mul,norm_smul,Real.norm_eq_abs,abs_abs]
      exact mul_le_mul_of_nonneg_right (matrix_bound _ _ _) (norm_nonneg _))

theorem piece_at (A : Hop d) (a : Index d) (x : Vec d) (i : Index d) :
    piece A a x i = matrix A i (i+a) * x (i+a) := rfl
theorem piece_bound (A : Hop d) (a : Index d) : ‖piece A a‖ ≤ |d.cap| :=
  LinearMap.mkContinuous_norm_le _ (abs_nonneg _) _

theorem band_sum (A : Hop d) (x : Vec d) (i : Index d) :
    A.L x i = ∑ a ∈ d.steps, matrix A i (i+a) * x (i+a) := by
  have e := (((site_sum x).mapL A.L).mapL (lp.evalCLM ℂ (fun _ : Index d => ℂ) 2 i)).tsum_eq.symm
  simp only [map_smul] at e
  have e' : A.L x i = ∑' k, matrix A i k * x k := by
    rw [show A.L x i = ∑' k, x k * matrix A i k from e]
    exact tsum_congr fun k => mul_comm _ _
  rw [e',← (Equiv.addLeft i).tsum_eq (fun k => matrix A i k * x k)]
  refine tsum_eq_sum ?_
  intro k hk
  change matrix A i (i+k) * x (i+k) = 0
  rw [matrix,A.band _ _ (by simpa using hk),zero_mul]

theorem piece_move (A : Hop d) (a b : Index d) (x : Vec d) :
    piece (translate b A) a (tr b x) = tr b (piece A a x) := by
  apply lp.ext; funext i
  rw [tr_at,piece_at,piece_at,tr_at,matrix_shift,add_right_comm i a b]

theorem meas_entry (i k : Index d) :
    Measurable (fun z : World d => matrix (readWorld z).2 i k) :=
  (measurable_pi_apply k).comp ((measurable_pi_apply i).comp
    ((matrix_meas d).comp (read_meas d).snd))

theorem hop_reg (d : Spec) : Reg (fun ω : World d => (readWorld ω).2.L) := by
  refine ⟨?_,?_,|d.cap|,fun ω => (readWorld ω).2.bound⟩
  · intro a w x
    simp only [read_world]; exact translated _ _ _
  · intro x; apply meas_state; intro i
    simp only [band_sum]
    exact Finset.measurable_fun_sum _ fun a _ => (meas_entry _ _).mul_const _

#print axioms band_sum
#print axioms hop_reg
end Ballistic.Cell
