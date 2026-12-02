import AxialDefs

namespace Axial.Multiplicative

def axis : Vec 6 := ![1,0,0,0,0,0]

def shape (t s : ℚ) : Mat 6 :=
  !![1,0,0,0,0,0;
     0,1,0,0,0,0;
     0,0,1,0,0,0;
     0,0,0,t,(t-1)/5,0;
     0,0,0,0,1,0;
     0,0,0,0,0,s]

def groupMatrix (t : ℚˣ) : Mat 6 := shape t (↑t⁻¹ : ℚ)

def form (t s : ℚ) : Mat 6 :=
  !![0,1,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,t,(t-2)/5,s;
     0,0,0,0,0,0;
     0,0,0,0,0,0;
     0,0,0,0,0,0]

def operator : Mat 6 := form 1 1

def conjugate (t : ℚˣ) : Mat 6 := form t (↑t⁻¹ : ℚ)

theorem shape_vec (t s : ℚ) (v : Vec 6) :
    (shape t s).mulVec v = ![v 0,v 1,v 2,t*v 3+(t-1)/5*v 4,v 4,s*v 5] := by
  funext i
  fin_cases i <;> simp [shape, Matrix.mulVec, dotProduct,Fin.sum_univ_succ]

theorem form_vec (t s : ℚ) (v : Vec 6) :
    (form t s).mulVec v = ![v 1,0,t*v 3+(t-2)/5*v 4+s*v 5,0,0,0] := by
  funext i
  fin_cases i <;> simp [form,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,add_assoc]

theorem group_one : groupMatrix 1=1 := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [groupMatrix,shape_vec,Matrix.one_mulVec]
  funext j
  fin_cases j <;> simp

theorem group_mul (t u : ℚˣ) : groupMatrix (t*u)=groupMatrix t*groupMatrix u := by
  apply Matrix.ext_of_mulVec_single; intro i
  simp only [← Matrix.mulVec_mulVec,groupMatrix,shape_vec,Units.val_mul,mul_inv_rev]
  funext j
  fin_cases j <;> simp <;> ring

theorem group_inverse (t : ℚˣ) : groupMatrix t * groupMatrix t⁻¹ = 1 := by
  rw [← group_mul,mul_inv_cancel,group_one]

def representation : ℚˣ →* (Mat 6)ˣ where
  toFun t := ⟨groupMatrix t,groupMatrix t⁻¹,group_inverse t,by simpa using group_inverse t⁻¹⟩
  map_one' := Units.ext group_one
  map_mul' a b := Units.ext (group_mul a b)

theorem faithful : Function.Injective representation := by
  intro t u he
  apply Units.ext
  exact congrArg (fun m : (Mat 6)ˣ => m.val 3 3) he

/-- The image is cut out by affine-linear matrix entry equations and
the single equation M₃₃ M₅₅ = 1; it is a rational algebraic torus. -/
theorem image_equations (M : Mat 6) :
    (∃t : ℚˣ, groupMatrix t=M) ↔ M=shape (M 3 3) (M 5 5) ∧ M 3 3 * M 5 5 = 1 := by
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨rfl,t.mul_inv⟩
  · rintro ⟨h1,h2⟩
    let t : ℚˣ := ⟨M 3 3,M 5 5,h2,by rw [mul_comm]; exact h2⟩
    exact ⟨t,h1.symm⟩

theorem fixes_axis (t : ℚˣ) : (groupMatrix t).mulVec axis=axis := by
  rw [groupMatrix,shape_vec]; simp [axis]

theorem kills_axis : operator.mulVec axis=0 := by
  rw [operator,form_vec]; funext i; fin_cases i <;> simp [axis]

theorem nilpotent : operator^2=0 := by
  apply Matrix.ext_of_mulVec_single; intro i
  rw [pow_two,← Matrix.mulVec_mulVec,operator,form_vec,form_vec,Matrix.zero_mulVec]
  funext j; fin_cases j <;> simp

theorem actual_conjugation (t : ℚˣ) :
    groupMatrix t⁻¹ * operator * groupMatrix t=conjugate t := by
  apply Matrix.ext_of_mulVec_single; intro i
  simp only [← Matrix.mulVec_mulVec,groupMatrix,conjugate,operator,shape_vec,form_vec]
  funext j; fin_cases j <;> simp
  ring

end Axial.Multiplicative
