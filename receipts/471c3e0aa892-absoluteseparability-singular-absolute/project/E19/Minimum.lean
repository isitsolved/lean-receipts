import E19.Johnston
import Mathlib.Tactic.Module

/-!
# Equality in a partial-transpose test

Part of the singular partial transpose argument of Yi Yu, also used by
the rectangular argument in the Agentic Information Theory repository. We use finite unitaries in place
of a derivative. A trace minimum orders the weights in opposite order.
When two probe eigenvalues coincide, averaging opposite unitaries within
the plane isolates the compressed matrix. Swapping its two eigenvalues
tests the kernel equation itself. Two rank-one unitary updates transport
the conclusion to any orthonormal pair in the same eigenspace.
-/
noncomputable section
namespace E19.Minimum
open Matrix Frames Factors
open scoped ComplexOrder MatrixOrder ComplexConjugate Kronecker

/-! ## The zero pairing -/

section
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
variable {X : Joint m n} {v x y : m × n → ℂ} {a b : ℝ}

def probe (v : m × n → ℂ) := pt (outer v v)

structure Hits (X : Joint m n) (v : m × n → ℂ) : Prop where
  pos : X.PosSemidef
  all : APPT X
  zero : (pt X) *ᵥ v = 0

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
theorem probe_hermitian (v : m × n → ℂ) : (probe v).IsHermitian := by
  change pt ((outer v v)ᴴ) = pt (outer v v)
  rw [outer_adj]

omit [DecidableEq m] [DecidableEq n] in
theorem pairing (X : Joint m n) (v : m × n → ℂ) :
    (probe v * X).trace = star v ⬝ᵥ (pt X *ᵥ v) := by
  simp only [probe,trace,diag_apply,Matrix.mul_apply,dotProduct,mulVec,
    pt,Matrix.of_apply,outer_apply,Fintype.sum_prod_type,Pi.star_apply,
    Complex.star_def,Finset.mul_sum]
  conv_lhs => enter [2,i]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  conv_lhs => enter [2,x]; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem Hits.cost (h : Hits X v) : (probe v * X).trace = 0 := by
  rw [pairing,h.zero,dotProduct_zero]

theorem Hits.lower (h : Hits X v) {U : Joint m n}
    (hu : U ∈ unitaryGroup (m × n) ℂ) : 0 ≤ (probe v * (U*X*Uᴴ)).trace := by
  rw [pairing]
  exact (h.all ⟨U,hu⟩).dotProduct_mulVec_nonneg v

theorem Hits.moved (h : Hits X v) {U : Joint m n}
    (hu : U ∈ unitaryGroup (m × n) ℂ)
    (he : (probe v * (U*X*Uᴴ)).trace = 0) : Hits (U*X*Uᴴ) v := by
  rw [pairing] at he
  exact ⟨h.pos.mul_mul_conjTranspose_same _,h.all.conjugate hu,
    ((h.all ⟨U,hu⟩).dotProduct_mulVec_zero_iff v).mp he⟩

end

/-! ## Changing the basis in a plane -/

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {X B : Mat ι} {x y : ι → ℂ} {a b : ℝ}

def onPlane (V : Matrix ι Two ℂ) (S : Mat Two) := V*S*Vᴴ

def offPlane (V : Matrix ι Two ℂ) := 1 - V*Vᴴ

def extend (V : Matrix ι Two ℂ) (S : Mat Two) := offPlane V + onPlane V S

def corner (V : Matrix ι Two ℂ) (X : Mat ι) := Vᴴ * X * V

def diag (a b : ℝ) : Mat Two := diagonal ![(a:ℂ),b]

structure Plane (B : Mat ι) (V : Matrix ι Two ℂ) (a b : ℝ) : Prop where
  ortho : Vᴴ*V = 1
  herm : B.IsHermitian
  eig : B*V = V * diag a b

variable {V : Matrix ι Two ℂ} {S T : Mat Two}

omit [DecidableEq ι] in
theorem plane (hB : B.IsHermitian) (h : OrthoPair x y)
    (ha : B *ᵥ x = (a:ℂ) • x) (hb : B *ᵥ y = (b:ℂ) • y) :
    Plane B (cols x y) a b := by
  refine ⟨h.gram,hB,?_⟩
  ext i j
  unfold diag
  rw [Matrix.mul_diagonal,Matrix.mul_apply]
  fin_cases j
  · simpa [cols,mulVec,dotProduct,mul_comm] using congrFun ha i
  · simpa [cols,mulVec,dotProduct,mul_comm] using congrFun hb i

theorem diag_herm (a b : ℝ) : (diag a b).IsHermitian := by
  rw [Matrix.IsHermitian,diag,diagonal_conjTranspose]
  congr 1
  funext i
  fin_cases i <;> simp

omit [DecidableEq ι] in
theorem Plane.eig' (h : Plane B V a b) : Vᴴ*B = diag a b*Vᴴ := by
  have he := congrArg Matrix.conjTranspose h.eig
  rwa [conjTranspose_mul,conjTranspose_mul,h.herm.eq,(diag_herm a b).eq] at he

omit [Fintype ι] [DecidableEq ι] in
theorem on_adj (V : Matrix ι Two ℂ) (S : Mat Two) :
    (onPlane V S)ᴴ = onPlane V Sᴴ := by
  simp only [onPlane,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]

omit [Fintype ι] in
theorem off_adj (V : Matrix ι Two ℂ) : (offPlane V)ᴴ = offPlane V := by
  simp [offPlane]

omit [DecidableEq ι] in
theorem on_mul (hv : Vᴴ*V = 1) (S T : Mat Two) :
    onPlane V S * onPlane V T = onPlane V (S*T) := by
  simp only [onPlane,Matrix.mul_assoc,← Matrix.mul_assoc Vᴴ V,hv,Matrix.one_mul]

theorem off_left (hv : Vᴴ*V = 1) : offPlane V * V = 0 := by
  rw [offPlane,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,hv,Matrix.mul_one,sub_self]

theorem off_right (hv : Vᴴ*V = 1) : Vᴴ * offPlane V = 0 := by
  have he := congrArg Matrix.conjTranspose (off_left hv)
  rwa [conjTranspose_mul,off_adj,conjTranspose_zero] at he

theorem orthogonal (hv : Vᴴ*V = 1) (S : Mat Two) :
    offPlane V * onPlane V S = 0 ∧ onPlane V S * offPlane V = 0 := by
  unfold onPlane
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,off_left hv,Matrix.zero_mul,Matrix.zero_mul,
    Matrix.mul_assoc,off_right hv,Matrix.mul_zero]
  exact ⟨rfl,rfl⟩

theorem off_idem (hv : Vᴴ*V = 1) : offPlane V * offPlane V = offPlane V := by
  calc
    _ = offPlane V * (1-V*Vᴴ) := rfl
    _ = _ := by
      rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,off_left hv,Matrix.zero_mul,sub_zero]

theorem extend_unitary (hv : Vᴴ*V = 1) (hs : S ∈ unitaryGroup Two ℂ) :
    extend V S ∈ unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff',star_eq_conjTranspose,extend,conjTranspose_add,
    off_adj,on_adj,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,off_idem hv,(orthogonal hv S).1,
    (orthogonal hv Sᴴ).2,on_mul hv,left hs,add_zero,zero_add,offPlane,onPlane,Matrix.mul_one,
    sub_add_cancel]

end

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {X B : Mat ι} {x y : ι → ℂ} {a b : ℝ}
variable {V : Matrix ι Two ℂ} {S T : Mat Two}

omit [DecidableEq ι] in
theorem Plane.left (h : Plane B V a b) (S : Mat Two) :
    B * onPlane V S = onPlane V (diag a b*S) := by
  unfold onPlane
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,h.eig,Matrix.mul_assoc V]

omit [DecidableEq ι] in
theorem Plane.right (h : Plane B V a b) (S : Mat Two) :
    onPlane V S * B = onPlane V (S*diag a b) := by
  simp only [onPlane,Matrix.mul_assoc,h.eig']

theorem Plane.off (h : Plane B V a b) :
    B * offPlane V = B - onPlane V (diag a b) := by
  rw [offPlane,Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,h.eig,onPlane]

theorem Plane.comm (h : Plane B V a b) : offPlane V * B = B * offPlane V := by
  rw [h.off,offPlane,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,h.eig',onPlane,
    Matrix.mul_assoc]

theorem Plane.replace (h : Plane B V a b) (S : Mat Two) :
    (extend V S)ᴴ * B * extend V S =
      B - onPlane V (diag a b) + onPlane V (Sᴴ*diag a b*S) := by
  rw [extend,conjTranspose_add,off_adj,on_adj,Matrix.add_mul,h.comm,h.right,
    Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,Matrix.mul_assoc,off_idem h.ortho,
    Matrix.mul_assoc,(orthogonal h.ortho S).1,(orthogonal h.ortho _).2,on_mul h.ortho,
    Matrix.mul_zero,add_zero,zero_add,h.off]

omit [DecidableEq ι] in
theorem on_trace (V : Matrix ι Two ℂ) (S : Mat Two) (X : Mat ι) :
    (onPlane V S * X).trace = (S * corner V X).trace := by
  simp only [onPlane,corner,Matrix.mul_assoc]
  rw [trace_mul_comm V,Matrix.mul_assoc,Matrix.mul_assoc]

omit [DecidableEq ι] in
theorem cycle (B U X : Mat ι) :
    (B*(U*X*Uᴴ)).trace = (Uᴴ*B*U*X).trace := by
  rw [← Matrix.mul_assoc B,trace_mul_cycle,← Matrix.mul_assoc]

theorem Plane.cost (h : Plane B V a b) (S : Mat Two) (X : Mat ι) :
    (B * (extend V S * X * (extend V S)ᴴ)).trace = (B*X).trace -
      (diag a b * corner V X).trace + (diag a b * (S * corner V X * Sᴴ)).trace := by
  rw [cycle,h.replace,Matrix.add_mul,Matrix.sub_mul,trace_add,trace_sub,
    on_trace,on_trace,cycle (diag a b)]

end

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {X B : Mat ι} {x y : ι → ℂ} {a b : ℝ}
variable {V : Matrix ι Two ℂ} {S T : Mat Two}

theorem send (hx : star x ⬝ᵥ x = 1) (hy : star y ⬝ᵥ y = 1) :
    ∃ U : Mat ι, U ∈ unitaryGroup ι ℂ ∧ U *ᵥ x = y := by
  let col (z : ι → ℂ) : Matrix ι Unit ℂ := Matrix.of fun i _ => z i
  have h : (col x)ᴴ * col x = (col y)ᴴ * col y := by
    ext i j
    exact hx.trans hy.symm
  obtain ⟨U,hu,he⟩ := gram_unitary _ _ h
  exact ⟨U,hu,funext fun i => congrArg (fun M : Matrix ι Unit ℂ => M i ()) he⟩

theorem element (B : Mat ι) (i j : ι) :
    star (basisVec i) ⬝ᵥ (B *ᵥ basisVec j) = B i j := by
  simp [basisVec,Pi.single_apply,dotProduct,mulVec]

omit [DecidableEq ι] in
theorem corner_herm (V : Matrix ι Two ℂ) (h : X.PosSemidef) :
    (corner V X).IsHermitian :=
  (h.conjTranspose_mul_mul_same V).isHermitian

omit [DecidableEq ι] in
theorem corner₀ (X : Mat ι) (x y : ι → ℂ) :
    corner (cols x y) X 0 0 = star x ⬝ᵥ (X *ᵥ x) := by
  rw [corner,Matrix.mul_assoc]
  rfl

omit [DecidableEq ι] in
theorem corner₁ (X : Mat ι) (x y : ι → ℂ) :
    corner (cols x y) X 1 1 = star y ⬝ᵥ (X *ᵥ y) := by
  rw [corner,Matrix.mul_assoc]
  rfl

omit [DecidableEq ι] in
theorem corner₁₀ (X : Mat ι) (x y : ι → ℂ) :
    corner (cols x y) X 1 0 = star y ⬝ᵥ (X *ᵥ x) := by
  rw [corner,Matrix.mul_assoc]
  rfl

theorem diag_cost (a b : ℝ) (M : Mat Two) :
    (diag a b * M).trace = (a:ℂ)*M 0 0 + (b:ℂ)*M 1 1 := by
  simp [trace,Fin.sum_univ_two,diag,diagonal_mul]

theorem diag_diff (a b : ℝ) (M N : Mat Two) (h : N.trace = M.trace) :
    (diag a b * N).trace - (diag a b * M).trace =
      ((a:ℂ)-b) * (N 0 0 - M 0 0) := by
  simp only [trace,Fin.sum_univ_two,diag_apply] at h
  rw [diag_cost,diag_cost]
  linear_combination (b:ℂ) * h

theorem balance (a b : ℝ) (M : Mat Two) (hs : S ∈ unitaryGroup Two ℂ) :
    (diag a b * (S*M*Sᴴ)).trace - (diag a b*M).trace =
      ((a:ℂ)-b) * ((S*M*Sᴴ) 0 0-M 0 0) :=
  diag_diff a b M _ (by rw [trace_mul_cycle,left hs,Matrix.one_mul])

end

section
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
variable {X : Joint m n} {v x y : m × n → ℂ} {a b : ℝ}
variable {V : Matrix (m × n) Two ℂ} {S : Mat Two}

theorem Hits.change (h : Hits X v) (p : Plane (probe v) V a b)
    (hs : S ∈ unitaryGroup Two ℂ) :
    (probe v * (extend V S * X * (extend V S)ᴴ)).trace =
      ((a:ℂ)-b) * ((S * corner V X * Sᴴ) 0 0 - corner V X 0 0) := by
  rw [p.cost,h.cost,← balance a b (corner V X) hs]
  ring

theorem Hits.compare (h : Hits X v) (p : Plane (probe v) V a b)
    (hab : b < a) (hs : S ∈ unitaryGroup Two ℂ) :
    (corner V X 0 0).re ≤ ((S * corner V X * Sᴴ) 0 0).re := by
  have he := (Complex.le_def.mp (h.lower (extend_unitary p.ortho hs))).1
  rw [h.change p hs,← Complex.ofReal_sub,Complex.re_ofReal_mul,Complex.sub_re,
    Complex.zero_re] at he
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right he (sub_pos.mpr hab))

open Johnston in
theorem Hits.bottom (h : Hits X v) (p : Plane (probe v) V a b)
    (hab : b < a) : Bottom (corner V X) (basisVec 0) := by
  obtain ⟨z,hz⟩ := exists_bottom (corner_herm V h.pos)
  let e : Two → ℂ := basisVec 0
  have he : star e ⬝ᵥ e = 1 := by rw [basis_dot,if_pos rfl]
  obtain ⟨T,ht,htz⟩ := send he hz.1
  have hk := h.compare p hab (adj ht)
  rw [conjTranspose_conjTranspose,← element (Tᴴ * corner V X * T),
    ← mulVec_mulVec,← mulVec_mulVec, dotProduct_mulVec,← star_mulVec] at hk
  change (corner V X 0 0).re ≤ (star (T *ᵥ e) ⬝ᵥ (corner V X *ᵥ T *ᵥ e)).re at hk
  rw [htz,← element (corner V X)] at hk
  have eq := le_antisymm hk (lower_unit hz.2 he)
  refine ⟨he,?_⟩
  rw [show energy (corner V X) (basisVec 0) = energy (corner V X) z from eq]
  exact hz.2

open Johnston in
theorem Hits.strict (h : Hits X v) (pair : OrthoPair x y)
    (hx : probe v *ᵥ x = (a:ℂ) • x) (hy : probe v *ᵥ y = (b:ℂ) • y) (hab : b < a) :
    energy X x ≤ energy X y ∧ star y ⬝ᵥ (X *ᵥ x) = 0 := by
  have hl := h.bottom (plane (probe_hermitian v) pair hx hy) hab
  have he := lower_unit hl.2 (x := basisVec 1) (by rw [basis_dot,if_pos rfl])
  rw [energy,energy,element,element,corner₀,corner₁] at he
  refine ⟨he,?_⟩
  rw [← corner₁₀,← element (corner (cols x y) X) 1 0,hl.eigen,dotProduct_smul,basis_dot,if_neg (by decide),smul_zero]

theorem Hits.equal (h : Hits X v) (p : Plane (probe v) V a a)
    (hs : S ∈ unitaryGroup Two ℂ) : Hits (extend V S * X * (extend V S)ᴴ) v :=
  h.moved (extend_unitary p.ortho hs) (by rw [h.change p hs,sub_self,zero_mul])

end

/-! ## Equality under all plane rotations -/

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {X B : Mat ι} {x y : ι → ℂ} {a b : ℝ}
variable {V : Matrix ι Two ℂ} {S T : Mat Two}

theorem minus_unitary (hs : S ∈ unitaryGroup Two ℂ) :
    -S ∈ unitaryGroup Two ℂ := by
  rw [Matrix.mem_unitaryGroup_iff',star_eq_conjTranspose,conjTranspose_neg,neg_mul_neg,left hs]

theorem average (V : Matrix ι Two ℂ) (X : Mat ι) (S : Mat Two) :
    extend V S * X * (extend V S)ᴴ + extend V (-S) * X * (extend V (-S))ᴴ =
      let R := offPlane V * X * offPlane V + onPlane V (S * corner V X * Sᴴ)
      R+R := by
  have block : onPlane V S * X * onPlane V Sᴴ = onPlane V (S * corner V X * Sᴴ) := by
    simp only [onPlane,corner,Matrix.mul_assoc]
  have hn : onPlane V (-S) = -onPlane V S := by rw [onPlane,Matrix.mul_neg,Matrix.neg_mul,onPlane]
  dsimp only
  simp only [extend,hn,conjTranspose_add,conjTranspose_neg,off_adj,on_adj,Matrix.add_mul,
    Matrix.mul_add,Matrix.neg_mul,Matrix.mul_neg,block]
  abel

omit [Fintype ι] [DecidableEq ι] in
theorem on_diag (x y : ι → ℂ) (a b : ℝ) :
    onPlane (cols x y) (diag a b) = a • outer x x + b • outer y y := by
  have he : cols x y * diag a b = cols (a • x) (b • y) := by
    ext i j
    fin_cases j <;> simp [cols,diag,Matrix.mul_diagonal,Complex.real_smul,mul_comm]
  rw [onPlane,he,cols_mul]
  ext i j
  simp [Complex.real_smul,mul_assoc]

def flip : Mat Two := !![0,1;1,0]

theorem flip_unitary : flip ∈ unitaryGroup Two ℂ := by
  rw [Matrix.mem_unitaryGroup_iff',star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [flip,Matrix.mul_apply,Fin.sum_univ_two]

theorem swap_diag (a b : ℝ) : flip * diag a b * flipᴴ = diag b a := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [flip,diag,Matrix.mul_apply,Fin.sum_univ_two,vecMul,dotProduct]

theorem both_diags {M : Mat Two} (h : M.IsHermitian) :
    ∃ (a b : ℝ) (S T : Mat Two), S ∈ unitaryGroup Two ℂ ∧ T ∈ unitaryGroup Two ℂ ∧
      S * M * Sᴴ = diag a b ∧ T * M * Tᴴ = diag b a := by
  obtain ⟨U,hu,he⟩ := diagonalize h
  have hd : Uᴴ * M * U = diag (h.eigenvalues 0) (h.eigenvalues 1) := by
    rw [he,diag]
    congr 1
    funext i
    fin_cases i <;> rfl
  refine ⟨h.eigenvalues 0,h.eigenvalues 1,Uᴴ,flip*Uᴴ,adj hu,Submonoid.mul_mem _ flip_unitary (adj hu),?_,?_⟩
  · rw [conjTranspose_conjTranspose,hd]
  · rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc flip,
      ← Matrix.mul_assoc,Matrix.mul_assoc flip,hd,swap_diag]

end

section
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
variable {X : Joint m n} {v x y : m × n → ℂ} {a b : ℝ}
variable {V : Matrix (m × n) Two ℂ} {S : Mat Two}

def response (v : m × n → ℂ) (A : Joint m n) := pt A *ᵥ v

def gradient (v x : m × n → ℂ) := response v (outer x x)

omit [DecidableEq m] [DecidableEq n] in
theorem response_add (v : m × n → ℂ) (A B : Joint m n) :
    response v (A+B) = response v A + response v B := add_mulVec _ _ _

omit [DecidableEq m] [DecidableEq n] in
theorem response_smul (v : m × n → ℂ) (A : Joint m n) (a : ℝ) :
    response v (a • A) = a • response v A := smul_mulVec a (pt A) v

theorem Hits.averaged (h : Hits X v) (p : Plane (probe v) V a a)
    (hs : S ∈ unitaryGroup Two ℂ) :
    response v (offPlane V * X * offPlane V) +
      response v (onPlane V (S * corner V X * Sᴴ)) = 0 := by
  have he := congrArg (response v) (average V X S)
  dsimp only at he
  have z {R : Mat Two} (hr : R ∈ unitaryGroup Two ℂ) :
      response v (extend V R * X * (extend V R)ᴴ) = 0 := (h.equal p hr).zero
  rw [response_add,z hs,z (minus_unitary hs),zero_add,response_add,response_add] at he
  funext i
  exact add_self_eq_zero.mp (congrFun he.symm i)

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
theorem distinct {a b : ℝ} {u w : m × n → ℂ} (hu : u ≠ w)
    (he : a • u + b • w = b • u + a • w) : a = b := by
  have hz : (a-b) • (u-w) = 0 := by
    calc
      _ = (a • u + b • w) - (b • u + a • w) := by module
      _ = 0 := sub_eq_zero.mpr he
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hu))

theorem Hits.scalar (h : Hits X v) (p : Plane (probe v) (cols x y) a a)
    (hne : gradient v x ≠ gradient v y) :
    ∃ d : ℝ, corner (cols x y) X = d • (1 : Mat Two) := by
  obtain ⟨s,t,S,T,hs,ht,hS,hT⟩ := both_diags (corner_herm (cols x y) h.pos)
  have he := add_left_cancel ((h.averaged p hs).trans (h.averaged p ht).symm)
  rw [hS,hT,on_diag,on_diag,response_add,response_add,response_smul,response_smul,
    response_smul,response_smul] at he
  have eq := distinct hne he
  subst t
  have hd : diag s s = s • (1 : Mat Two) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diag,Complex.real_smul]
  rw [hd] at hS
  refine ⟨s,?_⟩
  have hf := congrArg (fun A => Sᴴ * A * S) hS
  rwa [← Matrix.mul_assoc Sᴴ,← Matrix.mul_assoc Sᴴ,left hs,Matrix.one_mul,Matrix.mul_assoc,
    left hs,Matrix.mul_one,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,left hs] at hf

open Johnston in
theorem Hits.tied (h : Hits X v) (pair : OrthoPair x y)
    (hx : probe v *ᵥ x = (a:ℂ) • x) (hy : probe v *ᵥ y = (a:ℂ) • y)
    (hne : gradient v x ≠ gradient v y) :
    energy X x = energy X y ∧ star y ⬝ᵥ (X *ᵥ x) = 0 := by
  obtain ⟨d,hd⟩ := h.scalar (plane (probe_hermitian v) pair hx hy) hne
  rw [energy,energy,← corner₀ X x y,← corner₁ X x y,← corner₁₀,hd]
  simp

end

/-! ## Moving a pair inside an eigenspace -/

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {X B : Mat ι} {x y : ι → ℂ} {a b : ℝ}

omit [DecidableEq ι] in
theorem eigen_comm (hb : B.IsHermitian) (hx : B *ᵥ x = (a:ℂ) • x) :
    outer x x * B = B * outer x x := by
  have hl : B * outer x x = (a:ℂ) • outer x x := by
    rw [outer,mul_vecMulVec,hx]
    ext i j
    simp
  have hr := congrArg Matrix.conjTranspose hl
  rw [conjTranspose_mul,outer_adj,hb.eq,conjTranspose_smul,outer_adj,
    Complex.star_def,Complex.conj_ofReal] at hr
  exact hr.trans hl.symm

def update (x : ι → ℂ) (c : ℂ) : Mat ι := 1 - c⁻¹ • outer x x

theorem update_unitary {c : ℂ} (hc : c ≠ 0) (h : star x ⬝ᵥ x = c + star c) :
    update x c ∈ unitaryGroup ι ℂ := by
  have hs : star (c⁻¹) * c⁻¹ * (c + star c) = star (c⁻¹) + c⁻¹ := by
    rw [star_inv₀]
    have h' : star c ≠ 0 := by simpa using hc
    field_simp
  rw [Matrix.mem_unitaryGroup_iff',star_eq_conjTranspose,update,conjTranspose_sub,
    conjTranspose_one,conjTranspose_smul,outer_adj,Matrix.sub_mul,Matrix.one_mul,
    Matrix.mul_sub,Matrix.mul_one,Matrix.smul_mul,Matrix.mul_smul,outer_mul,h,
    smul_smul,smul_smul,hs,add_smul]
  abel

omit [DecidableEq ι] in
theorem update_weight (hx : star x ⬝ᵥ x = 1) (hy : star y ⬝ᵥ y = 1) :
    star (x-y) ⬝ᵥ (x-y) =
      star (x-y) ⬝ᵥ x + star (star (x-y) ⬝ᵥ x) := by
  rw [← star_dotProduct]
  simp only [star_sub,sub_dotProduct,dotProduct_sub,hx,hy]
  ring

theorem update_exists (hb : B.IsHermitian)
    (hx : star x ⬝ᵥ x = 1) (hy : star y ⬝ᵥ y = 1)
    (ex : B *ᵥ x = (a:ℂ) • x) (ey : B *ᵥ y = (a:ℂ) • y) :
    ∃ U : Mat ι, U ∈ unitaryGroup ι ℂ ∧ U * B = B * U ∧ U *ᵥ x = y ∧
      ∀ w, star x ⬝ᵥ w = 0 → star y ⬝ᵥ w = 0 → U *ᵥ w = w := by
  by_cases h : x = y
  · exact ⟨1,Submonoid.one_mem _,by simp,by simp [h],fun _ _ _ => one_mulVec _⟩
  let c := star (x-y) ⬝ᵥ x
  have hu : star (x-y) ⬝ᵥ (x-y) = c + star c := update_weight hx hy
  have hc : c ≠ 0 := by
    intro e
    rw [e,star_zero,zero_add,dot_weight,Complex.ofReal_eq_zero] at hu
    exact h (sub_eq_zero.mp (weight_zero hu))
  have he : B *ᵥ (x-y) = (a:ℂ) • (x-y) := by rw [mulVec_sub,ex,ey,smul_sub]
  refine ⟨update (x-y) c,update_unitary hc hu,?_,?_,?_⟩
  · rw [update,Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,
      Matrix.smul_mul,Matrix.mul_smul,eigen_comm hb he]
  · rw [update,sub_mulVec,one_mulVec,smul_mulVec,outer_apply_vec,smul_smul,
      inv_mul_cancel₀ hc,one_smul,sub_sub_cancel]
  · intro w h₁ h₂
    rw [update,sub_mulVec,one_mulVec,smul_mulVec,outer_apply_vec,star_sub,
      sub_dotProduct,h₁,h₂,sub_self,zero_smul,smul_zero,sub_zero]

end

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {X B : Mat ι} {x y : ι → ℂ} {a b : ℝ}
variable {u w : ι → ℂ}

theorem transport (hb : B.IsHermitian) (p : OrthoPair x y) (q : OrthoPair u w)
    (hx : B *ᵥ x = (a:ℂ) • x) (hy : B *ᵥ y = (a:ℂ) • y)
    (hu : B *ᵥ u = (a:ℂ) • u) (hw : B *ᵥ w = (a:ℂ) • w) :
    ∃ U : Mat ι, U ∈ unitaryGroup ι ℂ ∧ U * B = B * U ∧ U *ᵥ x = u ∧ U *ᵥ y = w := by
  obtain ⟨R,hr,hRb,hx',_⟩ := update_exists hb p.left q.left hx hu
  have hy' : B *ᵥ (R *ᵥ y) = (a:ℂ) • (R *ᵥ y) := by
    rw [mulVec_mulVec,← hRb,← mulVec_mulVec,hy,mulVec_smul]
  have pr := p.map hr
  rw [hx'] at pr
  obtain ⟨T,ht,hTb,hty,hfix⟩ := update_exists hb pr.right q.right hy' hw
  refine ⟨T*R,Submonoid.mul_mem _ ht hr,?_,?_,?_⟩
  · rw [Matrix.mul_assoc,hRb,← Matrix.mul_assoc,hTb,Matrix.mul_assoc]
  · rw [← mulVec_mulVec,hx',hfix u pr.symm.perp q.symm.perp]
  · rw [← mulVec_mulVec,hty]

omit [DecidableEq ι] in
theorem hermitian_dot (h : X.IsHermitian) (x y : ι → ℂ) :
    star y ⬝ᵥ (X *ᵥ x) = star (star x ⬝ᵥ (X *ᵥ y)) := by
  rw [← star_dotProduct,star_mulVec,h.eq,← dotProduct_mulVec]

omit [DecidableEq ι] in
theorem moved_dot (X U : Mat ι) (x y : ι → ℂ) :
    star x ⬝ᵥ ((Uᴴ*X*U) *ᵥ y) = star (U *ᵥ x) ⬝ᵥ (X *ᵥ (U *ᵥ y)) := by
  rw [← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,← star_mulVec]

theorem preserved (B X U : Mat ι) (hu : U ∈ unitaryGroup ι ℂ) (hc : U*B = B*U) :
    (B * (Uᴴ*X*U)).trace = (B*X).trace := by
  rw [← Matrix.mul_assoc B,trace_mul_cycle,hc,Matrix.mul_assoc,← Matrix.mul_assoc U,
    right hu,Matrix.one_mul]

end

section
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
variable {X : Joint m n} {v x y : m × n → ℂ} {a b : ℝ}

open Johnston

def Rigid (v : m × n → ℂ) (a : ℝ) : Prop :=
  ∃ x y, OrthoPair x y ∧ probe v *ᵥ x = (a:ℂ) • x ∧
    probe v *ᵥ y = (a:ℂ) • y ∧ gradient v x ≠ gradient v y

theorem Hits.rigid (h : Hits X v) (pair : OrthoPair x y)
    (hx : probe v *ᵥ x = (a:ℂ) • x) (hy : probe v *ᵥ y = (a:ℂ) • y)
    (hr : Rigid v a) : energy X x = energy X y ∧ star y ⬝ᵥ (X *ᵥ x) = 0 := by
  obtain ⟨u,w,q,hu,hw,hne⟩ := hr
  obtain ⟨U,hU,hc,he,hf⟩ := transport (probe_hermitian v) q pair hu hw hx hy
  have hy' : Hits (Uᴴ*X*U) v := by
    have h' := h.moved (adj hU) (by
      rw [conjTranspose_conjTranspose,preserved _ _ _ hU hc,h.cost])
    rwa [conjTranspose_conjTranspose] at h'
  have h' := hy'.tied q hu hw hne
  simp only [energy,moved_dot,he,hf] at h'
  exact h'

theorem Hits.ordered (h : Hits X v) (pair : OrthoPair x y)
    (hx : probe v *ᵥ x = (a:ℂ) • x) (hy : probe v *ᵥ y = (b:ℂ) • y)
    (hab : b ≤ a) (htie : a = b → Rigid v a) :
    energy X x ≤ energy X y ∧ star y ⬝ᵥ (X *ᵥ x) = 0 := by
  rcases hab.eq_or_lt with e | e
  · subst b
    obtain ⟨he,hf⟩ := h.rigid pair hx hy (htie rfl)
    exact ⟨he.le,hf⟩
  exact h.strict pair hx hy e

theorem Hits.off (h : Hits X v) (pair : OrthoPair x y)
    (hx : probe v *ᵥ x = (a:ℂ) • x) (hy : probe v *ᵥ y = (b:ℂ) • y)
    (htie : a = b → Rigid v a) : star y ⬝ᵥ (X *ᵥ x) = 0 := by
  rcases le_or_gt b a with hab|hab
  · exact (h.ordered pair hx hy hab htie).2
  rw [hermitian_dot h.pos.isHermitian,(h.strict pair.symm hy hx hab).2,star_zero]

end

end E19.Minimum
end
