import E19.Minimum

/-!
# A minimizing state in Schmidt coordinates

We allow different local dimensions. Fix an embedding of the smaller
index type in the larger one. The eigenvectors for the partial transpose
of the pure test are diagonal cells and symmetric or antisymmetric
combinations of two exchanged cells. A nonzero probe eigenvalue gives
a kernel response supported on just the indices of its monomial.
At eigenvalue zero we use the two opposite responses from any pair
of one positive and one zero Schmidt coefficient.

This gives sparsity, order and a balanced allocation of diagonal entries.
For a vanishing coefficient the corresponding charges are zero, so
division in the allocation formula is harmless.
-/
noncomputable section
namespace E19.Minimum
open Matrix Frames Factors
open scoped ComplexOrder MatrixOrder ComplexConjugate Kronecker

/-! ## Rectangular Schmidt decomposition and covariance -/

section
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
variable {X : Joint m n} {v x y : m × n → ℂ} {a b : ℝ}
variable {f : m ↪ n} {s : m → ℝ} {i j k l : m}
open Johnston

def ket (f : m ↪ n) (s : m → ℝ) : m × n → ℂ :=
  fun p => if p.2 = f p.1 then s p.1 else 0

end

section
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
variable {X : Joint m n} {v x y : m × n → ℂ} {a b : ℝ}
variable {f : m ↪ n} {s : m → ℝ} {i j k l : m}
open Johnston

omit [DecidableEq m] [DecidableEq n] in
theorem flatten (A : Matrix m n ℂ) (U : Mat m) (V : Mat n) :
    (fun p : m × n => (U*A*V) p.1 p.2) =
      (U ⊗ₖ Vᵀ) *ᵥ (fun p : m × n => A p.1 p.2) := by
  funext ⟨i,j⟩
  simp only [Matrix.mul_apply,Finset.sum_mul,mulVec,dotProduct,
    Fintype.sum_prod_type,kroneckerMap_apply,Matrix.transpose_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

omit [Fintype m] in
theorem gram_diag (f : m ↪ n) (d : m → ℝ) (hd : ∀ i, 0 ≤ d i) :
    let D : Matrix n m ℂ := Matrix.of fun j i => ket f (fun k => Real.sqrt (d k)) (i,j)
    diagonal (fun i => (d i:ℂ)) = Dᴴ*D := by
  intro D
  ext i j
  by_cases e : i = j
  · subst j
    simp [D,ket,Matrix.mul_apply,apply_ite (starRingEnd ℂ),ite_mul]
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt (hd i)]
  · simp [D,ket,Matrix.mul_apply,apply_ite (starRingEnd ℂ),ite_mul,
      f.injective.eq_iff,e,Ne.symm e]

theorem schmidt (v : m × n → ℂ) (f : m ↪ n) :
    ∃ (U : Mat m) (V : Mat n) (s : m → ℝ),
      U ∈ unitaryGroup m ℂ ∧ V ∈ unitaryGroup n ℂ ∧
      (∀ i, 0 ≤ s i) ∧ (U ⊗ₖ Vᵀ) *ᵥ v = ket f s := by
  let A := Matrix.of fun (i : m) (j : n) => v (i,j)
  have hp := Matrix.posSemidef_conjTranspose_mul_self Aᴴ
  obtain ⟨U,hu,he⟩ := diagonalize hp.isHermitian
  let s (i : m) := Real.sqrt (hp.isHermitian.eigenvalues i)
  let D : Matrix n m ℂ := Matrix.of fun j i => ket f s (i,j)
  have hd : (Aᴴ*U)ᴴ * (Aᴴ*U) = Dᴴ*D := by
    rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Uᴴ,he]
    exact gram_diag f _ hp.eigenvalues_nonneg
  obtain ⟨V,hv,heq⟩ := gram_unitary _ _ hd
  refine ⟨Uᴴ,Vᴴ,s,adj hu,adj hv,fun _ => Real.sqrt_nonneg _,?_⟩
  have hg := congrArg Matrix.conjTranspose heq
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose] at hg
  change (Uᴴ ⊗ₖ Vᴴᵀ) *ᵥ (fun p : m × n => A p.1 p.2) = _
  rw [← flatten,hg]
  funext ⟨i,j⟩
  simp [D,ket,apply_ite (starRingEnd ℂ)]

theorem tensor_unitary {U : Mat m} {V : Mat n} (hu : U ∈ unitaryGroup m ℂ)
    (hv : V ∈ unitaryGroup n ℂ) : U ⊗ₖ V ∈ unitaryGroup (m × n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff',star_eq_conjTranspose,conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul,left hu,left hv,one_kronecker_one]

omit [DecidableEq m] [DecidableEq n] in
theorem covariance (X : Joint m n) (U : Mat m) (V : Mat n) :
    pt ((U ⊗ₖ Vᴴ) * X * (U ⊗ₖ Vᴴ)ᴴ) = (U ⊗ₖ Vᵀ) * pt X * (U ⊗ₖ Vᵀ)ᴴ := by
  ext ⟨i,k⟩ ⟨j,l⟩
  simp only [pt,Matrix.of_apply,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.conjTranspose_apply,
    Matrix.transpose_apply,kroneckerMap_apply,star_mul,star_star,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun y _ => by ring

end

section
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
variable {X : Joint m n} {v x y : m × n → ℂ} {a b : ℝ}
variable {f : m ↪ n} {s : m → ℝ} {i j k l : m}
open Johnston

theorem Hits.rotate (h : Hits X v) {U : Mat m} {V : Mat n}
    (hu : U ∈ unitaryGroup m ℂ) (hv : V ∈ unitaryGroup n ℂ) :
    Hits ((U ⊗ₖ Vᴴ) * X * (U ⊗ₖ Vᴴ)ᴴ) ((U ⊗ₖ Vᵀ) *ᵥ v) := by
  have hw := tensor_unitary hu (Matrix.transpose_mem_unitaryGroup_iff.mpr hv)
  refine ⟨h.pos.mul_mul_conjTranspose_same _,h.all.conjugate (tensor_unitary hu (adj hv)),?_⟩
  rw [covariance,mulVec_mulVec,Matrix.mul_assoc (_ * pt X),left hw,Matrix.mul_one,
    ← mulVec_mulVec,h.zero,mulVec_zero]

theorem undo {U : Mat m} {V : Mat n} (hu : U ∈ unitaryGroup m ℂ)
    (hv : V ∈ unitaryGroup n ℂ)
    (hs : Separable ((U ⊗ₖ V) * X * (U ⊗ₖ V)ᴴ)) : Separable X := by
  have he := hs.map Uᴴ Vᴴ
  have hw := left (tensor_unitary hu hv)
  rwa [← conjTranspose_kronecker,conjTranspose_conjTranspose,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,hw,Matrix.one_mul,Matrix.mul_assoc,hw,Matrix.mul_one] at he

theorem Hits.reduce (h : Hits X v) (hv : v ≠ 0) (f : m ↪ n)
    (solve : ∀ (Y : Joint m n) (t : m → ℝ), (∀ i, 0 ≤ t i) → (∃ i, 0 < t i) →
      Hits Y (ket f t) → Separable Y) : Separable X := by
  obtain ⟨U,V,s,hu,hw,hs,he⟩ := schmidt v f
  have hp : ∃ i, 0 < s i := by
    by_contra! hzero
    have hz : ket f s = 0 := by
      funext p
      simp [ket,le_antisymm (hzero p.1) (hs p.1)]
    apply hv
    have hx := left (tensor_unitary hu (Matrix.transpose_mem_unitaryGroup_iff.mpr hw))
    rw [← one_mulVec v,← hx,← mulVec_mulVec,he,hz,mulVec_zero]
  have hh := h.rotate hu hw
  rw [he] at hh
  exact undo hu (adj hw) (solve _ s hs hp hh)

end

/-! ## The weighted exchange operator -/

section
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
variable {X : Joint m n} {v x y : m × n → ℂ} {a b : ℝ}
variable {f : m ↪ n} {s : m → ℝ} {i j k l : m}
open Johnston
open Test (halfRoot halfRoot_sq)

def cell (f : m ↪ n) (i j : m) := basisVec (i,f j)

def wave (f : m ↪ n) (i j : m) (e : ℝ) :=
  halfRoot • cell f i j + (e*halfRoot) • cell f j i

omit [Fintype m] [Fintype n] in
theorem ket_entry (f : m ↪ n) (s : m → ℝ) (i j : m) :
    ket f s (i,f j) = if j = i then (s i:ℂ) else 0 := by
  simp [ket,f.injective.eq_iff]

omit [Fintype m] [Fintype n] in
theorem cell_entry (f : m ↪ n) (i j k l : m) :
    cell f i j (k,f l) = if k = i ∧ l = j then 1 else 0 := by
  simp [cell,basisVec,Pi.single_apply,f.injective.eq_iff]

theorem cell_dot (f : m ↪ n) (i j : m) (z : m × n → ℂ) :
    star (cell f i j) ⬝ᵥ z = z (i,f j) := by
  simp [cell,basisVec,Pi.star_single,single_dotProduct]

theorem read_wave (f : m ↪ n) (i j : m) (e : ℝ) (z : m × n → ℂ) :
    star (wave f i j e) ⬝ᵥ z =
      (halfRoot:ℂ) * z (i,f j) + (e:ℂ)*halfRoot*z (j,f i) := by
  simp [wave,star_smul,add_dotProduct,smul_dotProduct,cell_dot,Complex.real_smul]

theorem wave_dot (f : m ↪ n) (hij : i ≠ j) (e r : ℝ) :
    star (wave f i j e) ⬝ᵥ wave f i j r = (1+(e:ℂ)*r)/2 := by
  rw [read_wave]
  simp [wave,cell_entry,hij,hij.symm,Complex.real_smul]
  have hh : (halfRoot:ℂ)^2 = 1/2 := by rw [← Complex.ofReal_pow,halfRoot_sq]; norm_num
  linear_combination (1+(e:ℂ)*r) * hh

theorem waves (f : m ↪ n) (hij : i ≠ j) :
    OrthoPair (wave f i j 1) (wave f i j (-1)) := by
  constructor <;> rw [wave_dot f hij] <;> norm_num

theorem swap_cell (f : m ↪ n) (s : m → ℝ) (i j : m) :
    probe (ket f s) *ᵥ cell f i j = ((s i*s j : ℝ):ℂ) • cell f j i := by
  rw [cell,basisVec,mulVec_single_one]
  funext ⟨k,u⟩
  by_cases hk : k = j
  · subst k
    by_cases hu : u = f i <;> simp [probe,pt,ket,hu,cell,basisVec,mul_comm]
  · simp [probe,pt,ket,f.injective.eq_iff,hk,Ne.symm hk,cell,basisVec]

theorem swap_wave (f : m ↪ n) (s : m → ℝ) (i j : m) {e : ℝ} (he : e^2 = 1) :
    probe (ket f s) *ᵥ wave f i j e = ((e*(s i*s j) : ℝ):ℂ) • wave f i j e := by
  have real_smul (r : ℝ) (z : m × n → ℂ) : (r:ℂ) • z = r • z := by
    funext p
    simp [Complex.real_smul]
  rw [wave,mulVec_add,mulVec_smul,mulVec_smul,swap_cell,swap_cell,real_smul,
    real_smul,real_smul,smul_add,smul_smul,smul_smul,smul_smul,smul_smul]
  have h₁ : e * (s i * s j) * (e * halfRoot) = halfRoot * (s i * s j) := by
    linear_combination (halfRoot*s i*s j) * he
  rw [h₁,add_comm,show e * halfRoot * (s j * s i) = e*(s i*s j)*halfRoot by ring]

omit [DecidableEq m] in
theorem gradient_entry (f : m ↪ n) (s : m → ℝ) (x : m × n → ℂ) (i : m) :
    gradient (ket f s) x (i,f i) = ∑ j, x (i,f j) * conj (x (j,f i)) * s j := by
  simp [gradient,response,pt,ket,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,mul_ite]

end

section
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
variable {X : Joint m n} {v x y : m × n → ℂ} {a b : ℝ}
variable {f : m ↪ n} {s : m → ℝ} {i j k l : m}
open Johnston
open Test (halfRoot halfRoot_sq)

variable {e : ℝ}

theorem grad_diag (f : m ↪ n) (s : m → ℝ) (i k : m) :
    gradient (ket f s) (cell f i i) (k,f k) = if k=i then (s i:ℂ) else 0 := by
  rw [gradient_entry]
  by_cases h : k=i
  · subst k
    simp [cell_entry,apply_ite (starRingEnd ℂ)]
  · simp [cell_entry,h]

theorem grad_first (f : m ↪ n) (s : m → ℝ) (hij : i ≠ j) (e : ℝ) :
    gradient (ket f s) (wave f i j e) (i,f i) = (e:ℂ)*s j/2 := by
  rw [gradient_entry,Finset.sum_eq_single j]
  · simp [wave,cell_entry,hij,hij.symm,Complex.real_smul]
    have hh : (halfRoot:ℂ)^2 = 1/2 := by rw [← Complex.ofReal_pow,halfRoot_sq]; norm_num
    linear_combination (e:ℂ)*s j * hh
  · intro l _ h
    simp [wave,cell_entry,hij,h]
  · simp

theorem grad_second (f : m ↪ n) (s : m → ℝ) (hij : i ≠ j) (e : ℝ) :
    gradient (ket f s) (wave f i j e) (j,f j) = (e:ℂ)*s i/2 := by
  rw [gradient_entry,Finset.sum_eq_single i]
  · simp [wave,cell_entry,hij,hij.symm,Complex.real_smul]
    have hh : (halfRoot:ℂ)^2 = 1/2 := by rw [← Complex.ofReal_pow,halfRoot_sq]; norm_num
    linear_combination (e:ℂ)*s i * hh
  · intro l _ h
    simp [wave,cell_entry,hij.symm,h]
  · simp

theorem grad_wave (f : m ↪ n) (s : m → ℝ) (hij : i ≠ j)
    (ha : e * (s i*s j) ≠ 0) (k : m) :
    gradient (ket f s) (wave f i j e) (k,f k) ≠ 0 ↔ k=i ∨ k=j := by
  have he : e ≠ 0 := left_ne_zero_of_mul ha
  have hi := left_ne_zero_of_mul (right_ne_zero_of_mul ha)
  have hj := right_ne_zero_of_mul (right_ne_zero_of_mul ha)
  by_cases h : k=i
  · subst k
    rw [grad_first f s hij]
    simp [he,hj]
  by_cases h' : k=j
  · subst k
    rw [grad_second f s hij]
    simp [he,hi]
  rw [gradient_entry]
  simp [wave,cell_entry,h,h']

theorem inactive (f : m ↪ n) (s : m → ℝ) (hp : ∃ i, 0 < s i)
    (hz : s j = 0) : Rigid (ket f s) 0 := by
  obtain ⟨i,hi⟩ := hp
  have hij : i ≠ j := fun h => hi.ne' ((congrArg s h).trans hz)
  refine ⟨_,_,waves f hij,?_,?_,?_⟩
  · simpa [hz] using swap_wave f s i j (e := 1) (by norm_num)
  · simpa [hz] using swap_wave f s i j (e := -1) (by norm_num)
  intro h
  have he := congrFun h (j,f j)
  rw [grad_second f s hij,grad_second f s hij] at he
  apply hi.ne'
  apply Complex.ofReal_injective
  push_cast at he ⊢
  linear_combination he

end

section
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
variable {X : Joint m n} {v x y : m × n → ℂ} {a b : ℝ}
variable {f : m ↪ n} {s : m → ℝ} {i j k l : m}
open Johnston
open Test (halfRoot halfRoot_sq)

structure Slot (f : m ↪ n) (s : m → ℝ) (i j : m) (x : m × n → ℂ) (a : ℝ) : Prop where
  unit : star x ⬝ᵥ x = 1
  eig : probe (ket f s) *ᵥ x = (a:ℂ) • x
  form : ∃ p q : ℝ, x = p • cell f i j + q • cell f j i
  zero : a = 0 → s i = 0 ∨ s j = 0
  read : a ≠ 0 → ∀ k, gradient (ket f s) x (k,f k) ≠ 0 ↔ k = i ∨ k = j

theorem diagonal_slot (f : m ↪ n) (s : m → ℝ) (i : m) :
    Slot f s i i (cell f i i) (s i * s i) := by
  refine ⟨by rw [cell_dot,cell_entry,if_pos ⟨rfl,rfl⟩],swap_cell _ _ _ _,
    ⟨1,0,by simp⟩,fun hz => mul_eq_zero.mp hz,?_⟩
  intro h k
  have hi := left_ne_zero_of_mul h
  simp [grad_diag,hi]

theorem wave_slot (f : m ↪ n) (s : m → ℝ) (hij : i ≠ j) {e : ℝ} (he : e^2 = 1) :
    Slot f s i j (wave f i j e) (e * (s i * s j)) := by
  refine ⟨?_,swap_wave f s i j he,⟨halfRoot,e*halfRoot,rfl⟩,?_,grad_wave f s hij⟩
  · rw [wave_dot f hij,← pow_two,← Complex.ofReal_pow,he]
    norm_num
  · have hne : e ≠ 0 := by rintro rfl; norm_num at he
    intro hz
    exact mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hne)

theorem Slot.support (h : Slot f s i j x a) (r : m) (u : n)
    (h₁ : ¬ (r = i ∧ u = f j)) (h₂ : ¬ (r = j ∧ u = f i)) : x (r,u) = 0 := by
  obtain ⟨p,q,rfl⟩ := h.form
  simp [cell,basisVec,h₁,h₂]

theorem Slot.vanish (h : Slot f s i j x a)
    (h₁ : y (i,f j) = 0) (h₂ : y (j,f i) = 0) : star x ⬝ᵥ y = 0 := by
  obtain ⟨p,q,rfl⟩ := h.form
  simp [star_smul,add_dotProduct,smul_dotProduct,cell_dot,h₁,h₂]

theorem Slot.inactive (h : Slot f s i j x a) (hp : ∃ t, 0 < s t) (ha : a = 0) :
    Rigid (ket f s) a := by
  subst a
  rcases h.zero rfl with hi|hj
  · exact Minimum.inactive f s hp hi
  · exact Minimum.inactive f s hp hj

def Different (i j k l : m) : Prop :=
  ¬ (i=k ∧ j=l) ∧ ¬ (i=l ∧ j=k)

omit [Fintype m] [DecidableEq m] in
theorem Different.symm (h : Different i j k l) : Different k l i j := by
  unfold Different at *
  grind

theorem Slot.pair (hx : Slot f s i j x a) (hy : Slot f s k l y b)
    (hd : Different i j k l) : OrthoPair x y := by
  refine ⟨hx.unit,hy.unit,hx.vanish (hy.support _ _ ?_ ?_) (hy.support _ _ ?_ ?_)⟩
  all_goals simp only [f.injective.eq_iff]; unfold Different at hd; grind

theorem Slot.tie (hx : Slot f s i j x a) (hy : Slot f s k l y a)
    (hd : Different i j k l) (hp : ∃ t, 0 < s t) : Rigid (ket f s) a := by
  by_cases ha : a = 0
  · exact hx.inactive hp ha
  refine ⟨_,_,hx.pair hy hd,hx.eig,hy.eig,?_⟩
  intro hg
  have he (r : m) : r=i ∨ r=j ↔ r=k ∨ r=l := by
    rw [← hx.read ha,← hy.read ha,hg]
  have hi := he i
  have hj := he j
  have hk := he k
  have hl := he l
  unfold Different at hd
  grind

theorem Slot.off (h : Hits X (ket f s)) (hp : ∃ t, 0 < s t)
    (hx : Slot f s i j x a) (hy : Slot f s k l y b) (hd : Different i j k l) :
    star y ⬝ᵥ (X *ᵥ x) = 0 := by
  refine h.off (hx.pair hy hd) hx.eig hy.eig ?_
  rintro rfl
  exact hx.tie hy hd hp

end

section
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
variable {X : Joint m n} {v x y : m × n → ℂ} {a b : ℝ}
variable {f : m ↪ n} {s : m → ℝ} {i j k l : m}
open Johnston
open Test (halfRoot halfRoot_sq)

def Outside (f : m ↪ n) (x : m × n → ℂ) : Prop := ∀ i j, x (i,f j) = 0

omit [DecidableEq m] in
theorem Outside.zero (h : Outside f y) (s : m → ℝ) :
    probe (ket f s) *ᵥ y = (↑(0:ℝ):ℂ) • y := by
  rw [Complex.ofReal_zero,zero_smul]
  funext ⟨i,u⟩
  simp only [mulVec,dotProduct,Fintype.sum_prod_type,probe,pt,Matrix.of_apply,
    outer_apply,Pi.zero_apply]
  refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
  by_cases he : l = f i
  · subst l
    rw [h,mul_zero]
  simp [ket,he]

theorem Slot.outside (hx : Slot f s i j x a) (hy : Outside f y)
    (hn : star y ⬝ᵥ y = 1) : OrthoPair x y :=
  ⟨hx.unit,hn,hx.vanish (hy i j) (hy j i)⟩

theorem Slot.test (f : m ↪ n) (s : m → ℝ) (i j : m) (z : m × n → ℂ)
    (h : ∀ x a, Slot f s i j x a → star x ⬝ᵥ z = 0) : z (i,f j) = 0 := by
  by_cases he : i = j
  · subst j
    exact (cell_dot f i i z).symm.trans (h _ _ (diagonal_slot f s i))
  have h₁ := h _ _ (wave_slot f s he (e := 1) (by norm_num))
  have h₂ := h _ _ (wave_slot f s he (e := -1) (by norm_num))
  rw [read_wave] at h₁ h₂
  have hr : (halfRoot:ℂ)^2 = 1/2 := by rw [← Complex.ofReal_pow,halfRoot_sq]; norm_num
  push_cast at h₁ h₂
  linear_combination (halfRoot:ℂ) * h₁ + (halfRoot:ℂ) * h₂ - (2*z (i,f j))*hr

theorem Slot.sparse (hx : Slot f s i j x a) (h : Hits X (ket f s)) (hp : ∃ t, 0 < s t)
    (k : m) (u : n) (h₁ : ¬ (k=i ∧ u=f j)) (h₂ : ¬ (k=j ∧ u=f i)) :
    (X *ᵥ x) (k,u) = 0 := by
  by_cases huv : ∃ l, u=f l
  · obtain ⟨l,rfl⟩ := huv
    have hd : Different i j k l := by
      simp only [f.injective.eq_iff] at h₁ h₂
      unfold Different
      grind
    exact Slot.test f s k l _ fun _ _ hy => Slot.off h hp hx hy hd
  have hy : Outside f (basisVec (k,u)) := by
    intro i j
    have hne : f j ≠ u := fun e => huv ⟨j,e.symm⟩
    simp [basisVec,hne]
  have he := h.off (hx.outside hy (by rw [basis_dot,if_pos rfl])) hx.eig (hy.zero s)
    (hx.inactive hp)
  simpa [basisVec,Pi.star_single,single_dotProduct] using he

theorem entry_sparse (h : Hits X (ket f s)) (hp : ∃ t, 0 < s t)
    (i j k : m) (u : n) (h₁ : ¬ (k=i ∧ u=f j)) (h₂ : ¬ (k=j ∧ u=f i)) :
    X (k,u) (i,f j) = 0 := by
  have hh : (X *ᵥ basisVec (k,u)) (i,f j) = 0 := by
    apply Slot.test f s i j
    intro x a hx
    rw [hermitian_dot h.pos.isHermitian]
    rw [show star (basisVec (k,u)) ⬝ᵥ (X *ᵥ x) = (X *ᵥ x) (k,u) by
      simp [basisVec,Pi.star_single,single_dotProduct],hx.sparse h hp k u h₁ h₂,star_zero]
  rw [← element X (k,u) (i,f j),hermitian_dot h.pos.isHermitian,
    show star (basisVec (i,f j)) ⬝ᵥ (X *ᵥ basisVec (k,u)) = (X *ᵥ basisVec (k,u)) (i,f j) by
      simp [basisVec,Pi.star_single,single_dotProduct],hh,star_zero]

end

/-! ## Matrix entries on the embedded square -/

section
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
variable {X : Joint m n} {v x y : m × n → ℂ} {a b : ℝ}
variable {f : m ↪ n} {s : m → ℝ} {i j k l : m}
open Johnston
open Test (halfRoot halfRoot_sq)

def pop (X : Joint m n) (f : m ↪ n) (i j : m) : ℝ := (X (i,f j) (i,f j)).re

def charge (X : Joint m n) (f : m ↪ n) (i j : m) : ℝ :=
  if i=j then 0 else -(X (i,f j) (j,f i)).re

omit [DecidableEq n] [Fintype m] [Fintype n] in
theorem no_loop (X : Joint m n) (f : m ↪ n) (i : m) : charge X f i i = 0 := if_pos rfl

omit [DecidableEq n] [Fintype m] [Fintype n] in
theorem charge_symm (h : X.IsHermitian) (f : m ↪ n) (i j : m) :
    charge X f i j = charge X f j i := by
  have e := congrArg (fun M => M (i,f j) (j,f i)) h.eq
  change star (X (j,f i) (i,f j)) = _ at e
  rw [charge,charge,← e,Complex.star_def,Complex.conj_re]
  simp only [eq_comm]

omit [DecidableEq m] [DecidableEq n] in
theorem actual (h : X.PosSemidef) (x : m × n → ℂ) :
    (energy X x : ℂ) = star x ⬝ᵥ (X *ᵥ x) := by
  exact Complex.ext rfl (Complex.le_def.mp (h.dotProduct_mulVec_nonneg x)).2

omit [DecidableEq m] [DecidableEq n] in
theorem positive (h : X.PosSemidef) (x : m × n → ℂ) : 0 ≤ energy X x :=
  (Complex.le_def.mp (h.dotProduct_mulVec_nonneg x)).1

theorem cell_energy (X : Joint m n) (f : m ↪ n) (i j : m) :
    energy X (cell f i j) = pop X f i j := by
  rw [energy,cell,element,pop]

theorem pop_entry (h : X.PosSemidef) (f : m ↪ n) (i j : m) :
    X (i,f j) (i,f j) = (pop X f i j : ℂ) := by
  rw [← cell_energy,actual h,cell,element]

theorem pop_nonneg (h : X.PosSemidef) (f : m ↪ n) (i j : m) : 0 ≤ pop X f i j := by
  rw [← cell_energy]
  exact positive h _

theorem cell_value (X : Joint m n) (f : m ↪ n) (i j k l : m) :
    star (cell f i j) ⬝ᵥ (X *ᵥ cell f k l) = X (i,f j) (k,f l) :=
  element X _ _

theorem wave_value (X : Joint m n) (f : m ↪ n) (i j : m) (e r : ℝ) :
    star (wave f i j e) ⬝ᵥ (X *ᵥ wave f i j r) =
      (X (i,f j) (i,f j) + (r:ℂ)*X (i,f j) (j,f i) +
        (e:ℂ)*X (j,f i) (i,f j) + (e:ℂ)*r*X (j,f i) (j,f i))/2 := by
  simp only [wave,star_add,star_smul,star_trivial,mulVec_add,mulVec_smul,add_dotProduct,
    smul_dotProduct,dotProduct_add,dotProduct_smul,cell_value,Complex.real_smul,
    Complex.ofReal_mul]
  have hh : (halfRoot:ℂ)^2 = 1/2 := by rw [← Complex.ofReal_pow,halfRoot_sq]; norm_num
  linear_combination (X (i,f j) (i,f j) + (r:ℂ)*X (i,f j) (j,f i) +
      (e:ℂ)*X (j,f i) (i,f j) + (e:ℂ)*r*X (j,f i) (j,f i)) * hh

end

section
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
variable {X : Joint m n} {v x y : m × n → ℂ} {a b : ℝ}
variable {f : m ↪ n} {s : m → ℝ} {i j k l : m}
open Johnston

structure Kernel (X : Joint m n) (f : m ↪ n) (s : m → ℝ) : Prop extends Hits X (ket f s) where
  coeff : ∀ i, 0 ≤ s i
  live : ∃ i, 0 < s i

theorem Kernel.weights (h : Kernel X f s) (hij : i ≠ j) :
    energy X (wave f i j 1) ≤ energy X (wave f i j (-1)) ∧
    star (wave f i j (-1)) ⬝ᵥ (X *ᵥ wave f i j 1) = 0 := by
  have hx := wave_slot f s hij (e := 1) (by norm_num)
  have hy := wave_slot f s hij (e := -1) (by norm_num)
  have hs := mul_nonneg (h.coeff i) (h.coeff j)
  exact h.ordered (waves f hij) hx.eig hy.eig (by linarith) fun he =>
    hx.inactive h.live (by linarith)

theorem Kernel.equal (h : Kernel X f s) (hij : i ≠ j) (hz : s i*s j = 0) :
    energy X (wave f i j 1) = energy X (wave f i j (-1)) := by
  have hx := wave_slot f s hij (e := 1) (by norm_num)
  have hy := wave_slot f s hij (e := -1) (by norm_num)
  have he : (-1:ℝ)*(s i*s j) = 1*(s i*s j) := by rw [hz,mul_zero,mul_zero]
  rw [he] at hy
  exact (h.rigid (waves f hij) hx.eig hy.eig (hx.inactive h.live (by rw [hz,mul_zero]))).1

theorem Kernel.sector (h : Kernel X f s) (hij : i ≠ j) :
    X (i,f j) (i,f j) =
      ((energy X (wave f i j 1) + energy X (wave f i j (-1))) / 2 : ℝ) ∧
    X (i,f j) (j,f i) =
      ((energy X (wave f i j 1) - energy X (wave f i j (-1))) / 2 : ℝ) := by
  have h₁ := actual h.pos (wave f i j 1)
  have h₂ := actual h.pos (wave f i j (-1))
  have h₃ := (h.weights hij).2
  have h₄ : star (wave f i j 1) ⬝ᵥ (X *ᵥ wave f i j (-1)) = 0 := by
    rw [hermitian_dot h.pos.isHermitian,h₃,star_zero]
  rw [wave_value] at h₁ h₂ h₃ h₄
  push_cast at h₁ h₂ h₃ h₄ ⊢
  constructor
  · linear_combination (-1/2)*h₁ - (1/2)*h₂ + (1/2)*h₃ + (1/2)*h₄
  · linear_combination (-1/2)*h₁ + (1/2)*h₂ + (1/2)*h₃ - (1/2)*h₄

theorem Kernel.costs (h : Kernel X f s) (hij : i ≠ j) :
    pop X f i j = (energy X (wave f i j 1) + energy X (wave f i j (-1))) / 2 ∧
    charge X f i j = (energy X (wave f i j (-1)) - energy X (wave f i j 1)) / 2 := by
  obtain ⟨hp,hc⟩ := h.sector hij
  rw [pop,charge,if_neg hij,hp,hc,Complex.ofReal_re,Complex.ofReal_re]
  exact ⟨rfl,by ring⟩

theorem Kernel.cross (h : Kernel X f s) (hij : i ≠ j) :
    X (i,f j) (j,f i) = -(charge X f i j : ℂ) := by
  rw [(h.sector hij).2,(h.costs hij).2]
  push_cast
  ring

theorem Kernel.charge_zero (h : Kernel X f s) (hz : s i*s j = 0) : charge X f i j = 0 := by
  by_cases he : i=j
  · subst j
    exact no_loop _ _ _
  rw [(h.costs he).2,h.equal he hz,sub_self,zero_div]

theorem Kernel.range (h : Kernel X f s) (i j : m) :
    0 ≤ charge X f i j ∧ charge X f i j ≤ pop X f i j := by
  by_cases he : i=j
  · subst j
    rw [no_loop]
    exact ⟨le_rfl,pop_nonneg h.pos _ _ _⟩
  obtain ⟨hp,hc⟩ := h.costs he
  rw [hp,hc]
  constructor
  · linarith only [(h.weights he).1]
  · linarith only [positive h.pos (wave f i j 1)]

end

/-! ## Paying for the negative coherences -/

section
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
variable {X : Joint m n} {v x y : m × n → ℂ} {a b : ℝ}
variable {f : m ↪ n} {s : m → ℝ} {i j k l : m}
open Johnston

omit [DecidableEq m] in
theorem response_ket (X : Joint m n) (f : m ↪ n) (s : m → ℝ) (i : m) :
    (pt X *ᵥ ket f s) (i,f i) = ∑ j, X (i,f j) (j,f i) * s j := by
  simp [mulVec,dotProduct,Fintype.sum_prod_type,pt,ket,mul_ite]

theorem response_real (X : Joint m n) (f : m ↪ n) (s : m → ℝ) (i : m) :
    ((pt X *ᵥ ket f s) (i,f i)).re =
      pop X f i i * s i - ∑ j, charge X f i j * s j := by
  rw [response_ket,Complex.re_sum]
  have he (j : m) :
      (X (i,f j) (j,f i) * s j).re =
        (if j=i then pop X f i i * s i else 0) - charge X f i j * s j := by
    by_cases e : j=i
    · subst j
      simp [pop,charge,Complex.mul_re]
    simp [e,charge,Ne.symm e,Complex.mul_re]
  simp only [he,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]

theorem Kernel.flow (h : Kernel X f s) (i : m) :
    pop X f i i * s i = ∑ j, charge X f i j * s j := by
  have he := response_real X f s i
  rw [h.zero,Pi.zero_apply,Complex.zero_re] at he
  exact sub_eq_zero.mp he.symm

def alloc (X : Joint m n) (f : m ↪ n) (s : m → ℝ) (i j : m) :=
  charge X f i j * s j / s i

theorem Kernel.allocated (h : Kernel X f s) (i : m) :
    (∑ j, alloc X f s i j) ≤ pop X f i i := by
  simp only [alloc,← Finset.sum_div,← h.flow i]
  by_cases he : s i = 0
  · simpa [he] using pop_nonneg h.pos f i i
  exact (mul_div_cancel_right₀ _ he).le

theorem Kernel.budget (h : Kernel X f s) (i j : m) :
    0 ≤ alloc X f s i j ∧ alloc X f s i j * alloc X f s j i = charge X f i j ^ 2 := by
  rw [alloc,alloc,charge_symm h.pos.isHermitian f j i]
  refine ⟨div_nonneg (mul_nonneg (h.range i j).1 (h.coeff j)) (h.coeff i),?_⟩
  by_cases he : s i*s j=0
  · simp [h.charge_zero he]
  have hi := left_ne_zero_of_mul he
  have hj := right_ne_zero_of_mul he
  field_simp

omit [DecidableEq m] in
theorem uniform (f : m ↪ n) (z : m × n → ℂ) :
    star (ket f (fun _ => 1)) ⬝ᵥ z = ∑ i, z (i,f i) := by
  simp [dotProduct,Fintype.sum_prod_type,ket,apply_ite (starRingEnd ℂ),ite_mul]

theorem Kernel.flat (h : Kernel X f s) :
    0 ≤ ∑ i, (pop X f i i - ∑ j, charge X f i j) := by
  have hp : (pt X).PosSemidef := by simpa using h.all 1
  have he := (Complex.le_def.mp (hp.dotProduct_mulVec_nonneg (ket f (fun _ => 1)))).1
  simpa only [uniform,Complex.re_sum,response_real,mul_one,Complex.zero_re] using he

end

end E19.Minimum
end
