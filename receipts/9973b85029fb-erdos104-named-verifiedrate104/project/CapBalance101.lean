import CapSlopeBound101
/-!
# Balancing all primitive hyperplane tests simultaneously
The hyperplane bound suffices for escape. No construction of a residue
field, extension of the valuation, or reduction coordinates is required.
-/
namespace CapLattice101
open CapVal101 Matrix
noncomputable section
open Classical
variable {F ι α : Type} [Field F] [Fintype ι]
  {v:Place F} {x y f:ι→F} {a b π:F} {m n:ℤ} {X:α→ι→F}
  {R S T:Matrix ι ι F} {A:Finset α} {u:α} {j:ι}

def Balanced (v:Place F) (Y:α→ι→F) (A:Finset α) :=
  ∀f:ι→F,primitive v f → A.card ≤ Fintype.card ι*(A.filter fun i => ¬inside v Y f i).card

def Good (v:Place F) (Y:α→ι→F) (A:Finset α) (g:ℕ) :=
  ∀f:ι→F,primitive v f → g*(A.filter (inside v Y f)).card < A.card

theorem ord_pow (v:Place F) (ha:a≠0) (d:ℕ) :
    v.ord (a^d)=(d:ℤ)*v.ord a := by
  induction d with
  | zero => simp [v.one]
  | succ d ih => rw [pow_succ,v.prod _ _ (pow_ne_zero _ ha) ha,ih];push_cast;ring

variable [DecidableEq ι]

/-- Keep row f, and multiply all the other coordinates by π. -/
def squeeze (π:F) (f:ι→F) (j:ι) :=
  diagonal (fun i => if i=j then (1:F) else π) * (1:Matrix ι ι F).updateRow j f

theorem det_squeeze (π:F) (f:ι→F) (j:ι) :
    (squeeze π f j).det=π^(Fintype.card ι-1)*f j := by
  have hrow : (∑k,f k • (1:Matrix ι ι F) k) = f := by
    ext i
    simp [Finset.sum_apply,Pi.smul_apply,Matrix.one_apply]
  have hrep := Matrix.det_updateRow_sum (1:Matrix ι ι F) j f
  rw [hrow,det_one,smul_eq_mul,mul_one] at hrep
  rw [squeeze,det_mul,det_diagonal,hrep]
  congr 1
  rw [←Finset.mul_prod_erase _ _ (Finset.mem_univ j),if_pos rfl,one_mul]
  calc
    _ = ∏ _i∈Finset.univ.erase j, π := by
      apply Finset.prod_congr rfl
      intro i hi
      exact if_neg (Finset.mem_erase.mp hi).1
    _ = _ := by simp [Finset.prod_const,Finset.card_erase_of_mem]

theorem squeeze_order (hπ:π≠0) (hv:v.ord π=1) (hj:f j≠0) (he:v.ord (f j)=0) :
    (squeeze π f j).det≠0 ∧ v.ord (squeeze π f j).det = (Fintype.card ι:ℤ)-1 := by
  rw [det_squeeze]
  have hr : 1≤Fintype.card ι := Fintype.card_pos_iff.mpr ⟨j⟩
  refine ⟨mul_ne_zero (pow_ne_zero _ hπ) hj,?_⟩
  rw [v.prod _ _ (pow_ne_zero _ hπ) hj,ord_pow v hπ,hv,he,Nat.cast_sub hr]
  simp

theorem squeeze_height (hπ:π≠0) (hv:v.ord π=1)
    (hf:primitive v f) (hj:f j≠0) (he:v.ord (f j)=0) (hx:x≠0) :
    height v x + (if At v (f ⬝ᵥ x) (height v x+1) then 1 else 0) ≤
      height v (squeeze π f j *ᵥ x) := by
  apply height_ge (mulVec_nz (squeeze_order hπ hv hj he).1 hx)
  intro i
  rw [squeeze,←mulVec_mulVec,mulVec_diagonal,updateRow_mulVec,one_mulVec]
  by_cases hi:i=j
  · subst i
    rw [if_pos rfl,one_mul,Function.update_self]
    split
    · assumption
    simpa using primitive_dot hf x
  rw [if_neg hi,Function.update_of_ne hi]
  have hπ' : At v π 1 := .inr hv.ge
  apply (hπ'.mul (height_at v x i)).lower
  split <;> omega

theorem squeeze_sum (hπ:π≠0) (hv:v.ord π=1)
    (hf:primitive v f) (hj:f j≠0) (he:v.ord (f j)=0) (hT:T.det≠0)
    (hn:∀a∈A,X a≠0) :
    (∑a∈A,height v (act T X a)) + ((A.filter (inside v (act T X) f)).card:ℤ)
      ≤ (∑a∈A,height v (act (squeeze π f j*T) X a)) := by
  rw [←Finset.sum_boole (R:=ℤ),←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a ha
  rw [act_mul]
  exact squeeze_height hπ hv hf hj he (mulVec_nz hT (hn a ha))

theorem charge_arithmetic {s t z:ℤ} {r n a b:ℕ} (hs:s+(a:ℤ)≤t)
    (h:(r:ℤ)*t-n*((r:ℤ)-1+z)≤(r:ℤ)*s-n*z) (he:a+b=n) : n≤r*b := by
  have h' := mul_le_mul_of_nonneg_left hs (Int.natCast_nonneg r)
  have he' : (a:ℤ)+b=n := by rw [←Nat.cast_add,he]
  have h'' := congrArg (fun x:ℤ => (r:ℤ)*x) he'
  apply Int.ofNat_le.mp
  rw [Nat.cast_mul]
  linarith only [h,h',h'']

theorem balanced_of_optimum (hπ:π≠0) (hv:v.ord π=1)
    (hn:∀a∈A,X a≠0) (hT:T.det≠0)
    (h:∀U:Matrix ι ι F,U.det≠0 → objective v X A U≤objective v X A T) :
    Balanced v (act T X) A := by
  intro f hf
  obtain ⟨j,hj,he⟩ := hf.2
  obtain ⟨hnz,ho⟩ := squeeze_order hπ hv hj he
  have h' := h (squeeze π f j*T) (by rw [Matrix.det_mul];exact mul_ne_zero hnz hT)
  rw [objective,objective,Matrix.det_mul,v.prod _ _ hnz hT,ho] at h'
  exact charge_arithmetic (squeeze_sum hπ hv hf hj he hT hn) h'
    (Finset.card_filter_add_card_filter_not (inside v (act T X) f))

/-- A balanced common transformation exists in the original field.
The quantile bound uses the exact inner list; balance holds for every
integral primitive form, with no uniform choice of the form needed. -/
theorem balance [Nonempty ι] (hπ:π≠0) (hv:v.ord π=1) (hA:A.Nonempty)
    (hn:∀a∈A,X a≠0) (hs:Spanning X A) :
    ∃T:Matrix ι ι F,T.det≠0 ∧ Balanced v (act T X) A := by
  obtain ⟨T,hT,ho⟩ := optimum v hA hn hs
  exact ⟨T,hT,balanced_of_optimum hπ hv hn hT ho⟩

end
end CapLattice101

