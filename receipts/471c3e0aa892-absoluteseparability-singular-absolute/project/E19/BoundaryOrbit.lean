import E19.Singular
import E19.Purity

/-!
# Which points of an absolutely PPT orbit still need to be tested?

Compactness gives a minimizing pair consisting of a joint unitary
and a unit test vector. A singular input is covered by the purity
criterion. Indeed a product kernel vector forces the entire orthogonal
complement to be scalar. A general kernel vector is moved there by a
global change of basis. The last section gives the exact counterexample
reduction, leaving the unresolved case as a named proposition.
-/
noncomputable section
namespace E19.Minimum
open Matrix Frames Factors
open scoped ComplexOrder MatrixOrder ComplexConjugate Kronecker

/-! ## Attainment on the unitary orbit -/

section
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
variable {X : Joint m n} {v x y : m × n → ℂ} {a b : ℝ}
open Johnston

theorem unitaries (ι : Type) [Fintype ι] [DecidableEq ι] :
    IsCompact {U : Mat ι | U ∈ unitaryGroup ι ℂ} := by
  have h : IsCompact {U : ι → ι → ℂ | ∀ i, U i ∈ Closed.sphere ι} :=
    isCompact_pi_infinite fun _ => Closed.sphere_compact ι
  have hc : Continuous (Matrix.of : (ι → ι → ℂ) → Mat ι) :=
    continuous_matrix fun i j => (continuous_apply j).comp (continuous_apply i)
  apply (h.image hc).of_isClosed_subset
  · have he : {U : Mat ι | U ∈ unitaryGroup ι ℂ} = {U | Uᴴ*U = 1} := by
      ext U
      simp only [Set.mem_ofPred_eq,Matrix.mem_unitaryGroup_iff',star_eq_conjTranspose]
    rw [he]
    exact isClosed_eq (continuous_id.matrix_conjTranspose.matrix_mul continuous_id) continuous_const
  intro U hu
  refine ⟨U,?_,rfl⟩
  intro i
  change star (U i) ⬝ᵥ U i = 1
  have he := congrArg (fun M : Mat ι => M i i) (right hu)
  rw [dotProduct_comm]
  simpa [dotProduct,Matrix.mul_apply] using he

theorem lower_of_energies {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H : Mat ι} (h : H.IsHermitian) {a : ℝ}
    (hl : ∀ x, star x ⬝ᵥ x = 1 → a ≤ energy H x) : a • (1 : Mat ι) ≤ H := by
  obtain ⟨z,hz⟩ := exists_bottom h
  exact le_trans (smul_le_smul_of_nonneg_right (hl _ hz.1) zero_le_one) hz.2

set_option maxHeartbeats 500000 in
theorem minimum_pair [Nonempty (m × n)] (X : Joint m n) :
    ∃ U ∈ unitaryGroup (m × n) ℂ, ∃ x : m × n → ℂ, star x ⬝ᵥ x = 1 ∧
      ∀ V ∈ unitaryGroup (m × n) ℂ, ∀ z : m × n → ℂ, star z ⬝ᵥ z = 1 →
        energy (pt (U*X*Uᴴ)) x ≤ energy (pt (V*X*Vᴴ)) z := by
  let F (w : Joint m n × (m × n → ℂ)) := energy (pt (w.1*X*w.1ᴴ)) w.2
  have hc : Continuous F := by
    have ht : Continuous (pt : Joint m n → Joint m n) :=
      continuous_matrix fun i j => continuous_id.matrix_elem (i.1,j.2) (j.1,i.2)
    exact energy_cont (ht.comp ((continuous_fst.matrix_mul continuous_const).matrix_mul
      continuous_fst.matrix_conjTranspose)) continuous_snd
  let S := {U : Joint m n | U ∈ unitaryGroup (m × n) ℂ} ×ˢ Closed.sphere (m × n)
  have hs : IsCompact S := (unitaries (m × n)).prod (Closed.sphere_compact _)
  have hn : S.Nonempty :=
    ⟨(1,basisVec (Classical.arbitrary _)),Submonoid.one_mem (unitaryGroup (m × n) ℂ),by
      change star (basisVec _) ⬝ᵥ basisVec _ = 1
      rw [basis_dot,if_pos rfl]⟩
  obtain ⟨⟨U,x⟩,⟨hu,hx⟩,hmin⟩ := hs.exists_isMinOn hn hc.continuousOn
  refine ⟨U,hu,x,hx,?_⟩
  intro V hv z hz
  change F (U,x) ≤ F (V,z)
  exact hmin (show (V,z) ∈ S from ⟨hv,hz⟩)

theorem exists_minimum [Nonempty (m × n)] (h : APPT X) :
    ∃ a : ℝ, 0 ≤ a ∧ Floor X a ∧ ∃ U ∈ unitaryGroup (m × n) ℂ,
      (pt (U*X*Uᴴ) - a • 1).det = 0 ∧ Separable (U*X*Uᴴ) := by
  obtain ⟨U,hu,x,hx,hmin⟩ := minimum_pair X
  let a := energy (pt (U*X*Uᴴ)) x
  have hl : Floor X a := by
    intro V hv
    exact lower_of_energies (pt_pos (h.conjugate hv)).isHermitian (hmin V hv)
  have hx' : Bottom (pt (U*X*Uᴴ)) x := ⟨hx,hl _ hu⟩
  have hz : (pt (U*X*Uᴴ) - a • 1).det = 0 := by
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    refine ⟨x,?_,?_⟩
    · intro e
      have he := hx'.1
      rw [e,dotProduct_zero] at he
      exact zero_ne_one he
    · rw [sub_mulVec,smul_mulVec,one_mulVec,hx'.eigen,Complex.coe_smul]
      exact sub_self _
  exact ⟨a,positive (pt_pos (h.conjugate hu)) x,hl,U,hu,hz,on_orbit h hl hu hz⟩

end

/-! ## A product kernel vector and its orthogonal complement -/

section
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
variable {X : Joint m n} {v x y : m × n → ℂ} {a b : ℝ}
variable {f : m ↪ n} {s : m → ℝ} {i j k l : m}
open Johnston
open Test (halfRoot halfRoot_sq)

omit [Fintype m] [Fintype n] in
theorem probe_cell (p : m × n) : probe (basisVec p) = outer (basisVec p) (basisVec p) := by
  rcases p with ⟨i,u⟩
  ext ⟨j,w⟩ ⟨k,r⟩
  simp [probe,pt,basisVec,Pi.single_apply,apply_ite (starRingEnd ℂ)]
  split_ifs <;> simp_all

theorem probe_null {p : m × n} (h : x p = 0) :
    probe (basisVec p) *ᵥ x = (↑(0:ℝ):ℂ) • x := by
  rw [probe_cell,outer_apply_vec,show star (basisVec p) ⬝ᵥ x = x p by
    simp [basisVec,Pi.star_single,single_dotProduct],h,Complex.ofReal_zero,zero_smul,zero_smul]

theorem grad_at (p q : m × n) (y : m × n → ℂ) :
    gradient (basisVec p) y q = y (q.1,p.2) * conj (y (p.1,q.2)) := by
  rw [gradient,response,basisVec,mulVec_single_one]
  rfl

theorem rigid_product [Nontrivial m] [Nontrivial n] (p : m × n) : Rigid (basisVec p) 0 := by
  rcases p with ⟨i,u⟩
  obtain ⟨j,hj⟩ := exists_ne i
  obtain ⟨w,hw⟩ := exists_ne u
  let z := halfRoot • basisVec (i,w) + halfRoot • basisVec (j,u)
  let t := basisVec (j,w)
  have h₁ : star z ⬝ᵥ z = 1 := by
    simp [z,star_smul,add_dotProduct,smul_dotProduct,dotProduct_add,dotProduct_smul,
      basis_dot,hj,hj.symm,Complex.real_smul]
    have hh : (halfRoot:ℂ)^2 = 1/2 := by rw [← Complex.ofReal_pow,halfRoot_sq]; norm_num
    linear_combination 2*hh
  have h₂ : star t ⬝ᵥ t = 1 := by rw [basis_dot,if_pos rfl]
  have h₃ : star z ⬝ᵥ t = 0 := by
    simp [z,t,star_smul,add_dotProduct,smul_dotProduct,basis_dot,hj.symm,hw.symm]
  refine ⟨z,t,⟨h₁,h₂,h₃⟩,probe_null ?_,probe_null ?_,?_⟩
  · simp [z,basisVec,hj.symm,hw.symm]
  · simp [t,basisVec,hj.symm]
  intro he
  have h := congrFun he (j,w)
  rw [grad_at,grad_at] at h
  have hh : 0 < halfRoot := by unfold halfRoot; positivity
  simp [z,t,basisVec,hj,hj.symm,hw,hw.symm,Complex.real_smul,hh.ne'] at h

theorem product_kernel {p : m × n} (h : APPT X) (hz : X *ᵥ basisVec p = 0) :
    Hits X (basisVec p) := by
  have hp := pt_pos h
  refine ⟨pos h,h,(hp.dotProduct_mulVec_zero_iff _).mp ?_⟩
  rw [element]
  change X p p = 0
  rw [← element X,hz,dotProduct_zero]

end

section
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
variable {X : Joint m n} {v x y : m × n → ℂ} {a b : ℝ}
variable {f : m ↪ n} {s : m → ℝ} {i j k l : m}
open Johnston

theorem scalar_complement [Nontrivial m] [Nontrivial n] {p : m × n}
    (h : APPT X) (hz : X *ᵥ basisVec p = 0) :
    ∃ c : ℝ, 0 ≤ c ∧ X = c • ((1 : Joint m n) - outer (basisVec p) (basisVec p)) := by
  have hit := product_kernel h hz
  have hr := rigid_product p
  have ht : ∀ r t : m × n, r ≠ p → t ≠ p → r ≠ t →
      energy X (basisVec r) = energy X (basisVec t) ∧ X t r = 0 := by
    intro r t h₁ h₂ h₃
    have hp : OrthoPair (basisVec r) (basisVec t) :=
      ⟨by rw [basis_dot,if_pos rfl],by rw [basis_dot,if_pos rfl],by rw [basis_dot,if_neg h₃]⟩
    have he := hit.rigid hp (probe_null (by simp [basisVec,h₁.symm]))
      (probe_null (by simp [basisVec,h₂.symm])) hr
    rwa [element] at he
  obtain ⟨q,hq⟩ := exists_ne p
  let c := energy X (basisVec q)
  have hdiag (r : m × n) (he : r ≠ p) : X r r = (c:ℂ) := by
    have eq : energy X (basisVec r) = c := by
      by_cases e : r=q
      · subst r; rfl
      exact (ht r q he hq e).1
    rw [← eq,actual hit.pos,element]
  have hcol (r : m × n) : X r p = 0 := by rw [← element X r p,hz,dotProduct_zero]
  refine ⟨c,positive hit.pos _,?_⟩
  ext r t
  by_cases e : t=p
  · subst t
    rw [hcol,outer_basis]
    by_cases e : r=p
    · subst r; simp [atom]
    · simp [atom,e,Ne.symm e]
  by_cases d : r=p
  · subst r
    have hh : X p t = 0 := by
      rw [← hit.pos.isHermitian.eq,conjTranspose_apply,hcol,star_zero]
    rw [hh,outer_basis]
    simp [atom,Ne.symm e]
  by_cases he : r=t
  · subst t
    rw [hdiag r d,outer_basis]
    simp [atom,Ne.symm d,Complex.real_smul]
  rw [(ht t r e d (Ne.symm he)).2,outer_basis]
  simp [atom,Ne.symm d,he]

theorem spectrum [Nontrivial m] [Nontrivial n] (h : APPT X) (hv : star v ⬝ᵥ v = 1)
    (hz : X *ᵥ v = 0) :
    ∃ c : ℝ, 0 ≤ c ∧ X = c • ((1 : Joint m n) - outer v v) := by
  let p : m × n := Classical.arbitrary _
  obtain ⟨U,hu,he⟩ := send (x := basisVec p) (by rw [basis_dot,if_pos rfl]) hv
  have hh : (Uᴴ*X*U) *ᵥ basisVec p = 0 := by
    rw [← mulVec_mulVec,← mulVec_mulVec,he,hz,mulVec_zero]
  have ha := h.conjugate (adj hu)
  rw [conjTranspose_conjTranspose] at ha
  obtain ⟨c,hc,hc'⟩ := scalar_complement ha hh
  have hf := congrArg (fun M => U*M*Uᴴ) hc'
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,right hu,Matrix.one_mul,Matrix.mul_assoc,
    right hu,Matrix.mul_one,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sub,Matrix.sub_mul,
    Matrix.mul_one,right hu,map_outer,he] at hf
  exact ⟨c,hc,hf⟩

end

/-! ## Absolute separability for singular inputs -/

section
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
variable {X : Joint m n} {v x y : m × n → ℂ} {a b : ℝ}
variable {f : m ↪ n} {s : m → ℝ} {i j k l : m}
open Johnston

theorem complement_trace (hv : star v ⬝ᵥ v = 1) {c : ℝ}
    (he : X = c • ((1 : Joint m n) - outer v v)) :
    X.trace.re = c * ((Fintype.card (m × n) : ℝ)-1) ∧ X*X = c • X := by
  rw [he]
  constructor
  · rw [trace_smul,trace_sub,trace_one,outer_trace,hv,Complex.real_smul,
      Complex.re_ofReal_mul,Complex.sub_re,Complex.natCast_re,Complex.one_re]
  · have ht : (1 - outer v v)*(1 - outer v v) = 1 - outer v v := by
      rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,outer_mul,hv,
        one_smul,sub_self,sub_zero]
    rw [Matrix.smul_mul,Matrix.mul_smul,ht]

theorem low_purity [Nontrivial m] [Nontrivial n] (h : APPT X) (hz : X.det = 0) :
    ((Fintype.card (m × n):ℝ)-1) * (X*X).trace.re = X.trace.re^2 := by
  obtain ⟨u,hu,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  have hf : X *ᵥ Johnston.normalize u = 0 := by
    rw [Johnston.normalize,mulVec_smul,he,smul_zero]
  obtain ⟨c,_,hc⟩ := spectrum h (normalize_unit hu) hf
  obtain ⟨ht,hs⟩ := complement_trace (normalize_unit hu) hc
  rw [hs,trace_smul,Complex.real_smul,Complex.re_ofReal_mul,ht]
  ring

/-- A singular absolutely PPT matrix is absolutely separable in all
finite bipartite dimensions. This is singularity of the state itself. -/
theorem singular_absolute (h : APPT X) (hz : X.det = 0) : ASep X := by
  rcases le_or_gt (Fintype.card m) 1 with hm|hm
  · exact (Johnston.small (.inl (by omega)) (pos h)).mp h
  rcases le_or_gt (Fintype.card n) 1 with hn|hn
  · exact (Johnston.small (.inr (by omega)) (pos h)).mp h
  let _ := Fintype.one_lt_card_iff_nontrivial.mp hm
  let _ := Fintype.one_lt_card_iff_nontrivial.mp hn
  exact Purity.absolute (Fintype.one_lt_card_iff_nontrivial.mpr inferInstance) (pos h)
    (low_purity h hz).le

theorem full (h : APPT X) (he : ¬ Separable X) : X.PosDef ∧ (pt X).PosDef := by
  constructor
  · apply (pos h).posDef_iff_isUnit.mpr
    rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
    intro hz
    exact he (by simpa using singular_absolute h hz 1)
  · apply (pt_pos h).posDef_iff_isUnit.mpr
    rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
    exact fun hz => he (det_zero h hz)

end

/-! ## Reduction to a positive definite state on a boundary orbit -/

section
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
variable {X : Joint m n} {v x y : m × n → ℂ} {a b : ℝ}
variable {f : m ↪ n} {s : m → ℝ} {i j k l : m}
open Johnston

/-- A counterexample on the absolute PPT boundary. Its own partial
transpose is strictly positive. A different point on its orbit has
singular partial transpose and is separable. -/
structure BoundaryFailure (X : Joint m n) : Prop where
  pos : X.PosDef
  trace : X.trace = 1
  ppt : (pt X).PosDef
  all : APPT X
  entangled : ¬ Separable X
  contact : ∃ U ∈ unitaryGroup (m × n) ℂ,
    (pt (U*X*Uᴴ)).det = 0 ∧ Separable (U*X*Uᴴ)

theorem APPT_scale (h : APPT X) (ha : 0 ≤ a) : APPT (a • X) := by
  intro U
  rw [Matrix.mul_smul,Matrix.smul_mul,Test.pt_smul]
  exact (h U).smul ha

theorem normalize_failure (h : APPT X) (he : ¬ Separable X) {U : Joint m n}
    (hu : U ∈ unitaryGroup (m × n) ℂ) (hz : (pt (U*X*Uᴴ)).det = 0) :
    ∃ Y : Joint m n, BoundaryFailure Y := by
  let r := X.trace.re
  have hs := pos h
  have hd := Complex.le_def.mp hs.trace_nonneg
  have hr : 0 < r := by
    apply lt_of_le_of_ne hd.1
    intro e
    exact he (by rw [hs.trace_eq_zero_iff.mp (Complex.ext e.symm hd.2.symm)]; exact Separable.zero)
  let Y := r⁻¹ • X
  have hy : APPT Y := APPT_scale h (inv_nonneg.mpr hr.le)
  have hn : ¬ Separable Y := by
    intro hk
    apply he
    have hh := hk.scale hr.le
    rwa [show Y = r⁻¹ • X from rfl,smul_smul,mul_inv_cancel₀ hr.ne',one_smul] at hh
  have ht : Y.trace = 1 := by
    have htr : X.trace = (r:ℂ) := Complex.ext rfl hd.2.symm
    rw [show Y = r⁻¹ • X from rfl,trace_smul,htr,Complex.real_smul,← Complex.ofReal_mul,
      inv_mul_cancel₀ hr.ne',Complex.ofReal_one]
  have hz' : (pt (U*Y*Uᴴ)).det = 0 := by
    obtain ⟨v,hv,hv'⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    refine ⟨v,hv,?_⟩
    rw [show Y = r⁻¹ • X from rfl,Matrix.mul_smul,Matrix.smul_mul,Test.pt_smul,
      smul_mulVec,hv',smul_zero]
  have hf := full hy hn
  exact ⟨Y,hf.1,ht,hf.2,hy,hn,U,hu,hz',det_zero (hy.conjugate hu) hz'⟩

theorem boundary_failure (h : APPT X) (he : ¬ Separable X) :
    ∃ Y : Joint m n, BoundaryFailure Y := by
  rcases isEmpty_or_nonempty (m × n) with hz|hz
  · exact (he (by rw [show X = 0 by ext i; exact isEmptyElim i]; exact Separable.zero)).elim
  obtain ⟨a,ha,hl,U,hu,hd,_⟩ := exists_minimum h
  have hh := floor_iff.mp hl
  refine normalize_failure hh ?_ hu ?_
  · intro hs
    exact he (by simpa using hs.add (separable_one.scale ha))
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,
    right hu,shift,hd]

theorem BoundaryFailure.refutes (h : BoundaryFailure X) : ¬ Question m n := by
  intro hq
  have hs := (hq X h.pos.posSemidef h.trace).mp h.all
  exact h.entangled (by simpa using hs 1)

/-- Exact reduction in arbitrary finite dimensions. -/
theorem counterexample :
    ¬ Question m n ↔ ∃ X : Joint m n, BoundaryFailure X := by
  refine ⟨fun hn => ?_,fun ⟨_,hx⟩ => hx.refutes⟩
  by_contra h
  apply hn
  intro X _ _
  refine ⟨fun ha U => ?_,necessary⟩
  by_contra he
  exact h (boundary_failure (ha.conjugate U.property) he)

end

end E19.Minimum
end
