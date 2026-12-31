import Physics.Thermal.Response

section
/-! The real northern carrier has a strictly positive direction at every
covariance in the answer. A complex positivity witness alone would not
give this statement without a passage back to the real domain. -/
namespace Equilibrium.Boson
noncomputable section
open Single FieldTheory.Foundation Equilibrium.Heat
open MeasureTheory Filter
open FieldTheory.Scalar.GaussianHilbert FieldTheory.Scalar.RealGaussianHilbert FieldTheory.Scalar.FockDirectSum
open FieldTheory.Scalar.RoundClosed FieldTheory.Scalar.RoundPositivity FieldTheory.Scalar.RoundParity
open FieldTheory.Scalar.RoundCutoff FieldTheory.Scalar.RoundCollarWitness FieldTheory.Scalar.RoundDetermination
open FieldTheory.Scalar.ReflectedCasimir FieldTheory.Scalar.RoundCollar FieldTheory.Scalar.RoundBasis
open FieldTheory.Vacuum.PolynomialSymmetry
open scoped Topology
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000

def realProbe (n : ℕ) : RealNorth5 :=
  ⟨⟨cutoffLp (0 : Ix) n, by
      change ∀ᵐ x ∂(roundMeasure (E := EuclideanSpace ℝ Ix)), (cutoffLp (0 : Ix) n x).im = 0
      filter_upwards [cutoff_ae (0 : Ix) n] with x hx
      rw [hx]
      exact Complex.ofReal_im _⟩,cutoff_supported (0 : Ix) n⟩

theorem live (s : ℝ) (hs : 0 < s) :
    ∃ n, 0 < (B s hs (cutoffTest (0 : Ix) n) (cutoffTest (0 : Ix) n)).re := by
  let P : Polynomial ℝ := Polynomial.X + Polynomial.C s
  have hp (k : ℕ) : 0 < P.eval (FieldTheory.Scalar.RoundEigenvalues.lambda 5 k) := by
    simp only [P, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    apply add_pos_of_nonneg_of_pos _ hs
    unfold FieldTheory.Scalar.RoundEigenvalues.lambda
    exact mul_nonneg (Nat.cast_nonneg _) (by norm_num; linarith [Nat.cast_nonneg (α:=ℝ) k])
  obtain ⟨K,hK,hb,l,hT,_,hl,_⟩ := concrete_collar_test P (by decide : 2 ≤ 5) hp (0 : Ix)
  obtain ⟨n,hn⟩ := (hT.eventually (eventually_gt_nhds (hl (by simp [P])))).exists
  have eq : multiplier (fun t => (P.eval t)⁻¹) K hK hb (iterOne (0 : Ix) n) =
      massiveResolvent s hs (iterOne (0 : Ix) n) := by
    rw [affine_resolvent _ K hK hb 1 s hs (fun k => by simp [P])]
    simp
  change 0 < pairing (pull (0 : Ix) (iterOne (0 : Ix) n))
    (multiplier (fun t => (P.eval t)⁻¹) K hK hb (iterOne (0 : Ix) n)) at hn
  rw [eq] at hn
  let f := cutoffTest (0 : Ix) n
  change 0 < (B s hs (casimir f) (casimir f)).re at hn
  rw [casimir_left_pair,casimir_right_pair,← mul_assoc,neg_mul_neg,← Complex.ofReal_mul,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hn
  exact ⟨n,pos_of_mul_pos_right hn (mul_pos hs hs).le⟩

end
end Equilibrium.Boson
end

section
/-! Construct two actual linear maps on a concrete algebraic span from
adjoint matrix elements. No independence or nonzero Gram determinant
is required. This also covers null labels. -/
namespace Equilibrium.Boson
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {ι : Type*} (v : ι → E)
abbrev Core := Submodule.span ℂ (Set.range v)
abbrev Maps := Module.End ℂ (Core v)
def generator (i : ι) : Core v := ⟨v i,Submodule.subset_span ⟨i,rfl⟩⟩

theorem generated (p : Core v → Prop)
    (mem : ∀ i, p (generator v i)) (zero : p 0)
    (add : ∀ x y, p x → p y → p (x+y)) (smul : ∀ (c : ℂ) x, p x → p (c • x))
    (x : Core v) : p x :=
  Submodule.span_induction (p:=fun y h => p ⟨y,h⟩)
    (by rintro _ ⟨i,rfl⟩; exact mem i) zero
    (fun x y hx hy => add ⟨x,hx⟩ ⟨y,hy⟩)
    (fun c x hx => smul c ⟨x,hx⟩) x.property

theorem separate {x y : Core v}
    (eq : ∀ j, inner ℂ x (generator v j) = inner ℂ y (generator v j)) : x = y := by
  apply ext_inner_right ℂ
  apply generated v
  · exact eq
  · simp
  · intro a b ha hb
    rw [inner_add_right,inner_add_right,ha,hb]
  · intro c a ha
    rw [inner_smul_right,inner_smul_right,ha]

theorem maps_ext {A B : Maps v} (eq : ∀ i, A (generator v i) = B (generator v i)) :
    A = B := by
  apply LinearMap.ext
  apply generated v
  · exact eq
  · simp
  · intro a b ha hb
    rw [map_add,map_add,ha,hb]
  · intro c a ha
    rw [map_smul,map_smul,ha]

def AdjointPair (R D : Maps v) := ∀ x y, inner ℂ (R x) y = inner ℂ x (D y)

theorem realize (U D : ι → Core v)
    (h : ∀ i j, inner ℂ (U i) (generator v j) = inner ℂ (generator v i) (D j)) :
    ∃ R : Maps v, (∀ i, R (generator v i) = U i) ∧
        ∀ x j, inner ℂ (R x) (generator v j) = inner ℂ x (D j) := by
  have existsImage : ∀ x : Core v, ∃ y, ∀ j, inner ℂ y (generator v j) = inner ℂ x (D j) := by
    apply generated v
    · exact fun i => ⟨U i,h i⟩
    · exact ⟨0,fun _ => by simp⟩
    · rintro x y ⟨a,ha⟩ ⟨b,hb⟩
      exact ⟨a+b,fun j => by rw [inner_add_left,inner_add_left,ha,hb]⟩
    · rintro c x ⟨a,ha⟩
      exact ⟨c • a,fun j => by rw [inner_smul_left,inner_smul_left,ha]⟩
  choose f hf using existsImage
  let R : Maps v := {
    toFun := f
    map_add' x y := separate v (fun j => by rw [hf,inner_add_left,inner_add_left,hf,hf])
    map_smul' c x := separate v (fun j => by
      rw [hf,inner_smul_left,inner_smul_left,hf]; rfl)
  }
  exact ⟨R,fun i => separate v (fun j => (hf _ _).trans (h i j).symm),hf⟩

theorem realize_pair (U D : ι → Core v)
    (h : ∀ i j, inner ℂ (U i) (generator v j) = inner ℂ (generator v i) (D j)) :
    ∃ R A : Maps v, (∀ i, R (generator v i) = U i) ∧
      (∀ i, A (generator v i) = D i) ∧ AdjointPair v R A := by
  obtain ⟨R,hr,elem⟩ := realize v U D h
  have rev (i j : ι) : inner ℂ (D i) (generator v j) = inner ℂ (generator v i) (U j) := by
    simpa only [inner_conj_symm] using congrArg (starRingEnd ℂ) (h j i).symm
  obtain ⟨A,ha,_⟩ := realize v D U rev
  refine ⟨R,A,hr,ha,fun x => ?_⟩
  apply generated v
  · intro i
    rw [ha,elem]
  · simp
  · intro a b ha hb
    rw [inner_add_right,map_add,inner_add_right,ha,hb]
  · intro c a h
    rw [inner_smul_right,map_smul,inner_smul_right,h]

theorem determined_pair {R D : Maps v} (h : AdjointPair v R D)
    {r d : Maps v} (k : AdjointPair v r d)
    (eq : ∀ i, r (generator v i) = R (generator v i)) :
    (r,d) = (R,D) := by
  have e := maps_ext v eq
  subst r
  exact Prod.ext rfl (LinearMap.ext fun y =>
    ext_inner_left ℂ fun x => (k x y).symm.trans (h x y))

end
end Equilibrium.Boson
end

section
/-! Polarization in the algebraic span. The needed directional coefficient
belongs to a finite-dimensional subspace of the product of the real lines.
Thus weak differentiation below never takes us out of the actual core. -/
namespace Equilibrium.Boson
noncomputable section
open Filter Topology
open scoped BigOperators Topology
set_option maxHeartbeats 1000000

variable {V : Type*} (f g : V → ℝ)
def curve (m : ℕ) (t : ℝ) (w : V) := (f w + t * g w)^m

theorem finite_curve (m : ℕ) :
    FiniteDimensional ℝ (Submodule.span ℝ (Set.range (curve f g m))) := by
  let h (k : ℕ) (w : V) := f w ^ k * g w ^ (m-k) * (m.choose k : ℝ)
  let T := Submodule.span ℝ (h '' (↑(Finset.range (m+1)) : Set ℕ))
  have : FiniteDimensional ℝ T :=
    FiniteDimensional.span_of_finite ℝ ((Finset.finite_toSet _).image _)
  apply Submodule.finiteDimensional_of_le (S₂:=T)
  apply Submodule.span_le.mpr
  rintro _ ⟨t,rfl⟩
  have eq : curve f g m t = ∑ k ∈ Finset.range (m+1), t^(m-k) • h k := by
    funext w
    rw [curve,add_pow,Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro k _
    simp only [Pi.smul_apply,smul_eq_mul,h,mul_pow]
    ring
  rw [eq]
  exact Submodule.sum_mem T (fun k hk =>
    T.smul_mem _ (Submodule.subset_span ⟨k,hk,rfl⟩))

theorem mixed_power (n : ℕ) :
    (fun w => (f w)^n * g w) ∈ Submodule.span ℝ (Set.range (curve f g (n+1))) := by
  let m := n+1
  let S := Submodule.span ℝ (Set.range (curve f g m))
  have : FiniteDimensional ℝ S := finite_curve f g m
  let u : V → ℝ := fun w => (f w)^n * g w
  have d (w : V) : HasDerivAt (fun r => curve f g m r w) ((m:ℝ) * u w) 0 := by
    have h := ((hasDerivAt_id' (0:ℝ)).mul_const (g w)).const_add (f w)
    simpa only [curve,u,zero_mul,add_zero,one_mul,m,Nat.add_sub_cancel,mul_assoc] using
      h.fun_pow m
  have lim : Tendsto (fun r : ℝ => r⁻¹ • (curve f g m (0+r) - curve f g m 0))
      (𝓝[≠] 0) (𝓝 ((m:ℝ) • u)) :=
    tendsto_pi_nhds.mpr (fun w => (d w).tendsto_slope_zero)
  have mem (r : ℝ) : curve f g m r ∈ S := Submodule.subset_span ⟨r,rfl⟩
  have h : (m:ℝ) • u ∈ S := S.closed_of_finiteDimensional.mem_of_tendsto lim
    (Eventually.of_forall fun r => S.smul_mem _ (S.sub_mem (mem (0+r)) (mem 0)))
  have hn : (m:ℝ) ≠ 0 := by unfold m; positivity
  simpa only [inv_smul_smul₀ hn] using S.smul_mem (m:ℝ)⁻¹ h

end
end Equilibrium.Boson
end

section
/-! The concrete algebraic core generated by all real Wick powers in
the Hilbert direct sum. Its generators may satisfy arbitrary linear
relations. Polarization constructs the mixed vectors within this core. -/
namespace Equilibrium.Boson
noncomputable section
open FieldTheory.Scalar.GaussianHilbert FieldTheory.Scalar.FockDirectSum
open scoped ComplexConjugate
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 170000
variable {V : Type*} [AddCommGroup V] [Module ℝ V] (B : ReflectedForm V)

def powers (i : ℕ × V) := wickPower B i.1 i.2
abbrev FiniteWick := Core (powers B)
abbrev Operator := Maps (powers B)
def W (n : ℕ) (u : V) : FiniteWick B := generator (powers B) (n,u)

theorem gram (n m : ℕ) (u v : V) :
    inner ℂ (W B n u) (W B m v) =
      if n = m then (n.factorial : ℂ) * (B.bilin u v : ℂ)^n else 0 := by
  change inner ℂ (wickPower B n u) (wickPower B m v) = _
  by_cases h : n = m
  · subst m
    rw [ite_eq_left rfl,wickPower_inner_same]
    push_cast
    rfl
  · rw [ite_eq_right h,wickPower_inner_ne B h]

def MatrixWord (n : ℕ) (x : FiniteWick B) (p : V → ℝ) :=
  ∀ m v, inner ℂ x (W B m v) =
    if n = m then (n.factorial : ℂ) * (p v : ℂ) else 0

theorem mixed_vector (u f : V) (n : ℕ) :
    ∃ x : FiniteWick B, MatrixWord B (n+1) x (fun v => B.bilin u v ^ n * B.bilin f v) := by
  let a := fun v => B.bilin u v
  let b := fun v => B.bilin f v
  have hm := mixed_power a b n
  apply Submodule.span_induction
    (p:=fun q _ => ∃ x : FiniteWick B, MatrixWord B (n+1) x q) _ _ _ _ hm
  · rintro _ ⟨r,rfl⟩
    refine ⟨W B (n+1) (u+r • f),fun m v => ?_⟩
    rw [gram]
    simp only [curve,a,b,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
      smul_eq_mul,Complex.ofReal_pow]
  · exact ⟨0,fun _ _ => by simp⟩
  · rintro p q _ _ ⟨x,hx⟩ ⟨y,hy⟩
    refine ⟨x+y,fun m v => ?_⟩
    rw [inner_add_left,hx,hy,Pi.add_apply,Complex.ofReal_add,mul_add]
    split <;> simp
  · rintro c p _ ⟨x,hx⟩
    refine ⟨(c:ℂ) • x,fun m v => ?_⟩
    rw [inner_smul_left,hx,Complex.conj_ofReal,Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul]
    split <;> ring

def down (f : V) : ℕ × V → FiniteWick B
  | (0,_) => 0
  | (n+1,u) => (((n+1:ℕ):ℂ) * (B.bilin f u : ℂ)) • W B n u

theorem pair_exists (f : V) :
    ∃ R A : Operator B, (∀ i, A (generator (powers B) i) = down B f i) ∧
        AdjointPair (powers B) R A := by
  choose x hx using fun (i : ℕ × V) => mixed_vector B i.2 f i.1
  have agree (i j : ℕ × V) :
      inner ℂ (x i) (generator (powers B) j) =
        inner ℂ (generator (powers B) i) (down B f j) := by
    obtain ⟨n,u⟩ := i
    obtain ⟨m,v⟩ := j
    change inner ℂ (x (n,u)) (W B m v) = inner ℂ (W B n u) (down B f (m,v))
    rw [hx]
    cases m with
    | zero => simp [down]
    | succ m =>
      simp only [down,inner_smul_right,gram,Nat.succ.injEq,Nat.factorial_succ,
        Nat.cast_mul,Complex.ofReal_mul,Complex.ofReal_pow]
      by_cases e : n = m
      · subst m
        simp
        ring
      · simp [e]
  obtain ⟨R,A,_,act,adj⟩ := realize_pair (powers B) x (down B f) agree
  exact ⟨R,A,act,adj⟩

end
end Equilibrium.Boson
end

section
/-! A polynomial observable x has homogeneous coefficient
〈x,W_n(v)〉/n!. Multiplication by the linear function v ↦ B(f,v)
defines creation. Adjointness defines annihilation. Neither the
annihilation formula nor any commutator is part of these two tests. -/
namespace Equilibrium.Boson
noncomputable section
open FieldTheory.Scalar.GaussianHilbert FieldTheory.Scalar.FockDirectSum
open scoped ComplexConjugate
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 170000
variable {V : Type*} [AddCommGroup V] [Module ℝ V] (B : ReflectedForm V)

abbrev Duo := Operator B × Operator B

def Acts (f : V) (q : Duo B) : Prop :=
  (∀ (x : FiniteWick B) (v : V),
    inner ℂ (q.1 x) (W B 0 v) = 0 ∧
    ∀ n : ℕ, inner ℂ (q.1 x) (W B (n+1) v) =
      (((n+1:ℕ):ℂ) * (B.bilin f v : ℂ)) * inner ℂ x (W B n v)) ∧
  AdjointPair (powers B) q.1 q.2

variable {B} {f g : V} {q p : Duo B}

theorem Acts.zero (hq : Acts B f q) (v : V) : q.2 (W B 0 v) = 0 := by
  apply ext_inner_left ℂ
  intro x
  rw [← hq.2, (hq.1 x v).1, inner_zero_right]

theorem Acts.lower (hq : Acts B f q) (n : ℕ) (v : V) :
    q.2 (W B (n+1) v) = (((n+1:ℕ):ℂ) * (B.bilin f v : ℂ)) • W B n v := by
  apply ext_inner_left ℂ
  intro x
  rw [← hq.2, (hq.1 x v).2, inner_smul_right]

theorem Acts.unique (hq : Acts B f q) (hp : Acts B f p) : p = q := by
  apply determined_pair _ hq.2 hp.2
  intro i
  apply separate
  rintro ⟨n,v⟩
  change inner ℂ _ (W B n v) = inner ℂ _ (W B n v)
  cases n with
  | zero => rw [(hp.1 _ v).1,(hq.1 _ v).1]
  | succ n => rw [(hp.1 _ v).2,(hq.1 _ v).2]

theorem pair (B : ReflectedForm V) (f : V) : ∃! q, Acts B f q := by
  obtain ⟨R,A,h,adj⟩ := pair_exists B f
  have a : Acts B f (R,A) := by
    refine ⟨fun x v => ⟨?_,fun n => ?_⟩,adj⟩
    · change inner ℂ (R x) (generator (powers B) (0,v)) = 0
      rw [adj,h,down,inner_zero_right]
    · change inner ℂ (R x) (generator (powers B) (n+1,v)) = _
      rw [adj,h,down,inner_smul_right]
  exact ⟨_,a,fun _ => a.unique⟩

theorem Acts.create_same (hq : Acts B f q) (n : ℕ) :
    q.1 (W B n f) = W B (n+1) f := by
  apply separate
  rintro ⟨j,v⟩
  change inner ℂ _ (W B j v) = inner ℂ _ (W B j v)
  cases j with
  | zero => rw [(hq.1 _ v).1,gram]; simp
  | succ m =>
    rw [(hq.1 _ v).2,gram,gram]
    by_cases h : n = m
    · subst m
      simp [Nat.factorial_succ,pow_succ]
      ring
    · simp [h]

theorem independent_iff (B : ReflectedForm V) (f : V) :
    LinearIndependent ℂ (fun n => W B n f) ↔ 0 < B.bilin f f := by
  constructor
  · intro h
    refine lt_of_le_of_ne (B.pos f) (fun e => ?_)
    have hz : inner ℂ (W B 1 f) (W B 1 f) = 0 := by rw [gram]; simp [← e]
    exact h.ne_zero 1 ((inner_self_eq_zero (𝕜:=ℂ)).mp hz)
  · intro h
    apply linearIndependent_of_ne_zero_of_inner_eq_zero
    · intro n
      apply (inner_self_ne_zero (𝕜:=ℂ)).mp
      rw [gram,ite_eq_left rfl]
      exact mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero n)
        (pow_ne_zero _ (by exact_mod_cast h.ne'))
    · intro i j h
      rw [gram,ite_eq_right h]

end
end Equilibrium.Boson
end

section
/-! Matrix coefficients identify the annihilator as a directional
derivative on the entire algebraic core. -/
namespace Equilibrium.Boson
noncomputable section
open FieldTheory.Scalar.GaussianHilbert FieldTheory.Scalar.FockDirectSum
open scoped ComplexConjugate
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 170000
variable {V : Type*} [AddCommGroup V] [Module ℝ V] (B : ReflectedForm V)

theorem linear_deriv (u v f : V) :
    HasDerivAt (fun t : ℝ => (B.bilin u (v+t • f) : ℂ)) (B.bilin u f : ℂ) 0 := by
  have h := ((hasDerivAt_id' (0:ℝ)).mul_const (B.bilin u f)).const_add (B.bilin u v)
  simpa only [map_add,map_smul,smul_eq_mul,one_mul] using h.ofReal_comp

variable {B} {f g : V} {q p : Duo B}

theorem Acts.on_word (hq : Acts B f q) (m n : ℕ) (u v : V) :
    HasDerivAt (fun t : ℝ => inner ℂ (W B m u) (W B n (v+t • f)))
      ((n:ℂ) * inner ℂ (q.2 (W B m u)) (W B (n-1) v)) 0 := by
  cases m with
  | zero =>
    simp only [gram,hq.zero,inner_zero_left,mul_zero,pow_zero]
    exact hasDerivAt_const 0 _
  | succ m =>
    cases n with
    | zero =>
      simp only [gram,Nat.succ_ne_zero,ite_false,Nat.cast_zero,zero_mul]
      exact hasDerivAt_const 0 _
    | succ n =>
      rw [hq.lower]
      by_cases eq : m = n
      · subst n
        simp only [gram,ite_true,inner_smul_left,Nat.add_sub_cancel,
          map_mul,map_natCast,Complex.conj_ofReal]
        have h := ((linear_deriv B u v f).fun_pow (m+1)).const_mul
          ((m+1).factorial:ℂ)
        convert h using 1
        simp only [zero_smul,add_zero,Nat.add_sub_cancel,Nat.factorial_succ,
          Nat.cast_mul,B.symm f u]
        ring
      · simp only [inner_smul_left,gram,Nat.add_sub_cancel,Nat.succ.injEq,eq,ite_false,mul_zero]
        exact hasDerivAt_const 0 _

theorem Acts.direction (hq : Acts B f q) (v : V) (n : ℕ) (x : FiniteWick B) :
    HasDerivAt (fun t : ℝ => inner ℂ x (W B n (v+t • f)))
      ((n:ℂ) * inner ℂ (q.2 x) (W B (n-1) v)) 0 := by
  revert x
  apply generated (powers B)
  · rintro ⟨m,u⟩
    exact hq.on_word m n u v
  · simp only [inner_zero_left,map_zero,mul_zero]
    exact hasDerivAt_const 0 _
  · intro a b ha hb
    simp only [inner_add_left,map_add,mul_add]
    exact ha.add hb
  · intro c a ha
    simp only [inner_smul_left,map_smul]
    rw [mul_left_comm (n:ℂ)]
    exact ha.const_mul _

end
end Equilibrium.Boson
end

section
/-! Canonical commutation relations for any two real labels, on the
invariant algebraic domain. The product rule gives the cross term.
The test for the operators contains no commutator. -/
namespace Equilibrium.Boson
noncomputable section
open FieldTheory.Scalar.GaussianHilbert FieldTheory.Scalar.FockDirectSum
open scoped ComplexConjugate
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 170000
variable {V : Type*} [AddCommGroup V] [Module ℝ V] (B : ReflectedForm V)

variable {B} {f g : V} {q p : Duo B}

theorem Acts.creations (hq : Acts B f q) (hp : Acts B g p) (x : FiniteWick B) :
    q.1 (p.1 x) = p.1 (q.1 x) := by
  apply separate
  rintro ⟨n,v⟩
  change inner ℂ _ (W B n v) = inner ℂ _ (W B n v)
  cases n with
  | zero => rw [(hq.1 _ v).1,(hp.1 _ v).1]
  | succ n =>
    rw [(hq.1 _ v).2,(hp.1 _ v).2]
    cases n with
    | zero => rw [(hq.1 x v).1,(hp.1 x v).1,mul_zero,mul_zero]
    | succ n => rw [(hp.1 x v).2,(hq.1 x v).2]; ring

theorem Acts.annihilations (hq : Acts B f q) (hp : Acts B g p) (x : FiniteWick B) :
    q.2 (p.2 x) = p.2 (q.2 x) := by
  apply ext_inner_left ℂ
  intro y
  rw [← hq.2,← hp.2,← hp.2,← hq.2,hq.creations hp]

theorem Acts.mixed (hq : Acts B f q) (hp : Acts B g p) (x : FiniteWick B) :
    q.2 (p.1 x) - p.1 (q.2 x) = (B.bilin f g : ℂ) • x := by
  apply separate
  rintro ⟨n,v⟩
  change inner ℂ _ (W B n v) = inner ℂ _ (W B n v)
  have hn : ((n+1:ℕ):ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have a := hq.direction v (n+1) (p.1 x)
  have b := ((linear_deriv B g v f).const_mul ((n+1:ℕ):ℂ)).mul (hq.direction v n x)
  simp only [fun y => (hp.1 x y).2 n,Nat.add_sub_cancel] at a
  have eq := a.unique b
  simp only [zero_smul,add_zero,B.symm g f] at eq
  have e : inner ℂ (p.1 (q.2 x)) (W B n v) =
      ((n:ℂ) * (B.bilin g v:ℂ)) * inner ℂ (q.2 x) (W B (n-1) v) := by
    cases n with
    | zero => simp [(hp.1 _ v).1]
    | succ n => rw [(hp.1 _ v).2,Nat.add_sub_cancel]
  rw [inner_sub_left,inner_smul_left,Complex.conj_ofReal,e]
  apply mul_left_cancel₀ hn
  rw [mul_sub,eq]
  ring

end
end Equilibrium.Boson
end

section
/-! Density of the common invariant domain. Restricted to one real test,
the actual eigenvalues of creation after annihilation are n B(f,f).
The null case has just its vacuum vector in the cyclic ladder. -/
namespace Equilibrium.Boson
noncomputable section
open FieldTheory.Scalar.GaussianHilbert FieldTheory.Scalar.FockDirectSum
open scoped ComplexConjugate
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 170000
variable {V : Type*} [AddCommGroup V] [Module ℝ V] (B : ReflectedForm V)

theorem total : Dense (↑(FiniteWick B) : Set (Fock B)) := by
  have incl : Submodule.span ℂ (Set.range (exponential B)) ≤ (FiniteWick B).topologicalClosure := by
    apply Submodule.span_le.mpr
    rintro _ ⟨f,rfl⟩
    have hs := lp.hasSum_single ENNReal.ofNat_ne_top (exponential B f)
    apply (FiniteWick B).isClosed_topologicalClosure.mem_of_tendsto hs
    apply Filter.Eventually.of_forall
    intro s
    apply Submodule.sum_mem
    intro i _
    have he : wickPower B i f ∈ FiniteWick B := (W B i f).property
    rw [wickPower,lp.single_smul] at he
    have hn : (i.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
    have hx := (FiniteWick B).smul_mem (i.factorial:ℂ)⁻¹ he
    rw [inv_smul_smul₀ hn] at hx
    exact (FiniteWick B).le_topologicalClosure hx
  change Dense (↑(FiniteWick B) : Set (Fock B))
  intro x
  exact closure_minimal (show (↑(Submodule.span ℂ (Set.range (exponential B))) : Set (Fock B)) ⊆
      (↑(FiniteWick B).topologicalClosure : Set (Fock B)) from incl)
    (FiniteWick B).isClosed_topologicalClosure (exponential_total B x)

theorem vanishes (f : V) (n : ℕ) : W B (n+1) f = 0 ↔ B.bilin f f = 0 := by
  rw [← inner_self_eq_zero (𝕜:=ℂ),gram,ite_eq_left rfl]
  have h : ((n+1).factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  simp [h]

variable {B} {f : V} {q : Duo B}

theorem Acts.number (hq : Acts B f q) (n : ℕ) :
    q.1 (q.2 (W B n f)) = ((n:ℂ) * (B.bilin f f : ℂ)) • W B n f := by
  cases n with
  | zero => rw [hq.zero,map_zero,Nat.cast_zero,zero_mul,zero_smul]
  | succ n => rw [hq.lower,map_smul,hq.create_same]

theorem Acts.null (hq : Acts B f q) : q = 0 ↔ B.bilin f f = 0 := by
  constructor
  · intro h
    have hz := hq.create_same 0
    rw [h] at hz
    exact (vanishes B f 0).mp hz.symm
  · intro h
    have hf : testImage B f = 0 := (inner_self_eq_zero (𝕜:=ℂ)).mp (by
      rw [testImage_inner,h,Complex.ofReal_zero])
    have vanish (v : V) : B.bilin f v = 0 := by
      exact Complex.ofReal_injective (by
        rw [← testImage_inner,hf,inner_zero_left,Complex.ofReal_zero])
    have empty : Acts B f 0 := by
      refine ⟨fun x v => ⟨by simp,fun n => ?_⟩,fun x y => ?_⟩
      · simp [vanish]
      · simp
    exact empty.unique hq

end
end Equilibrium.Boson
end

section
/-! The same response ratio as on the fermionic state, now evaluated
at adjacent eigenvalues of the Wick operator a†a for an arbitrary real
label. This is an exact count law for each cyclic ladder. -/
namespace Equilibrium.Boson
noncomputable section
open FieldTheory.Scalar.GaussianHilbert FieldTheory.Scalar.FockDirectSum
open scoped ComplexConjugate
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 170000
variable {V : Type*} [AddCommGroup V] [Module ℝ V] (B : ReflectedForm V)

open Equilibrium.Heat

def unitMass (r : ℝ) (n : ℕ) := (1-r)*r^n

theorem geometric {r : ℝ} (lo : 0 ≤ r) (hi : r < 1) (p : ℕ → ℝ) :
    HasSum p 1 ∧ (∀ n, p (n+1) = r * p n) ↔ p = unitMass r := by
  have hs := hasSum_geometric_of_lt_one lo hi
  have nz : 1-r ≠ 0 := (sub_pos.mpr hi).ne'
  constructor
  · rintro ⟨hp,h⟩
    have eq (n : ℕ) : p n = p 0 * r^n := by
      induction n with
      | zero => simp
      | succ n ih => rw [h,ih,pow_succ]; ring
    have u : p 0 * (1-r)⁻¹ = 1 := by
      refine (hs.mul_left (p 0)).unique ?_
      exact (show p = (fun i => p 0 * r^i) from funext eq) ▸ hp
    have h₀ : p 0 = 1-r := by
      rw [← div_eq_mul_inv,div_eq_iff nz,one_mul] at u
      exact u
    exact funext fun n => (eq n).trans (congrArg (· * r^n) h₀)
  · rintro rfl
    refine ⟨?_,fun n => ?_⟩
    · have hk := hs.mul_left (1-r)
      rw [mul_inv_cancel₀ nz] at hk
      exact hk
    · rw [unitMass,unitMass,pow_succ]; ring

theorem geometric_mean {r : ℝ} (lo : 0 ≤ r) (hi : r < 1) :
    HasSum (fun n : ℕ => (n:ℝ) * unitMass r n) (r/(1-r)) := by
  have hr : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg lo]
  have h := (hasSum_coe_mul_geometric_of_norm_lt_one hr).mul_left (1-r)
  have nz : 1-r ≠ 0 := (sub_pos.mpr hi).ne'
  convert h using 1
  · funext n
    unfold unitMass
    ring
  · field_simp

def Counts (f : V) (w : ℝ → ℝ) (p : ℕ → ℝ) : Prop :=
  HasSum p 1 ∧ ∀ n, (W B (n+1) f = 0 → p (n+1) = 0) ∧
    (W B (n+1) f ≠ 0 → p (n+1) = w (B.bilin f f) * p n)

def rate (f : V) (b : ℝ) :=
  if B.bilin f f = 0 then 0 else boltzmann b (B.bilin f f)

theorem rate_bounds (f : V) {b : ℝ} (hb : 0 < b) :
    0 ≤ rate B f b ∧ rate B f b < 1 := by
  unfold rate
  split
  · exact ⟨le_rfl,zero_lt_one⟩
  · rename_i h
    exact ⟨(Real.exp_pos _).le,Real.exp_lt_one_iff.mpr
      (neg_neg_of_pos (mul_pos hb (lt_of_le_of_ne (B.pos f) (Ne.symm h))))⟩

theorem counts_iff (f : V) {b : ℝ} (hb : 0 < b) (p : ℕ → ℝ) :
    Counts B f (boltzmann b) p ↔ p = unitMass (rate B f b) := by
  rw [← geometric (rate_bounds B f hb).1 (rate_bounds B f hb).2,Counts]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro n
  simp only [rate,ne_eq,vanishes]
  by_cases e : B.bilin f f = 0
  · simp [e]
  · simp [e]

theorem planck (f : V) {b : ℝ} (hb : 0 < b) :
    (∃! p, Counts B f (boltzmann b) p) ∧
    ∀ p, Counts B f (boltzmann b) p →
      (∀ n, 0 ≤ p n) ∧
      (B.bilin f f = 0 → ∀ n, p n = if n = 0 then 1 else 0) ∧
      (0 < B.bilin f f →
        HasSum (fun n : ℕ => (n:ℝ) * p n) (1 / (Real.exp (b * B.bilin f f) - 1))) := by
  refine ⟨⟨_,(counts_iff B f hb _).mpr rfl,fun p => (counts_iff B f hb p).mp⟩,?_⟩
  intro p hp
  rw [(counts_iff B f hb p).mp hp]
  have hr := rate_bounds B f hb
  refine ⟨fun n => mul_nonneg (sub_nonneg.mpr hr.2.le) (pow_nonneg hr.1 n),?_,?_⟩
  · intro h n
    cases n <;> simp [unitMass,rate,h]
  · intro h
    convert geometric_mean hr.1 hr.2 using 1
    rw [rate,ite_eq_right h.ne',boltzmann,Real.exp_neg]
    have pos := Real.exp_pos (b * B.bilin f f)
    have hi := Real.one_lt_exp_iff.mpr (mul_pos hb h)
    have nz : 1 - (Real.exp (b * B.bilin f f))⁻¹ ≠ 0 :=
      (sub_pos.mpr (inv_lt_one_of_one_lt₀ hi)).ne'
    have nn := (sub_pos.mpr hi).ne'
    field_simp

end
end Equilibrium.Boson
end

section
/-! Everything here is evaluated on the original law. No scalar test
or inference condition is added. Every covariance, every label and
every member of the determined equilibrium family are covered. -/
namespace Equilibrium.Boson
noncomputable section
open FieldTheory.Scalar.GaussianHilbert FieldTheory.Scalar.FockDirectSum
open scoped ComplexConjugate
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 170000
variable {V : Type*} [AddCommGroup V] [Module ℝ V] (B : ReflectedForm V)

open Single Equilibrium.Heat

structure WickFacts : Prop where
  dense : Dense (↑(FiniteWick B) : Set (Fock B))
  determined : ∀ f, ∃! q, Acts B f q
  null : ∀ f q, Acts B f q → (q = 0 ↔ B.bilin f f = 0)
  sharp : ∀ f, LinearIndependent ℂ (fun n => W B n f) ↔ 0 < B.bilin f f
  relations : ∀ f g q p, Acts B f q → Acts B g p → ∀ x,
    q.2 (p.1 x) - p.1 (q.2 x) = (B.bilin f g : ℂ) • x ∧
    q.1 (p.1 x) = p.1 (q.1 x) ∧ q.2 (p.2 x) = p.2 (q.2 x)
  spectrum : ∀ f q, Acts B f q → ∀ n,
    q.1 (q.2 (W B n f)) = ((n:ℂ) * (B.bilin f f : ℂ)) • W B n f

theorem wick : WickFacts B where
  dense := total B
  determined := pair B
  null := fun _ _ h => h.null
  sharp := independent_iff B
  relations := fun _ _ _ _ h k x => ⟨h.mixed k x,h.creations k x,h.annihilations k x⟩
  spectrum := fun _ _ h => h.number

def Ladder (B : ReflectedForm RealNorth5) (b : Temp) (w : ℝ → ℝ) :=
  ∀ f, (∃! p, Counts B f w p) ∧
    ∀ p, Counts B f w p →
      (∀ n, 0 ≤ p n) ∧
      (B.bilin f f = 0 → ∀ n, p n = if n = 0 then 1 else 0) ∧
      (0 < B.bilin f f →
        HasSum (fun n : ℕ => (n:ℝ) * p n) (1 / (Real.exp (b.val * B.bilin f f) - 1)))

structure ScalarFacts (z : Candidate) : Prop where
  forms : ∀ h C, C ∈ (z.1 h).scalars →
    (∃! D : ReflectedForm RealNorth5, reflected C D) ∧
      ∀ D : ReflectedForm RealNorth5, reflected C D →
        completed D ∧ (∃ n, 0 < D.bilin (realProbe n) (realProbe n)) ∧ WickFacts D
  common : ∀ h (b : Temp),
    (∃! w, Balanced (z.2 h).flow w ((z.2 h).family b)) ∧
    ∀ w, Balanced (z.2 h).flow w ((z.2 h).family b) →
      w = boltzmann b.val ∧ ∀ C, C ∈ (z.1 h).scalars →
        ∀ D : ReflectedForm RealNorth5, reflected C D → Ladder D b w

end
end Equilibrium.Boson
end
