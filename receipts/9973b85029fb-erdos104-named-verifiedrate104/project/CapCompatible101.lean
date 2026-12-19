import CapBalance101
/-!
# A common normalization on overlapping good windows

A sharp row of each of the two transition matrices suffices. By counting,
there is a point of simultaneous sharpness. The transition exponents must
then cancel and this forces a common height shift on every vector.
-/
namespace CapLattice101
open CapVal101 Matrix
noncomputable section
open Classical
variable {F ι α : Type} [Field F] [Fintype ι]
  {v:Place F} {x y f:ι→F} {a b π:F} {m n:ℤ} {X:α→ι→F}
  {R S T U:Matrix ι ι F} {A B:Finset α} {u:α} {j:ι} {g:ℕ}

def Compatible (v:Place F) (T U:Matrix ι ι F) :=
  ∃m:ℤ,∀x:ι→F,x≠0 → height v (U *ᵥ x)=m+height v (T *ᵥ x)

theorem Compatible.refl (v:Place F) (T:Matrix ι ι F) : Compatible v T T :=
  ⟨0,fun _ _ => (zero_add _).symm⟩

theorem Compatible.symm (h:Compatible v T U) : Compatible v U T := by
  obtain ⟨m,hm⟩ := h
  exact ⟨-m,fun x hx => by rw [hm x hx];omega⟩

theorem Compatible.trans (h:Compatible v T U) (h':Compatible v U S) : Compatible v T S := by
  obtain ⟨m,hm⟩ := h
  obtain ⟨n,hn⟩ := h'
  exact ⟨n+m,fun x hx => by rw [hn x hx,hm x hx,add_assoc]⟩

theorem joint_out {X Y:α→ι→F} {f h:ι→F} (hf:primitive v f) (hh:primitive v h)
    (hA:Good v X A g) (hB:Good v Y B g)
    (hsub:A⊆B) (hr:A.card+B.card≤g*A.card) :
    ∃i∈A,¬inside v X f i ∧ ¬inside v Y h i := by
  by_contra! bad
  let P := A.filter (inside v X f)
  let Q := B.filter (inside v Y h)
  have hsub' : A⊆P∪Q := by
    intro i hi
    by_cases h':inside v X f i
    · exact Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨hi,h'⟩))
    exact Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨hsub hi,bad i hi h'⟩))
  have hle := Nat.mul_le_mul_left g ((Finset.card_le_card hsub').trans (Finset.card_union_le P Q))
  rw [Nat.mul_add] at hle
  exact not_le_of_gt (Nat.add_lt_add (hA f hf) (hB h hh)) (hr.trans hle)

variable [DecidableEq ι]

theorem transition (hT:T.det≠0) (U:Matrix ι ι F) (x:ι→F) :
    (U*T⁻¹) *ᵥ T *ᵥ x = U *ᵥ x := by
  rw [mulVec_mulVec,mul_assoc,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hT),mul_one]

theorem transition_det (hT:T.det≠0) (hU:U.det≠0) : (U*T⁻¹).det≠0 := by
  have hi := Matrix.det_ne_zero_of_left_inverse (T.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hT))
  rw [Matrix.det_mul]
  exact mul_ne_zero hU hi

theorem shift_once (hT:T.det≠0) (hU:U.det≠0) (hx:x≠0) :
    floorMat v (U*T⁻¹)+height v (T *ᵥ x) ≤ height v (U *ᵥ x) := by
  have hn : (U*T⁻¹) *ᵥ T *ᵥ x≠0 := by rw [transition hT];exact mulVec_nz hU hx
  have h := height_mulVec v hn
  rwa [transition hT] at h

theorem compatible [Nonempty ι] (hT:T.det≠0) (hU:U.det≠0)
    (hn:∀a∈A,X a≠0) (hA:Good v (act T X) A g) (hB:Good v (act U X) B g)
    (hsub:A⊆B) (hr:A.card+B.card≤g*A.card) : Compatible v T U := by
  obtain ⟨f,hf,h₁⟩ := sharp_form v (matrix_nz (transition_det hT hU))
  obtain ⟨h,hh,h₂⟩ := sharp_form v (matrix_nz (transition_det hU hT))
  obtain ⟨i,hi,hr₁,hr₂⟩ := joint_out hf hh hA hB hsub hr
  have hm := h₁ (T *ᵥ X i)
    (by rw [transition hT];exact mulVec_nz hU (hn i hi)) hr₁
  have hn' := h₂ (U *ᵥ X i)
    (by rw [transition hU];exact mulVec_nz hT (hn i hi)) hr₂
  rw [transition hT] at hm
  rw [transition hU] at hn'
  refine ⟨floorMat v (U*T⁻¹),?_⟩
  intro x hx
  have hlow := shift_once (v:=v) hT hU hx
  have hupp := shift_once (v:=v) hU hT hx
  omega

section
omit [DecidableEq ι]

/-- Integer level of projective closeness via all two-coordinate minors.
At level 1 this is precisely collision after primitive reduction. -/
def Aligned (v:Place F) (x y:ι→F) (m:ℤ) :=
  ∀i j,At v (x i*y j-x j*y i) (height v x+height v y+m)

def Separated (v:Place F) (x y:ι→F) := ¬Aligned v x y 1

theorem aligned_iff (hy:y≠0) :
    Aligned v x y m ↔ ∃t:F,∀i,At v (x i-t*y i) (height v x+m) := by
  constructor
  · intro h
    obtain ⟨j,hj,he⟩ := height_hit v hy
    refine ⟨x j/y j,?_⟩
    intro i
    have hi := h i j
    have eq : x i*y j-x j*y i = y j*(x i-x j/y j*y i) := by
      rw [mul_sub,mul_comm (y j) (x i),←mul_assoc (y j) (x j/y j),mul_div_cancel₀ _ hj]
    rw [eq] at hi
    exact (hi.cancel hj he).lower (by omega)
  rintro ⟨t,ht⟩ i j
  have ha := (ht i).mul (height_at v y j)
  have hb := (ht j).mul (height_at v y i)
  rw [show x i*y j-x j*y i=(x i-t*y i)*y j-(x j-t*y j)*y i by ring]
  exact (ha.sub hb).lower (by omega)

theorem aligned_scale (ha:a≠0) (hb:b≠0) (hx:x≠0) (hy:y≠0) :
    Aligned v (a • x) (b • y) m ↔ Aligned v x y m := by
  rw [Aligned,Aligned,height_smul v ha hx,height_smul v hb hy]
  simp only [Pi.smul_apply,smul_eq_mul]
  have hprod : ∀i j,a*x i*(b*y j)-a*x j*(b*y i)=a*b*(x i*y j-x j*y i) := by
    intro i j;ring
  have he := v.prod _ _ ha hb
  constructor
  · intro h i j
    have hh := h i j
    rw [hprod] at hh
    exact (hh.cancel (mul_ne_zero ha hb) he).lower (by omega)
  intro h i j
  rw [hprod]
  have hp : At v (a*b) (v.ord a+v.ord b) := .inr he.ge
  exact (hp.mul (h i j)).lower (by omega)

theorem inside_scale {X Y:α→ι→F} {i:α} (ha:a≠0) (hx:X i≠0) (he:Y i=a • X i) :
    inside v Y f i ↔ inside v X f i := by
  rw [inside,inside,he,height_smul v ha hx,dotProduct_smul]
  change At v (a*(f ⬝ᵥ X i)) _ ↔ _
  constructor
  · intro h
    exact (h.cancel ha rfl).lower (by omega)
  intro h
  exact ((show At v a (v.ord a) from .inr (le_refl _)).mul h).lower (by omega)

end

theorem Compatible.transfer (h:Compatible v T U) (hT:T.det≠0) (hU:U.det≠0)
    (hx:x≠0) (hy:y≠0) (ha:Aligned v (T *ᵥ x) (T *ᵥ y) m) :
    Aligned v (U *ᵥ x) (U *ᵥ y) m := by
  obtain ⟨t,ht⟩ := (aligned_iff (mulVec_nz hT hy)).mp ha
  have h₁ : ∀i,At v ((T *ᵥ (x-t • y)) i) (height v (T *ᵥ x)+m) := by
    intro i
    rw [mulVec_sub,mulVec_smul]
    exact ht i
  apply (aligned_iff (mulVec_nz hU hy)).mpr
  refine ⟨t,?_⟩
  intro i
  change At v ((U *ᵥ x-t • (U *ᵥ y)) i) _
  rw [←mulVec_smul,←mulVec_sub]
  by_cases hz:x-t • y=0
  · rw [hz,mulVec_zero]
    exact At.zero _ _
  have hlow := height_ge (mulVec_nz hT hz) h₁
  obtain ⟨n,hn⟩ := h
  apply (height_at v _ i).lower
  rw [hn x hx,hn _ hz]
  omega

theorem Compatible.aligned (h:Compatible v T U) (hT:T.det≠0) (hU:U.det≠0)
    (hx:x≠0) (hy:y≠0) :
    Aligned v (T *ᵥ x) (T *ᵥ y) m ↔ Aligned v (U *ᵥ x) (U *ᵥ y) m :=
  ⟨h.transfer hT hU hx hy,h.symm.transfer hU hT hx hy⟩

theorem Compatible.separated (h:Compatible v T U) (hT:T.det≠0) (hU:U.det≠0)
    (hx:x≠0) (hy:y≠0) :
    Separated v (T *ᵥ x) (T *ᵥ y) ↔ Separated v (U *ᵥ x) (U *ᵥ y) :=
  not_congr (h.aligned hT hU hx hy)

end
end CapLattice101

