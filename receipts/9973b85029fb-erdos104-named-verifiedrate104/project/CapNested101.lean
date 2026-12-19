import CapCompatible101
/-!
# Comparing projective labels on two finite sets
No identification of ambient samples is required. An injection of the
small population into the large one, with projective agreement on its
image up to a global invertible map, suffices.
-/
namespace CapLattice101
open CapVal101 Matrix
noncomputable section
open Classical
variable {F ι α β:Type} [Field F] [Fintype ι] {v:Place F} {g:ℕ}
  {A:Finset α} {B:Finset β} {X:α→ι→F} {Y:β→ι→F}
  {e:α→β} {T U R:Matrix ι ι F} {f h:ι→F} {i j:α}

/-- Joint sharpness after an injective reindexing. -/
theorem joint_image (hf:primitive v f) (hh:primitive v h)
    (hA:Good v X A g) (hB:Good v Y B g)
    (he:Set.MapsTo e A B) (hi:Set.InjOn e A)
    (hr:A.card+B.card≤g*A.card) :
    ∃i∈A,¬inside v X f i ∧ ¬inside v Y h (e i) := by
  by_contra! bad
  have hle : (A.filter fun a => ¬inside v X f a).card ≤ (B.filter (inside v Y h)).card := by
    apply Finset.card_le_card_of_injOn e
    · intro i hii
      obtain ⟨hi₁,hi₂⟩ := Finset.mem_filter.mp hii
      exact Finset.mem_filter.mpr ⟨he hi₁,bad i hi₁ hi₂⟩
    exact hi.mono (Finset.filter_subset _ _)
  have ha := Finset.card_filter_add_card_filter_not (s:=A) (inside v X f)
  have hb := Nat.mul_le_mul_left g (Nat.add_le_add_left hle (A.filter (inside v X f)).card)
  rw [ha,Nat.mul_add] at hb
  exact not_le_of_gt (Nat.add_lt_add (hA f hf) (hB h hh)) (hr.trans hb)

variable [DecidableEq ι]

def FiniteMap (X:α→ι→F) (Y:β→ι→F) (e:α→β) (R:Matrix ι ι F) (A:Finset α) :=
  R.det≠0 ∧ ∀i∈A,∃z:F,z≠0 ∧ Y (e i)=z • (R *ᵥ X i)

theorem FiniteMap.equal (he:∀i∈A,Y (e i)=X i) :
    FiniteMap X Y e (1:Matrix ι ι F) A :=
  ⟨by rw [Matrix.det_one];exact one_ne_zero,fun i hi =>
    ⟨1,one_ne_zero,by rw [one_mulVec,one_smul];exact he i hi⟩⟩

theorem FiniteMap.det (h:FiniteMap X Y e R A) (hu:U.det≠0) :
    (U*R).det≠0 := by
  rw [Matrix.det_mul]
  exact mul_ne_zero hu h.1

omit [DecidableEq ι] in
theorem image_inside {z:F} (hz:z≠0) (hx:X i≠0) (he:Y (e i)=z • X i) :
    inside v Y h (e i) ↔ inside v X h i :=
  inside_scale (Y:=Y ∘ e) hz hx he

theorem FiniteMap.scaled (hm:FiniteMap X Y e R A) (hi:i∈A) (U:Matrix ι ι F) :
    ∃z:F,z≠0 ∧ act U Y (e i)=z • act (U*R) X i := by
  obtain ⟨z,hz,he⟩ := hm.2 i hi
  exact ⟨z,hz,by rw [act,act,he,mulVec_smul,mulVec_mulVec]⟩

theorem FiniteMap.inside_iff (hm:FiniteMap X Y e R A) (hu:U.det≠0)
    (hi:i∈A) (hx:X i≠0) :
    inside v (act U Y) h (e i) ↔ inside v (act (U*R) X) h i := by
  obtain ⟨z,hz,he⟩ := hm.scaled hi U
  exact image_inside (e:=e) hz (mulVec_nz (hm.det hu) hx) he

variable [Nonempty ι]

theorem FiniteMap.compatible (hm:FiniteMap X Y e R A) (hT:T.det≠0) (hU:U.det≠0)
    (hn:∀a∈A,X a≠0) (hA:Good v (act T X) A g) (hB:Good v (act U Y) B g)
    (he:Set.MapsTo e A B) (hi:Set.InjOn e A)
    (hr:A.card+B.card≤g*A.card) : Compatible v T (U*R) := by
  have hu := hm.det hU
  obtain ⟨f,hf,h₁⟩ := sharp_form v (matrix_nz (transition_det hT hu))
  obtain ⟨h,hh,h₂⟩ := sharp_form v (matrix_nz (transition_det hu hT))
  obtain ⟨i,hii,hr₁,hr₂⟩ := joint_image hf hh hA hB he hi hr
  have hro := (hm.inside_iff (v:=v) (h:=h) hU hii (hn _ hii)).not.mp hr₂
  have hl := h₁ (T *ᵥ X i)
    (by rw [transition hT];exact mulVec_nz hu (hn i hii)) hr₁
  have hr' := h₂ ((U*R) *ᵥ X i)
    (by rw [transition hu];exact mulVec_nz hT (hn i hii)) hro
  rw [transition hT] at hl
  rw [transition hu] at hr'
  refine ⟨floorMat v (U*R*T⁻¹),?_⟩
  intro x hx
  have hlow := shift_once (v:=v) hT hu hx
  have hupp := shift_once (v:=v) hu hT hx
  omega

omit [Nonempty ι] in
theorem FiniteMap.aligned (hm:FiniteMap X Y e R A) (hc:Compatible v T (U*R))
    (hT:T.det≠0) (hU:U.det≠0) (hn:∀a∈A,X a≠0)
    (hi:i∈A) (hj:j∈A) (m:ℤ) :
    Aligned v (act T X i) (act T X j) m ↔ Aligned v (act U Y (e i)) (act U Y (e j)) m := by
  obtain ⟨z,hz,he⟩ := hm.scaled hi U
  obtain ⟨w,hw,hf⟩ := hm.scaled hj U
  have hu := hm.det hU
  rw [he,hf]
  exact (hc.aligned hT hu (hn i hi) (hn j hj)).trans
    (aligned_scale hz hw (mulVec_nz hu (hn i hi)) (mulVec_nz hu (hn j hj))).symm

theorem FiniteMap.transfer (hm:FiniteMap X Y e R A) (hT:T.det≠0) (hU:U.det≠0)
    (hn:∀a∈A,X a≠0) (hA:Good v (act T X) A g) (hB:Good v (act U Y) B g)
    (he:Set.MapsTo e A B) (hi:Set.InjOn e A)
    (hr:A.card+B.card≤g*A.card) (hii:i∈A) (hjj:j∈A) :
    Separated v (act T X i) (act T X j) ↔ Separated v (act U Y (e i)) (act U Y (e j)) :=
  not_congr (hm.aligned (hm.compatible hT hU hn hA hB he hi hr) hT hU hn hii hjj 1)

/-- In the equal-label case, matrix compatibility is independent of any
pointwise row choices outside these two finite sets. -/
theorem finite_equal (hxy:∀i∈A,Y (e i)=X i) (hT:T.det≠0) (hU:U.det≠0)
    (hn:∀a∈A,X a≠0) (hA:Good v (act T X) A g) (hB:Good v (act U Y) B g)
    (he:Set.MapsTo e A B) (hi:Set.InjOn e A)
    (hr:A.card+B.card≤g*A.card) : Compatible v T U := by
  simpa only [mul_one] using
    (FiniteMap.equal hxy).compatible hT hU hn hA hB he hi hr

end
end CapLattice101
