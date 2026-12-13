import CapChordClass101

namespace CapChordLabels101
noncomputable section
open Classical Finset CapChordData101
set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {ι : Type} {n J D : ℕ} {E F : Finset ι} {X Z P b : ι → ℂ} {Y : ℂ → ℂ}


variable {S T : Finset ℂ} {u v w z c d e f : ℂ}

theorem both (det : u*z-v*w ≠ 0) {x y : ℂ}
    (h₁ : lin Y u v x = lin Y u v y) (h₂ : lin Y w z x = lin Y w z y) : x = y := by
  apply mul_left_cancel₀ det
  unfold lin at h₁ h₂
  linear_combination z*h₁ - v*h₂

theorem mobius (S : Finset ℂ) (det : u*z-v*w ≠ 0)
    (hc : c ≠ 0) (hn : ∀ p ∈ S, u+v*p ≠ 0) :
    Set.InjOn (fun p => -(w+z*p)*c/(u+v*p)) S := by
  intro x hx y hy eq
  have he := (div_eq_div_iff (hn _ hx) (hn _ hy)).mp eq
  apply mul_left_cancel₀ (mul_ne_zero det hc)
  linear_combination -he

theorem vel_diff (r : Record D n E X Z P b Y) (i : ι) (hi : i ∈ E) (u v : ℂ) :
    lin Y u v (X i) - lin Y u v (Z i) = (u+v*P i)*(X i-Z i) := by
  unfold lin
  rw [r.vx _ hi,r.vz _ hi]
  ring

theorem nz_dir (r : Record D n E X Z P b Y)
    (inj : Set.InjOn (lin Y u v) ↑(E.image X ∪ E.image Z)) :
    ∀ p ∈ E.image P, u+v*p ≠ 0 := by
  intro p hp
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
  intro h
  have h1 : X i ∈ E.image X ∪ E.image Z := mem_union_left _ (mem_image_of_mem _ hi)
  have h2 : Z i ∈ E.image X ∪ E.image Z := mem_union_right _ (mem_image_of_mem _ hi)
  exact r.diff i hi (inj h1 h2 (sub_eq_zero.mp (by rw [vel_diff r i hi,h,zero_mul])))

theorem sum_case (r : Record D n E X Z P b Y)
    (par : Para Y (E.image X ∪ E.image Z)) : HasLabels E X Z P := by
  obtain ⟨u,v,w,z,c,det,eq⟩ := par
  have inj : Set.InjOn (lin Y u v) ↑(E.image X ∪ E.image Z) := by
    intro x hx y hy h
    have e₁ := eq _ hx
    have e₂ := eq _ hy
    rw [h] at e₁
    exact both det h (by linear_combination e₁-e₂)
  have hn := nz_dir r inj
  refine ⟨lin Y u v,lin Y u v,_,inj.mono (coe_subset.mpr subset_union_left),
    inj.mono (coe_subset.mpr subset_union_right),mobius _ det one_ne_zero hn,?_⟩
  intro i hi
  have ex := eq (X i) (mem_union_left _ (mem_image_of_mem _ hi))
  have ez := eq (Z i) (mem_union_right _ (mem_image_of_mem _ hi))
  apply (eq_div_iff (hn _ (mem_image_of_mem _ hi))).mpr
  apply mul_right_cancel₀ (sub_ne_zero.mpr (r.diff _ hi))
  linear_combination ex - ez - (lin Y u v (X i)+lin Y u v (Z i)) * vel_diff r i hi u v
    - vel_diff r i hi w z

theorem prod_case (r : Record D n E X Z P b Y)
    (hyp : Hyper Y (E.image X ∪ E.image Z)) :
    ∃ F ⊆ E, E.card ≤ 2*F.card ∧ HasLabels F X Z P := by
  obtain ⟨u,v,w,z,α,β,c,det,nc,eq⟩ := hyp
  let A := fun x => lin Y u v x + α
  let B := fun x => lin Y w z x + β
  have na (x) (hx : x ∈ E.image X ∪ E.image Z) : A x ≠ 0 :=
    fun h => nc (by rw [←eq _ hx,show lin Y u v x+α = 0 from h,zero_mul])
  have nb (x) (hx : x ∈ E.image X ∪ E.image Z) : B x ≠ 0 :=
    fun h => nc (by rw [←eq _ hx,show lin Y w z x+β = 0 from h,mul_zero])
  have ia : Set.InjOn A ↑(E.image X ∪ E.image Z) := by
    intro x hx y hy e
    have h : A x * B x = A y * B y := (eq _ hx).trans (eq _ hy).symm
    rw [e] at h
    exact both det (add_right_cancel e) (add_right_cancel (mul_left_cancel₀ (na _ hy) h))
  have ib : Set.InjOn (lin Y w z) ↑(E.image X ∪ E.image Z) := by
    intro x hx y hy e
    have h : A x * B x = A y * B y := (eq _ hx).trans (eq _ hy).symm
    rw [show B x = B y from congrArg (fun t => t+β) e] at h
    exact ia hx hy (mul_right_cancel₀ (nb _ hy) h)
  have hn := nz_dir r ib
  have rev : w*v-z*u ≠ 0 := by
    intro h
    exact det (by linear_combination -h)
  refine logarithm (ia.mono (coe_subset.mpr subset_union_left))
    (ia.mono (coe_subset.mpr subset_union_right)) (mobius _ rev nc hn)
    (fun _ hx => na _ (mem_union_left _ hx)) (fun _ hz => na _ (mem_union_right _ hz)) ?_
  intro i hi
  have ex : A (X i) * B (X i) = c := eq _ (mem_union_left _ (mem_image_of_mem _ hi))
  have ez : A (Z i) * B (Z i) = c := eq _ (mem_union_right _ (mem_image_of_mem _ hi))
  have hx : A (X i) - A (Z i) = (u+v*P i)*(X i-Z i) := by
    simpa [A] using vel_diff r i hi u v
  have hz : B (X i) - B (Z i) = (w+z*P i)*(X i-Z i) := by
    simpa [B] using vel_diff r i hi w z
  apply (eq_div_iff (hn _ (mem_image_of_mem _ hi))).mpr
  apply mul_right_cancel₀ (sub_ne_zero.mpr (r.diff _ hi))
  linear_combination A (Z i) * ex - A (X i) * ez - c * hx - A (X i) * A (Z i) * hz

theorem labels (D J:ℕ) (hd:2≤D) (hj:0<J) :
    ∃ K N:ℕ,∀{ι:Type} {n:ℕ} {E:Finset ι} {X Z P b:ι→ℂ} {Y:ℂ→ℂ},
      N≤n → n^2≤J*E.card → Record D n E X Z P b Y → OnConic E X Z Y →
      ∃ F⊆E,n^2≤K*F.card ∧ ∃f g h:ℂ→ℂ, Set.InjOn f (F.image X) ∧
        Set.InjOn g (F.image Z) ∧ Set.InjOn h (F.image P) ∧ ∀i∈F,f (X i)+g (Z i)=h (P i) := by
  refine ⟨2*J,2*D*J+1,?_⟩
  intro ι n E X Z P b Y hn dense r hyp
  have big := manyX (show 2*D*J < n from hn) dense r
  rcases classify hd r.thinX big hyp with par|hyp'
  · exact ⟨E,Subset.refl E,dense.trans (Nat.mul_le_mul_right _ (by omega)),sum_case r par⟩
  obtain ⟨F,hF,hc,ha⟩ := prod_case r hyp'
  have hle : J*E.card ≤ 2*J*F.card := calc
    J*E.card ≤ J*(2*F.card) := Nat.mul_le_mul_left _ hc
    _ = _ := by ring
  exact ⟨F,hF,dense.trans hle,ha⟩

end
end CapChordLabels101

