import MenageRookBasic
import Mathlib.Data.Fintype.Perm

namespace Menage

variable {β : Type*} [Fintype β] [DecidableEq β]

private noncomputable def imageEquiv {α : Type*} (U : Finset α) (f : α → β)
    (h : Set.InjOn f (U : Set α)) : U ≃ U.image f :=
  Equiv.ofBijective (fun x => ⟨f x,Finset.mem_image_of_mem f x.property⟩) (by
    constructor
    · intro x y hxy
      exact Subtype.ext (h x.property y.property (congrArg Subtype.val hxy))
    · rintro ⟨y,hy⟩
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      exact ⟨⟨x,hx⟩,rfl⟩)

private abbrev Outside (A : Finset β) := {x : β // x ∉ A}

private def glue {A B : Finset β} (e : A ≃ B) (f : Outside A ≃ Outside B) : Equiv.Perm β :=
  ((Equiv.sumCompl (·∈A)).symm.trans (Equiv.sumCongr e f)).trans (Equiv.sumCompl (·∈B))

private theorem glue_in {A B : Finset β} (e : A ≃ B) (f : Outside A ≃ Outside B) (x : A) :
    glue e f x=(e x).val := by simp [glue,x.property]

private theorem glue_out {A B : Finset β} (e : A ≃ B) (f : Outside A ≃ Outside B) (x : Outside A) :
    glue e f x=(f x).val := by simp [glue,x.property]

private theorem extension_count {A B : Finset β} (e : A ≃ B) :
    Fintype.card {σ : Equiv.Perm β // ∀ x : A, σ x = (e x).val} = (Fintype.card β-A.card).factorial := by
  classical
  let F (f : Outside A ≃ Outside B) : {σ : Equiv.Perm β // ∀ x : A, σ x = (e x).val} :=
    ⟨glue e f,glue_in e f⟩
  have bij : Function.Bijective F := by
    constructor
    · intro f g h
      apply Equiv.ext; intro x; apply Subtype.ext
      have hh := congrArg (fun z : {σ : Equiv.Perm β // ∀ x : A, σ x=(e x).val} => z.val x.val) h
      change glue e f x = glue e g x at hh
      simpa only [glue_out] using hh
    · rintro ⟨σ,hσ⟩
      have emem (x : β) : x∈A ↔ σ x∈B := by
        constructor
        · intro h
          rw [show σ x=(e ⟨x,h⟩).val from hσ ⟨x,h⟩]; exact (e ⟨x,h⟩).property
        · intro h
          obtain ⟨y,hy⟩ := e.surjective ⟨σ x,h⟩
          have hsame : (y:β) = x := σ.injective ((hσ y).trans (congrArg Subtype.val hy))
          exact hsame ▸ y.property
      let f : Outside A ≃ Outside B := Equiv.subtypeEquiv σ (fun x => not_congr (emem x))
      refine ⟨f,Subtype.ext (Equiv.ext fun x => ?_)⟩
      by_cases hx : x∈A
      · exact (glue_in e f ⟨x,hx⟩).trans (hσ ⟨x,hx⟩).symm
      · exact glue_out e f ⟨x,hx⟩
  have hh : Fintype.card (Outside A) = Fintype.card (Outside B) := by
    have h := Fintype.card_congr e
    simp only [Fintype.card_coe] at h
    simp [Outside,Fintype.card_subtype_compl,h]
  rw [←Fintype.card_congr (Equiv.ofBijective F bij),Fintype.card_equiv (Fintype.equivOfCardEq hh)]
  simp [Outside,Fintype.card_subtype_compl]

/-- The number of permutations extending a partial nonattacking rook placement. -/
theorem rook_extensions (R : Finset (β×β)) (h : IsRooks R) :
    Fintype.card {σ : Equiv.Perm β // ∀ z∈R, σ z.1 = z.2} = (Fintype.card β - R.card).factorial := by
  classical
  let a := imageEquiv R Prod.fst h.1
  let b := imageEquiv R Prod.snd h.2
  let e := a.symm.trans b
  have iff (σ : Equiv.Perm β) : (∀ z∈R, σ z.1=z.2) ↔ (∀ x : R.image Prod.fst, σ x=(e x).val) := by
    constructor
    · intro ok x
      obtain ⟨z,rfl⟩ := a.surjective x
      have hh := ok z.val z.property
      simpa only [e,Equiv.trans_apply,Equiv.symm_apply_apply] using (show σ (a z)=(b z).val from hh)
    · intro ok z hz
      let t : R := ⟨z,hz⟩
      have hh := ok (a t)
      simpa only [e,Equiv.trans_apply,Equiv.symm_apply_apply] using hh
  rw [Fintype.card_congr (Equiv.subtypeEquivRight iff),extension_count e,Finset.card_image_of_injOn h.1]

end Menage
