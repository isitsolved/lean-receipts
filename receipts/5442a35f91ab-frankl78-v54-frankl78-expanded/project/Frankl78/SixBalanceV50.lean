import Frankl78.SixFibreV50
namespace Frankl78
variable {α : Type*} [DecidableEq α]

/-- Sum the rank bounds over fibres of the trace on the common points.
Each row containing all six varying points contributes three extra units. -/
theorem six_balance_v50 {Y Z : Family α} {J V : Finset α}
    (hv : V.card=6) (h19 : 19≤Z.card) (h0 : ∅∈Z) (htop : V∈Z)
    (hsub : ∀ B∈Z, B⊆V) (hr : ∀ B∈Z, B≠∅ → 3≤B.card)
    (hjoin : ∀ T∈Y, ∀ B∈Z, B∪T∈Y ∧ (B∪T)∩J=T∩J)
    (hcap : ∀ T∈Y,(Y.filter (fun D=>D∩J=T∩J)).card≤6) :
    3*Y.card+3*(Y.filter (fun T=>V⊆T)).card ≤ ∑ T∈Y,(T∩V).card := by
  let proj := fun T : Finset α => T ∩ J
  let I := Y.image proj
  have hproj : ∀ T∈Y, proj T ∈ I := fun _ h => Finset.mem_image_of_mem proj h
  have hf : ∀ S∈I, (∑ T∈Y.filter (fun D=>proj D=S),
      (3 + (if V⊆T then 3 else 0) : ℕ)) ≤
      ∑ T∈Y.filter (fun D=>proj D=S),(T∩V).card := by
    intro S hS
    obtain ⟨X,hX,rfl⟩ := Finset.mem_image.mp hS
    apply six_fibre_v50 hv h19 h0 htop hsub hr _ (hcap X hX)
    intro T ht B hb
    obtain ⟨hy,he⟩ := Finset.mem_filter.mp ht
    obtain ⟨hmem,heq⟩ := hjoin T hy B hb
    exact Finset.mem_filter.mpr ⟨hmem,heq.trans he⟩
  have hall := Finset.sum_le_sum hf
  rw [Finset.sum_fiberwise_of_maps_to hproj,Finset.sum_fiberwise_of_maps_to hproj,
      Finset.sum_add_distrib,←Finset.sum_filter,
      Finset.sum_const_nat (m:=3) (fun _ _=>rfl),
      Finset.sum_const_nat (m:=3) (fun _ _=>rfl)] at hall
  omega
#print axioms six_balance_v50
end Frankl78
