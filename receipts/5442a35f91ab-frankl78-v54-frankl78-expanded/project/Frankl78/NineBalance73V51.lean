import Frankl78.NineBonus73V51
import Frankl78.EightZeroV51
namespace Frankl78.Nine51
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 3000000

theorem z8 (R : Root F) {Z : Family α} {M : Finset α}
    (hz : Z ⊆ F) (hu : UC Z) (h0 : ∅∈Z) (hm : M∈Z)
    (h8 : M.card=8) (hl : 37≤Z.card) : 4*Z.card ≤ crownRankSum Z+4 := by
  have hr : ∀ A∈Z,A≠∅ → 3≤A.card := fun _ h=>root_nonempty_rank_three R (hz h)
  obtain ⟨hs,_,hi,_,_,_⟩ := high_counts_v51 h0 hr
  have ht := Rank50.tail_pair R hz hu hm (by omega)
  have hq := eight_quad_square_v51 hu hm h8
  have ha := integer_tangent_v49 (crownTriplesV22 Z).card 10
  have hb := integer_tangent_v49 (Z.filter (fun A=>A.card=4)).card 17
  omega

theorem balance {Y Z : Family α} {M J : Finset α} {b g : ℕ} (hm : M.card=9)
    (h0 : ∅∈Z) (htop : M∈Z) (hsub : ∀ B∈Z,B⊆M)
    (hr : ∀ B∈Z,B≠∅ → 3≤B.card)
    (hjoin : ∀ T∈Y,∀ B∈Z,B∪T∈Y ∧ (B∪T)∩J=T∩J)
    (havoid : ∀ x∈M, ∃ B∈Z, x∉B ∧ 5≤B.card ∧ (37≤Z.card → 6≤B.card))
    (hcap : ∀ T∈Y,(Y.filter (fun D=>D∩J=T∩J)).card≤g)
    (hg : (Y.filter (fun T=>T∩J=J)).card=g)
    (hg5 : 5≤g) (hg7 : g≤7) (hb : b≤2) (hz : 30≤Z.card)
    (hz' : 4*g+4*b+2≤Z.card) (hgZ : 4*g+3≤Z.card)
    (hd : (∑ B∈Z,(B.card-5))≤10 ∨ b=0)
    (_hi : 2≤(Y.image (fun T=>T∩J)).card)
    (h2 : (Y.image (fun T=>T∩J)).card=2 → Y.card=10 ∧ g=5 ∧ 37≤Z.card) :
    4*Y.card+5*(Y.image (fun T=>T∩J)).card+
      (if (Y.image (fun T=>T∩J)).card=2 then 6 else b) ≤ ∑ T∈Y,(T∩M).card := by
  let proj := fun T : Finset α => T ∩ J
  let I := Y.image proj
  let W := fun S : Finset α => Y.filter (fun T=>proj T=S)
  have hs : J∈I := by
    obtain ⟨T,hT⟩ := Finset.card_pos.mp (show 0<(Y.filter (fun T=>T∩J=J)).card by omega)
    exact Finset.mem_image.mpr ⟨T,Finset.mem_filter.mp hT⟩
  have hproj : ∀ T∈Y, proj T∈I := fun _ h=>Finset.mem_image_of_mem _ h
  have hw : ∀ S∈I,(W S).card ≤ g := by
    intro S hS
    obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp hS
    exact hcap T hT
  let v := fun S : Finset α=>if I.card=2 then 3 else if J=S then b else 0
  have hf : ∀ S∈I, (∑ _T∈W S, (4:ℕ)) + 5 + v S ≤ ∑ T∈W S,(T∩M).card := by
    intro S hS
    have hne : (W S).Nonempty := by
      obtain ⟨X,hX,rfl⟩ := Finset.mem_image.mp hS
      exact ⟨X,Finset.mem_filter.mpr ⟨hX,rfl⟩⟩
    have hjoin' : ∀ T∈W S,∀ B∈Z,B∪T∈W S := by
      intro T ht B hb
      obtain ⟨hy,he⟩ := Finset.mem_filter.mp ht
      obtain ⟨hmem,heq⟩ := hjoin T hy B hb
      exact Finset.mem_filter.mpr ⟨hmem,heq.trans he⟩
    have hle := hw S hS
    rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm]
    by_cases hI : I.card=2
    · obtain ⟨hY,hg5',hz37⟩ := h2 hI
      have h5 : 5≤(W S).card := by
        have hcard : Y.card=∑ U∈I,(W U).card := Finset.card_eq_sum_card_fiberwise hproj
        have hc := Finset.card_erase_add_one hS
        have hsum := Finset.sum_erase_add I (fun U=>(W U).card) hS
        dsimp only at hsum
        have hle : (∑ U∈I.erase S,(W U).card) ≤ ∑ _U∈I.erase S,(5:ℕ) :=
          Finset.sum_le_sum (fun U hU=>(hw U (Finset.mem_erase.mp hU).2).trans hg5'.le)
        rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at hle
        omega
      unfold v
      rw [if_pos hI]
      exact bonus hm h5 (by omega) h0 htop hsub hr hjoin' havoid (by omega) (by omega)
        hz (by omega) (Or.inr (by omega))
    unfold v
    rw [if_neg hI]
    by_cases hJ : J=S
    · subst S
      rw [if_pos rfl]
      have he : (W J).card=g := hg
      exact bonus hm (by omega) (by omega) h0 htop hsub hr hjoin' havoid (by omega) (by omega)
        hz (by omega) (by omega)
    rw [if_neg hJ]
    have h := Eight51.improved_fibre (Y:=W S) (Z:=Z) (by omega : 6≤M.card) (e:=4) (by decide)
      (by omega) (by omega) (by omega) h0 htop hsub hr hjoin' hne
    omega
  have hsumY := Finset.sum_le_sum hf
  unfold W at hsumY
  simp only [Finset.sum_add_distrib,Finset.sum_fiberwise_of_maps_to hproj] at hsumY
  simp only [
    Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at hsumY
  change 4*Y.card+5*I.card+(if I.card=2 then 6 else b)≤_
  by_cases hI : I.card=2
  · simp only [v,if_pos hI,Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at hsumY
    rw [if_pos hI]
    omega
  simp only [v,if_neg hI,Finset.sum_ite_eq,if_pos hs] at hsumY
  rw [if_neg hI]
  omega

#print axioms balance
end Frankl78.Nine51
