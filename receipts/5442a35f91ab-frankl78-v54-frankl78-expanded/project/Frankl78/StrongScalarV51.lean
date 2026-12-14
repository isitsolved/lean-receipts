import Frankl78.ExtraCoverV51
namespace Frankl78.Low51
variable {α : Type*} [DecidableEq α] {A : Family α} {J : Finset α} {Q : α → Finset α}
set_option maxHeartbeats 5000000

def StrongScalar (j t p s m r : ℕ) : Prop :=
  Scalar j t p s m r ∧
  (s=3 → 3+6*m≤r+3) ∧ (s=4 → 6+10*m≤r) ∧ (s=5 → 10+15*m≤r) ∧
  (s=3 → m=1 → p+4≤4*t) ∧ (s=5 → m=0 → p+11≤5*t) ∧
  ((s+5)*t < 2*p → ∃ c e, 2*p+2*(s.choose 2+s*c)+e ≤ j*t+s*t ∧
    p+s.choose 2 ≤ s*t+c*t+e)

theorem strong_scalar (hu : UC A) (h0 : ∅∈A) (hQ : ∀ i∈J, Threshold A i (Q i))
    {t : ℕ} (hb : ∀ i∈J, freq (properUnselected A J Q) i ≤ t)
    (hj : 4≤J.card) (hp : 3*t < (properUnselected A J Q).card) :
    ∃ s m r, StrongScalar J.card t (properUnselected A J Q).card s m r := by
  let P := properUnselected A J Q
  let S := singles A J
  have hs : S ⊆ J := Finset.filter_subset _ _
  have hpair := pure_pairs hu h0 hQ hb hp
  refine ⟨S.card,(outside P J S).card,(rich P J S).card, ?_,?_,?_,?_,
    bonus_three hu hQ hb hpair,bonus_five hu h0 hQ hb hpair,?_⟩
  · refine ⟨Finset.card_le_card hs, weighted hb,
      outside_budget hs hb (fun _ h=>(Finset.mem_filter.mp h).2.1) hpair,?_,?_,?_,
      fun h => rich_triple hu h0 hQ hpair h⟩
    · intro h
      unfold S at h
      have hh := rich_join hu h0 hQ hpair 1 (by decide) (by omega)
      dsimp only at hh
      rw [h] at hh
      norm_num [Nat.choose] at hh
      exact hh
    · intro h
      unfold S at h
      have hh := rich_join hu h0 hQ hpair 1 (by decide) (by omega)
      dsimp only at hh
      rw [h] at hh
      norm_num [Nat.choose] at hh
      exact hh
    · intro h
      unfold S at h
      have hh := rich_join hu h0 hQ hpair 2 (by decide) (by omega)
      dsimp only at hh
      rw [h] at hh
      norm_num [Nat.choose] at hh
      exact hh
  · intro h
    unfold S at h
    have hh := rich_double hu h0 hQ hpair (by omega)
    dsimp only at hh
    rw [h] at hh
    norm_num [Nat.choose] at hh
    exact hh
  · intro h
    unfold S at h
    have hh := rich_double hu h0 hQ hpair (by omega)
    dsimp only at hh
    rw [h] at hh
    norm_num [Nat.choose] at hh
    exact hh
  · intro h
    unfold S at h
    have hh := rich_double hu h0 hQ hpair (by omega)
    dsimp only at hh
    rw [h] at hh
    norm_num [Nat.choose] at hh
    exact hh
  · intro h
    obtain ⟨hw,he⟩ := light_budget hQ hb hu h0 hp
    have hh := light_join hQ hb hu h0 hp h hj
    exact ⟨_,_, (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hh) _ |>.trans
      (by exact le_rfl) |> fun f => (Nat.add_le_add_right f _).trans hw),he⟩

theorem scalar_69 {j t p s m r : ℕ} (hc : StrongScalar j t p s m r)
    (ht : 4≤t) (hj : 6≤j) (hjt : j+t≤17) (hpt : 30+t≤p) : False := by
  obtain ⟨⟨hs,hw,hp,h2,h3,h4,h5⟩,ha,hb,hc,hd,he,hl⟩ := hc
  have ht11 : t≤11 := by omega
  by_cases hsmall : s≤2
  · have hwide : (s+5)*t < 2*p := by
      have := Nat.mul_le_mul_right t (show s+5≤7 by omega)
      omega
    obtain ⟨c,e,hce,hce'⟩ := hl hwide
    interval_cases s <;> norm_num [Nat.choose] at hce hce' <;> interval_cases t <;> omega
  by_cases hlarge : 6≤s
  · have h13 : s≤13 := by omega
    have := h5 (by omega)
    have h15 : 15*s≤r+55 := by
      interval_cases s <;> norm_num [Nat.choose] at this <;> omega
    interval_cases t <;> omega
  have hs' : 3≤s := by omega
  have hs'' : s≤5 := by omega
  interval_cases s <;> norm_num [Nat.choose] at hp ha hb hc hd he h5 <;>
    interval_cases t <;> omega

#print axioms strong_scalar
#print axioms scalar_69
end Frankl78.Low51
