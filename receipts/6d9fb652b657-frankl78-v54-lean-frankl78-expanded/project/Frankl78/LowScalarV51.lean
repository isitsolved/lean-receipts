import Frankl78.RichTracesV51
namespace Frankl78.Low51
variable {α : Type*} [DecidableEq α] {A : Family α} {J : Finset α} {Q : α → Finset α}
set_option maxHeartbeats 5000000

/-- Necessary numerical conditions on proper rows p, singleton labels s,
distinct outside traces m and traces of weighted rank at least four r. -/
def Scalar (j t p s m r : ℕ) : Prop :=
  s≤j ∧ 2*p+2*r≤j*t+s*t ∧ p+s.choose 2≤s*t+m*t ∧
  (s=2 → 1+2*m≤r+2) ∧ (s=3 → 3+3*m≤r) ∧ (s=4 → 6+6*m≤r) ∧
  (5≤s → s.choose 2+s.choose 3≤r)

theorem scalar (hu : UC A) (h0 : ∅∈A) (hQ : ∀ i∈J, Threshold A i (Q i))
    {t : ℕ} (hb : ∀ i∈J, freq (properUnselected A J Q) i ≤ t)
    (hp : 3*t < (properUnselected A J Q).card) :
    ∃ s m r, Scalar J.card t (properUnselected A J Q).card s m r := by
  let P := properUnselected A J Q
  let S := singles A J
  have hs : S ⊆ J := Finset.filter_subset _ _
  have hpair := pure_pairs hu h0 hQ hb hp
  refine ⟨S.card,(outside P J S).card,(rich P J S).card, Finset.card_le_card hs,
    weighted hb,outside_budget hs hb (fun _ h=>(Finset.mem_filter.mp h).2.1) hpair,?_,?_,?_,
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

theorem scalar_67 {j t p s m r : ℕ} (hc : Scalar j t p s m r)
    (ht : 4≤t) (data : (6≤j ∧ j+t≤16 ∧ 29+t≤p) ∨
      (5≤j ∧ j+t≤13 ∧ 21+t≤p) ∨ (5≤j ∧ j+t≤14 ∧ 22+t≤p)) : False := by
  obtain ⟨hs,hw,hp,h2,h3,h4,h5⟩ := hc
  have ht10 : t≤10 := by omega
  have hlarge : 5≤s → 15*s≤r+55 := by
    intro h
    have h12 : s≤12 := by omega
    have := h5 h
    interval_cases s <;> norm_num [Nat.choose] at this <;> omega
  by_cases hb : 5≤s
  · have := hlarge hb
    interval_cases t <;> omega
  have hsmall : s≤4 := by omega
  interval_cases s <;> norm_num [Nat.choose] at h2 h3 h4 hp <;>
    interval_cases t <;> omega

#print axioms scalar
#print axioms scalar_67
end Frankl78.Low51
