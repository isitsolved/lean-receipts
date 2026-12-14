import Frankl78.LoneTraceV51
namespace Frankl78.Low51
variable {α : Type*} [DecidableEq α] {A : Family α} {J : Finset α} {Q : α → Finset α}
set_option maxHeartbeats 8000000

theorem core_arith {j t p s m r b : ℕ}
    (ht : 4≤t) (d : (6≤j ∧ j+t≤18 ∧ 31+t≤p) ∨ (5≤j ∧ j+t≤15 ∧ 23+t≤p))
    (hs : s≤j) (hw : 2*p+2*r+2*b ≤ (j+s)*t)
    (hp : p+s.choose 2 ≤ s*t+m*t)
    (h2 : s=2 → 1+2*m≤r+2)
    (h3 : s=3 → 3+6*m≤r+3 ∧ 3*m≤b+3 ∧ (m=1 → p+6≤4*t ∧ (j=5 → p+8≤4*t)))
    (h4 : s=4 → 6+10*m≤r ∧ 6*m≤b)
    (h5 : 5≤s → s.choose 2 + s.choose 3≤r ∧ s.choose 3≤b)
    (hphy : ∀ l : ℕ, 3≤l → l+1≤j → j≤3*(l-2)+s → (l+s+2)*t < 2*p →
      4*(j-s)+6*p ≤ 3*((j+s)*t))
    (hp2 : s=2 → 7*t<2*p → ∃ c e, 2*p+2*(1+2*c)+e≤j*t+2*t ∧ p+1≤2*t+c*t+e ∧
      (2≤c → 1≤e) ∧ (8*t<2*p+6 → 2*p+2+8*c+e≤(j+2)*t)) :
    j=5 ∧ s=4 ∧ m=0 ∧ t=10 ∧ p≤34 := by
  have ht12 : t≤12 := by omega
  have hj14 : j≤14 := by omega
  by_cases hs5 : 5≤s
  · have h14 : s≤14 := by omega
    clear hp2 hphy h2 h3 h4
    obtain ⟨h1,h2⟩ := h5 hs5
    have he : 15*s≤r+b+45 := by
      interval_cases s <;> norm_num [Nat.choose] at h1 h2 <;> omega
    interval_cases t <;> omega
  by_cases hs3 : 3≤s
  · have hle : s≤4 := by omega
    clear hp2 hphy h2 h5
    interval_cases s <;> norm_num [Nat.choose] at hp h3 h4 <;> interval_cases t <;> omega
  by_cases hs2 : s=2
  · subst s
    have hwide : 7*t<2*p := by
      clear hp2 hphy
      norm_num [Nat.choose] at h2 hp
      interval_cases t <;> omega
    obtain ⟨c,e,h1,h2,h3,h4⟩ := hp2 rfl hwide
    clear hp2 hphy
    interval_cases t <;> omega
  clear hp2 h2 h3 h4 h5
  have hle : s≤1 := by omega
  have hphy4 := hphy 4 (by decide)
  clear hp
  have hphy5 := hphy 5 (by decide)
  have hphy6 := hphy 6 (by decide)
  interval_cases s <;> interval_cases t <;> omega

theorem core (hQ : ∀ i∈J, Threshold A i (Q i)) {t : ℕ}
    (hb : ∀ i∈J, freq (properUnselected A J Q) i ≤ t)
    (hu : UC A) (h0 : ∅∈A) (hpairs : ∀ i∈J, 5≤(physicalSources A i).card)
    (ht : 4≤t) (hd : (6≤J.card ∧ J.card+t≤18 ∧ 31+t≤(properUnselected A J Q).card) ∨
      (5≤J.card ∧ J.card+t≤15 ∧ 23+t≤(properUnselected A J Q).card)) :
    let P := properUnselected A J Q
    let S := singles A J
    J.card=5 ∧ S.card=4 ∧ (outside P J S).card=0 ∧ t=10 ∧ P.card≤34 := by
  intro P S
  have hp : 3*t<(properUnselected A J Q).card := by omega
  have hpair := pure_pairs hu h0 hQ hb hp
  have hs : S⊆J := Finset.filter_subset _ _
  have hw := bonus_budget hb
  have hout := outside_budget hs hb (fun _ h=>(Finset.mem_filter.mp h).2.1) hpair
  apply core_arith ht hd (Finset.card_le_card hs) hw hout
  · intro he
    unfold S at he
    have h1 := rich_join hu h0 hQ hpair 1 (by decide) (by omega)
    dsimp only at h1
    rw [he] at h1
    norm_num [Nat.choose] at h1
    exact h1
  · intro he
    unfold S at he
    have h1 := rich_double hu h0 hQ hpair (by omega)
    have h2 := bonus_double hu h0 hQ (by omega)
    dsimp only at h1 h2
    rw [he] at h1 h2
    norm_num [Nat.choose] at h1 h2
    exact ⟨h1,h2,lone hu hQ hb hpair hpairs he⟩
  · intro he
    unfold S at he
    have h1 := rich_double hu h0 hQ hpair (by omega)
    have h2 := bonus_double hu h0 hQ (by omega)
    dsimp only at h1 h2
    rw [he] at h1 h2
    norm_num [Nat.choose] at h1 h2
    exact ⟨h1,h2⟩
  · intro he
    exact ⟨rich_triple hu h0 hQ hpair he,bonus_triple hu h0 hQ he⟩
  · exact fun _ hl hj hn hh => physical_budget hQ hb hpairs hl hj hn hh
  · intro he hh
    obtain ⟨hw',he'⟩ := light_budget hQ hb hu h0 hp
    have hi := light_join hQ hb hu h0 hp (by rw [he];exact hh) (by omega)
    dsimp only at hi
    change (singles A J).card=2 at he
    rw [he] at hi he' hw'
    norm_num [Nat.choose] at hi he'
    refine ⟨(light P J S).card,(heavy P J S).card,?_,he',
      two_light_heavy hu hQ (by omega),?_⟩
    · unfold S P
      omega
    intro hh'
    have h := light_square hQ hb hu h0 (by omega) he hh hh'
    dsimp only at h
    rw [he] at h
    exact h
end Frankl78.Low51
