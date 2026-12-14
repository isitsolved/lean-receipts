import Frankl78.WideScalarV51
import Frankl78.CoverFourV51
namespace Frankl78.Low51
variable {α : Type*} [DecidableEq α] {A : Family α} {J : Finset α} {Q : α → Finset α}
set_option maxHeartbeats 2500000

theorem sharp77 {t : ℕ} (hQ : ∀ i∈J, Threshold A i (Q i))
    (hinj : ∀ i∈J, ∀ q∈J, Q i=Q q → i=q)
    (hb : ∀ i∈J, freq (properUnselected A J Q) i≤t) (hu : UC A) (h0 : ∅∈A)
    (hpair : ∀ y∈J,5≤(physicalSources A y).card)
    (hj : 3≤J.card) (hjt : J.card+t≤16) (ht : t≤12) :
    let p := (properUnselected A J Q).card
    let s := (singles A J).card
    p≤3*t ∨ (J.card=4 ∧ p+6≤4*t ∧ 4≤s) ∨ (5≤J.card ∧ 10≤t ∧ p≤3*t+1) := by
  intro p s
  by_cases h : p≤3*t
  · exact Or.inl h
  right
  have hj4 : 4≤J.card := by
    have hp := source_unselected_count_v23 hb
    change p≤_ at hp
    by_contra! h'
    rw [show J.card=3 by omega] at hp
    omega
  by_cases he : J.card=4
  · obtain ⟨m,r,hc⟩ := scalar_with_s hu h0 hQ hb (show 3*t<p by omega)
    change Scalar J.card t p s m r at hc
    obtain ⟨hs,hw,hp,h2,h3,h4,_⟩ := hc
    rw [he] at hw
    have hs4 : 4≤s := by
      by_contra! hlt
      have hm : 3=s → 1≤m := by
        intro heq
        by_contra! h'
        rw [←heq,show m=0 by omega,zero_mul] at hp
        omega
      interval_cases s <;> norm_num [Nat.choose] at hw hp h2 h3 hm <;> omega
    have he4 : s=4 := by omega
    rw [he4] at hw
    exact Or.inl ⟨he,by have := h4 he4;omega,hs4⟩
  right
  have hc := cover_bound hQ hinj hb hu h0 hpair (by omega)
  dsimp only at hc
  unfold p at *
  rcases hc with h'|h'|⟨m,hm,hm',hm''⟩
  · omega
  · omega
  have hm15 : m≤16 := by omega
  interval_cases m <;> norm_num [Nat.choose] at hm'' <;> omega

#print axioms sharp77
end Frankl78.Low51
