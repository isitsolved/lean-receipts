import Frankl78.TraceSixV50
namespace Frankl78
variable {α : Type*} [DecidableEq α]

theorem small_join_rank_seven_v50 {Z : Family α} {T V : Finset α}
    (h0 : ∅ ∈ Z) (hsub : ∀ B ∈ Z, B ⊆ V)
    (hr : ∀ B ∈ Z, B≠∅ → 3≤B.card) (hs : 22 ≤ Z.card)
    (hcap : (Z.image (fun B => B ∪ T)).card ≤ 6) :
    3 ≤ (T ∩ V).card :=
  small_join_rank_bound_v50 h0 hsub hr (t:=5) (by omega) hcap

theorem trace_join_capacity_seven_v50 {A Z : Family α} {J : Finset α} {Q : α → Finset α}
    (hU : UC A) (hQ : ∀ i∈J, Threshold A i (Q i))
    (hc : ∀ i∈J, freq (properUnselected A J Q) i ≤ 5)
    (hg : (fullTrace A J).card ≤ 6)
    (hz : ∀ B∈Z, B∈A ∧ ¬(B∩J).Nonempty)
    {T : Finset α} (ht : T∈A) (hne : (T∩J).Nonempty) :
    (Z.image (fun B => B ∪ T)).card ≤ 6 :=
  trace_join_capacity_bound_v50 hU hQ hc hg hz ht hne
end Frankl78
