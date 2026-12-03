import QuarticDigits
import QuarticClosure
import QuarticBase

namespace QuarticGreedy

theorem core_representable (m : ℕ) (lo : 500000 ≤ m) (hc : Core m) : Rep m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h : m < 10000000
    · exact base_core m lo h hc
    · obtain ⟨s,q,hs,hq,hm,hc',he⟩ := digit_reduce m (by omega) (Or.inl hc)
      rw [he]
      exact rep_digit hs (ih q hm hq hc')

private theorem odd_criterion (x : ℕ) (ho : x%2=1) : SmallRep x ↔ x ∉ seeds := by
  by_cases hi : x^4 < 10000000
  · exact base_odd x ho hi
  · have hx : 27 < x := by
      by_contra! h
      have hh := Nat.pow_le_pow_left h 4
      norm_num at hh
      omega
    have hns : x ∉ seeds := by
      have bound : ∀ v ∈ seeds, v ≤ 27 := by decide
      exact fun h => (not_le_of_gt hx) (bound _ h)
    obtain ⟨s,q,hs,hlo,_,hc,he⟩ := digit_reduce (x^4) (by omega)
      (Or.inr ((pow_four_mod x).trans ho))
    have rep : Rep (x^4) := he ▸ rep_digit hs (core_representable q hlo hc)
    exact ⟨fun _ => hns,fun _ => small_of_rep_of_not_root rep (fun h => hns (root_odd_seed h ho))⟩

/-- The proposed doubling families are precisely the integers excluded from sums of strictly
smaller members' fourth powers. -/
theorem root_criterion (x : ℕ) (hx : 0 < x) : Root x ↔ ¬ SmallRep x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases ho : x%2=1
    · rw [odd_criterion _ ho,not_not]
      exact ⟨fun h => root_odd_seed h ho,seed_root⟩
    · have he : 2*(x/2)=x := by omega
      have hh := ih (x/2) (by omega) (by omega)
      have final := (show Root (2*(x/2)) ↔ Root (x/2) from ⟨halve_root,double_root⟩).trans
        (hh.trans (not_congr (small_double (x/2))).symm)
      rw [he] at final
      exact final

#print axioms root_criterion
end QuarticGreedy
