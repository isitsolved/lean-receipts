import SmallOptimality

/-!
The corrected minimum in both domains of Prizmic's Conjecture 35.

Pattern entries give L, M, H, a, b in that order, with M = 0
designating the standard construction. In exceptional cases the
first three numbers are the class sizes and the last two give the
numbers of mixed edges of degrees (R-1,R) and (R,R+1). The condition
spans R E = 0 in Profile forbids any edge joining the two extremes.
Consequently these two edge counts are exactly the two threshold cuts.
-/

noncomputable section
namespace Prizmic
open Small

structure Pattern where
  L : ℕ
  M : ℕ
  H : ℕ
  a : ℕ
  b : ℕ

def pattern (n m R : ℕ) : Pattern :=
  if R=6 ∧ ((n=20 ∧ m=62) ∨ (n=22 ∧ m=69)) then ⟨5,6,n-11,5,1⟩
  else if R=6 ∧ ((n=22 ∧ m=65) ∨ (n=24 ∧ m=70)) then ⟨n-13,6,7,1,7⟩
  else if R=8 ∧ ((n=26 ∧ m=105) ∨ (n=28 ∧ m=114) ∨ (n=30 ∧ m=123) ∨
      (n=32 ∧ m=132) ∨ (n=30 ∧ m=119) ∨ (n=32 ∧ m=126) ∨ (n=34 ∧ m=133)) then
    ⟨(9*n-2*m-8)/2,8,(2*m-7*n-8)/2,2,6⟩
  else ⟨0,0,0,0,0⟩

def corrected (n m R : ℕ) : Spec :=
  let p := pattern n m R
  ⟨R,n,m,p.L,p.M,p.H,p.a,p.b⟩

theorem table_match {s : Spec} (h : s ∈ table) : corrected s.n s.m s.R=s := by
  simp only [table,List.mem_cons,List.not_mem_nil] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|h <;> first | contradiction | rfl

theorem standard_when_large (n m R : ℕ) (hr : 10 ≤ R) :
    (corrected n m R).M=0 := by
  have h₆ : R ≠ 6 := by omega
  have h₈ : R ≠ 8 := by omega
  simp [corrected,pattern,h₆,h₈]

theorem small_member {n m r s R : ℕ}
    (h : (EvenRange n m r s ∧ R=r) ∨ (OddRange n m r s ∧ R=r+1))
    (hr : R < 10) : corrected n m R ∈ table := by
  obtain ⟨t,ht,hr,hn,hm⟩ := covered h hr
  rw [← hn,← hm,← hr,table_match ht]
  exact ht

/-- For every parameter of either original domain, the formula gives
the attained minimum and exactly characterizes every graph attaining it. -/
theorem complete_minimum {n m r s R : ℕ}
    (h : (EvenRange n m r s ∧ R=r) ∨ (OddRange n m r s ∧ R=r+1)) :
    IsMinimum n m (corrected n m R).value ∧
    ∀ E, Valid n m E → (dso E = (corrected n m R).value ↔ (corrected n m R).wins E) := by
  by_cases hR : R < 10
  · exact small_optimality (small_member h hR) h
  have hr : 10 ≤ R := by omega
  have hm := standard_when_large n m R hr
  unfold Spec.value Spec.wins
  rw [if_pos hm]
  refine ⟨large_minimum h hr,?_⟩
  intro E hv
  rw [if_pos hm]
  exact (large_optimality h hr hv).2

/-- The originally predicted value is the minimum if and only if
the parameter triple is outside the eleven displayed exceptions. -/
theorem prediction_exact {n m r s R : ℕ}
    (h : (EvenRange n m r s ∧ R=r) ∨ (OddRange n m r s ∧ R=r+1)) :
    IsMinimum n m (predicted m R) ↔ (pattern n m R).M=0 := by
  constructor
  · intro hp
    by_contra hn
    have hne : (corrected n m R).M ≠ 0 := hn
    have hr : R < 10 := by
      by_contra! hr
      exact hne (standard_when_large n m R hr)
    have hl : (corrected n m R).value < predicted m R := value_strict (small_member h hr) hne
    obtain ⟨E,hv,he⟩ := (complete_minimum h).1.2
    exact hl.not_ge ((hp.1 E hv).trans he.le)
  · intro hm
    have hzero : (corrected n m R).M=0 := hm
    have hm' := (complete_minimum h).1
    rw [Spec.value,if_pos hzero] at hm'
    exact hm'

end Prizmic
end

#print axioms Prizmic.complete_minimum
#print axioms Prizmic.prediction_exact

