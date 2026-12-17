import Certificate
namespace H17Proof
abbrev Profile := List (ℤ × ℕ)
def Present (A : Finset ℕ) (u : ℤ) (p : Profile) : Prop :=
  ∀ x ∈ p, x.2 ≤ (bucket A u x.1).card

def Solved (p : Profile) := ∀ A u, Present A u p → Goal A

lemma solveProfile {r : Vec} {e : Fin 6 → ℕ} (h : Sufficient r e)
    (p : Profile)
    (hp : ∀ i, p.any (fun x => decide (x.1 = r i ∧ e i < x.2)) = true) :
    Solved p := by
  intro A u ha
  apply h A u
  intro i
  obtain ⟨x,hx,ok⟩ := List.any_eq_true.mp (hp i)
  obtain ⟨eq,lt⟩ := of_decide_eq_true ok
  rw [← eq]
  exact lt_of_lt_of_le lt (ha x hx)

def AllSolved (ps : List Profile) := ∀ p ∈ ps, Solved p
lemma nilSolved : AllSolved [] := by simp [AllSolved]
lemma addSolved {p : Profile} {ps : List Profile} (h : Solved p) (hs : AllSolved ps) :
    AllSolved (p :: ps) := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact h
  exact hs q hq

lemma joinSolved {ps qs : List Profile} (h : AllSolved ps) (k : AllSolved qs) :
    AllSolved (ps ++ qs) := by
  intro p hp
  exact (List.mem_append.mp hp).elim (h p) (k p)
end H17Proof
