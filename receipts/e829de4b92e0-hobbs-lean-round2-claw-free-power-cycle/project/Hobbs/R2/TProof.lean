import Hobbs.R2.TAffine

/-! Proof by exhaustive alternatives and positive linear combinations.
The checker obtains every row from the specified constraint functions. -/
namespace Hobbs.Expressions
open HobbsExact.Certificate
abbrev Clause := List Expr
abbrev Choices := List Clause

def Satisfied (x : Nat → Int) (c : Clause) := ∀ a ∈ c, a.eval x ≤ 0

def Covers (x : Nat → Int) (ds : Choices) := ∃ c ∈ ds, Satisfied x c

def encoded (n : Nat) (c : Clause) : Rows := c.map (Expr.row n)

theorem Satisfied.all {n x c} (bd : Bounded n x) (s : Satisfied x c) :
    All n x (encoded n c) := by
  intro r h
  obtain ⟨a,i,rfl⟩ := List.mem_map.mp h
  exact Expr.holds bd (s a i)

inductive Reason (α : Type) where
  | choice : α → Reason α
  | cut : Nat → Nat → Reason α

inductive Proof (α : Type) where
  | endAt : Comb → Proof α
  | fork : Reason α → Proof α → Proof α → Proof α

variable {α : Type}

def Reason.options (rule : α → Choices) : Reason α → Choices
  | .choice i => rule i
  | .cut i v => [[Expr.var i - Expr.num v],[Expr.num (v+1) - Expr.var i]]

theorem Reason.cover {rule : α → Choices} {x : Nat → Int}
    (all : ∀ i, Covers x (rule i)) (s : Reason α) : Covers x (s.options rule) := by
  cases s with
  | choice i => exact all i
  | cut i v =>
    by_cases h : x i ≤ v
    · refine ⟨_,List.mem_cons_self,?_⟩
      intro a ha
      rw [List.mem_singleton.mp ha]
      change x i + -(v : Int) ≤ 0
      omega
    · refine ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,?_⟩
      intro a ha
      rw [List.mem_singleton.mp ha]
      change ((v+1 : Nat) : Int) + -x i ≤ 0
      omega

def run (n : Nat) (rule : α → Choices) (rs : Rows) (pending : Choices) : Proof α → Bool
  | .endAt c => pending.isEmpty && clash (mix rs c)
  | .fork s p q =>
    let opts := if pending.isEmpty then s.options rule else pending
    match opts with
    | [] => true
    | a :: t =>
      run n rule (encoded n a ++ rs) [] p &&
        (t.isEmpty || run n rule rs t q)

theorem run_sound {n x} {rule : α → Choices} (bd : Bounded n x)
    (all : ∀ i, Covers x (rule i)) {rs : Rows} {pending : Choices}
    (holds : All n x rs) (extra : pending = [] ∨ Covers x pending)
    (p : Proof α) (ok : run n rule rs pending p = true) : False := by
  induction p generalizing rs pending with
  | endAt c =>
    rw [run,Bool.and_eq_true] at ok
    have emp := List.isEmpty_iff.mp ok.1
    exact clash_false (mix_ok holds c) ok.2
  | fork s p q left right =>
    have cover : Covers x (if pending.isEmpty then s.options rule else pending) := by
      split
      · exact s.cover all
      · rcases extra with rfl|e
        · contradiction
        · exact e
    rw [run] at ok
    cases e : (if pending.isEmpty then s.options rule else pending) with
    | nil =>
      rw [e] at cover
      obtain ⟨_,h,_⟩ := cover
      simp at h
    | cons a t =>
      rw [e] at cover ok
      change (_ && (t.isEmpty || run n rule rs t q)) = true at ok
      obtain ⟨l,r⟩ := Bool.and_eq_true _ _ |>.mp ok
      obtain ⟨b,hb,sat⟩ := cover
      rcases List.mem_cons.mp hb with eq|h
      · subst b
        exact left (append_ok (sat.all bd) holds) (.inl rfl) l
      · have notEmpty : t.isEmpty = false := by cases t <;> simp_all
        rw [notEmpty,Bool.false_or] at r
        exact right holds (.inr ⟨b,h,sat⟩) r

structure Test (α : Type) where
  dim : Nat
  base : Clause
  rule : α → Choices

def Test.Feasible (z : Test α) : Prop :=
  ∃ x, Bounded z.dim x ∧ Satisfied x z.base ∧ ∀ i, Covers x (z.rule i)

def Test.check (z : Test α) (p : Proof α) :=
  run z.dim z.rule (encoded z.dim z.base) [] p

theorem Test.impossible (z : Test α) (p : Proof α) (ok : z.check p = true) :
    ¬ z.Feasible := by
  rintro ⟨x,bd,init,cov⟩
  exact run_sound bd cov (init.all bd) (.inl rfl) p ok

#print axioms Hobbs.Expressions.Test.impossible
end Hobbs.Expressions
