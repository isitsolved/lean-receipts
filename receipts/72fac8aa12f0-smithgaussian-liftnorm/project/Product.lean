import Smith
set_option autoImplicit false
namespace Smith
universe u
variable {C : Nat → Type u} [∀ i, Zero (C i)] [∀ i, Add (C i)] (b : Data C)

structure Operator where
  act : ∀ i, C i → C i
  dact : ∀ i x, b.d i (act (i+1) x) = act i (b.d i x)
  Nact : ∀ i x, b.N i (act i x) = act i (b.N i x)
  zero : ∀ i, act i 0 = 0

def run (i : Nat) (x : C i) : List (Operator b) → C i
  | [] => x
  | a::l => run i (a.act i x) l

theorem runD (i : Nat) (x : C (i+1)) (l : List (Operator b)) :
    b.d i (run b (i+1) x l) = run b i (b.d i x) l := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih => simp only [run, ih, a.dact]

theorem runN (i : Nat) (x : C i) (l : List (Operator b)) :
    b.N i (run b i x l) = run b i (b.N i x) l := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih => simp only [run, ih, a.Nact]

def covers (i : Nat) : List (Operator b) → Prop
  | [] => ∀ x, b.Z i x → b.N i x = 0 → bounds b i x
  | a::l => (∀ x, b.Z i x → ∃ y, b.d i y = a.act i x) ∧ covers (i+1) l

theorem product (i : Nat) (l : List (Operator b)) (h : covers b i l)
    (x : C i) (hx : b.Z i x) (hn : b.N i x = 0) :
    bounds b i (run b i x l) := by
  induction l generalizing i with
  | nil => exact h x hx hn
  | cons a l ih =>
    rw [covers] at h
    obtain ⟨y,hy⟩ := h.1 x hx
    have hz : b.Z (i+1) (b.N (i+1) y) := by
      rw [b.cycle, b.dN, hy, a.Nact, hn, a.zero]
    have t := ih (i+1) h.2 _ hz (b.NN _ y)
    rw [← runN] at t
    obtain ⟨v,hv⟩ := liftNorm b _ _ t
    refine ⟨run b (i+1) y l + b.d (i+1) v, ?_, ?_⟩
    · rw [b.Nadd, hv, b.two]
    · rw [b.dadd, b.square, b.za, runD, hy, run]

theorem topLower (i : Nat)
    (kill : ∀ x, b.Z i x → ∃ y, b.d i y = x)
    (above : ∀ x, b.Z (i+1) x → b.N (i+1) x = 0 → bounds b (i+1) x) :
    ∀ x, b.Z i x → b.N i x = 0 → bounds b i x := by
  let idOp : Operator b := ⟨fun _ x => x, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
  exact product b i [idOp] (by rw [covers, covers]; exact ⟨kill,above⟩)

theorem gaussian (a₃ a₄ a₅ a₆ : Operator b)
    (h₃ : ∀ x, b.Z 3 x → ∃ y, b.d 3 y = a₃.act 3 x)
    (h₄ : ∀ x, b.Z 4 x → ∃ y, b.d 4 y = a₄.act 4 x)
    (h₅ : ∀ x, b.Z 5 x → ∃ y, b.d 5 y = a₅.act 5 x)
    (h₆ : ∀ x, b.Z 6 x → ∃ y, b.d 6 y = a₆.act 6 x)
    (hi : ∀ i, 7 ≤ i → i ≤ 9 → ∀ x, b.Z i x → ∃ y, b.d i y = x)
    (top : ∀ x, b.Z 10 x → b.N 10 x = 0 → bounds b 10 x)
    (x : C 3) (hz : b.Z 3 x) (hn : b.N 3 x = 0) :
    bounds b 3 (a₆.act 3 (a₅.act 3 (a₄.act 3 (a₃.act 3 x)))) := by
  have t₉ := topLower b 9 (hi 9 (by decide) (by decide)) top
  have t₈ := topLower b 8 (hi 8 (by decide) (by decide)) t₉
  have t₇ := topLower b 7 (hi 7 (by decide) (by decide)) t₈
  exact product b 3 [a₃,a₄,a₅,a₆] (by
    simp only [covers]
    exact ⟨h₃,h₄,h₅,h₆,t₇⟩) x hz hn

#print axioms runD
#print axioms runN
#print axioms product
#print axioms topLower
#print axioms gaussian
end Smith
