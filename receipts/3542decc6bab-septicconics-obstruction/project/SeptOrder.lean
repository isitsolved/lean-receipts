import Std

/-! Arithmetic of the deck eigenspaces and the order-73 obstruction. -/
namespace SeptOrder
set_option autoImplicit false

theorem dimensions (a b c d e f : Nat)
    (total : a+b+c+d+e+f=24)
    (frob : a=b ∧ b=d ∧ c=f ∧ f=e)
    (dual : a=f ∧ b=e ∧ c=d) :
    a=4 ∧ b=4 ∧ c=4 ∧ d=4 ∧ e=4 ∧ f=4 := by omega

theorem orderArithmetic :
    7*21 = 2*73+1 ∧ 8^3%73=1 ∧ 2^9%73=1 ∧
    (8^3-1) % 73 = 0 ∧ (8-1)%3=1 ∧
    ((List.range 73).all fun d => d < 2 || 73%d != 0) = true := by decide +kernel

-- Record exponents of a fixed primitive 73rd root in a single spectrum.
theorem inversion (s : List Nat) (start : 1 ∈ s)
    (frob : ∀ i ∈ s, (8*i)%73 ∈ s)
    (dual : ∀ i ∈ s, (73-i)%73 ∈ s) :
    6 ≤ s.length := by
  have b : 8 ∈ s := frob 1 start
  have c : 64 ∈ s := frob 8 b
  have d : 72 ∈ s := dual 1 start
  have e : 65 ∈ s := dual 8 b
  have f : 9 ∈ s := dual 64 c
  have sub : [1,8,64,72,65,9] ⊆ s := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  have nd : [1,8,64,72,65,9].Nodup := by decide +kernel
  exact nd.length_le_of_subset sub

theorem rotation (s : List Nat) (start : 1 ∈ s)
    (square : ∀ i ∈ s, (2*i)%73 ∈ s) :
    9 ≤ s.length := by
  have b : 2 ∈ s := square 1 start
  have c : 4 ∈ s := square 2 b
  have d : 8 ∈ s := square 4 c
  have e : 16 ∈ s := square 8 d
  have f : 32 ∈ s := square 16 e
  have g : 64 ∈ s := square 32 f
  have h : 55 ∈ s := square 64 g
  have i : 37 ∈ s := square 55 h
  have sub : [1,2,4,8,16,32,64,55,37] ⊆ s := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  have nd : [1,2,4,8,16,32,64,55,37].Nodup := by decide +kernel
  exact nd.length_le_of_subset sub

theorem obstruction (s : List Nat) (size : s.length ≤ 4) (start : 1 ∈ s)
    (frob : ∀ i ∈ s, (8*i)%73 ∈ s)
    (symmetry : (∀ i ∈ s, (73-i)%73 ∈ s) ∨ (∀ i ∈ s, (2*i)%73 ∈ s)) :
    False := by
  rcases symmetry with h|h
  · have := inversion s start frob h
    omega
  · have := rotation s start h
    omega

#print axioms dimensions
#print axioms orderArithmetic
#print axioms inversion
#print axioms rotation
#print axioms obstruction
end SeptOrder
