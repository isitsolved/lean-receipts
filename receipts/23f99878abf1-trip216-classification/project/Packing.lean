import Minimal
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace GF
def base : Int := 340282366920938463463374607431768211456
def Spells (s : S) (v : Int) := ∃ t : S, t 0 = v ∧ ∀ i, t i = s i + base * t (i+1)
theorem spellsAdd {f g : S} {x y : Int} (a : Spells f x) (b : Spells g y) :
    Spells (add f g) (x+y) := by
  obtain ⟨s,e,h⟩ := a
  obtain ⟨t,d,l⟩ := b
  refine ⟨add s t, by simp only [add,e,d],?_⟩
  intro i
  simp only [add,h i,l i,Int.mul_add]
  omega
theorem spellsSm {f : S} {x : Int} (a : Int) (h : Spells f x) : Spells (sm a f) (a*x) := by
  obtain ⟨s,e,h⟩ := h
  refine ⟨sm a s,by simp only [sm,e],?_⟩
  intro i; simp only [sm,h i];grind
theorem spellsZ {f : S} {v : Int} (h : Spells f v) : Spells (z f) (base*v) := by
  obtain ⟨s,e,h⟩ := h
  refine ⟨(fun i => match i with | 0 => base*v | k+1 => s k),rfl,?_⟩
  intro i; cases i with
  | zero => change base*v = 0 + base*s 0;rw [e,Int.zero_add]
  | succ k => exact h k
theorem spellsZero : Spells zero 0 := ⟨zero,rfl,fun _ => by simp [zero]⟩
theorem spellsOne : Spells one 1 := by
  refine ⟨one,rfl,?_⟩;intro i;cases i <;> simp [one]
def pack : P → Int
  | [] => 0
  | a::r => a+base*pack r
theorem spellsAct (p : P) {f : S} {v : Int} (h : Spells f v) :
    Spells (act p f) (pack p*v) := by
  induction p with
  | nil => rw [pack,Int.zero_mul]; exact spellsZero
  | cons a r ih =>
    rw [act,pack,Int.add_mul,Int.mul_assoc]
    exact spellsAdd (spellsSm a h) (spellsZ ih)
theorem spellsP (p : P) : Spells (cf p) (pack p) := by
  have t := spellsAct p spellsOne
  rwa [actOne,Int.mul_one] at t
theorem unique {f g : S} {v : Int} (h : Spells f v) (e : Spells g v)
    (b : ∀ i, (f i).natAbs + (g i).natAbs < base.natAbs) : f=g := by
  obtain ⟨s,hs,rs⟩ := h
  obtain ⟨t,ht,rt⟩ := e
  have aux (i : Nat) (a : s i = t i) : f i = g i ∧ s (i+1)=t (i+1) := by
    have d := b i
    rw [rs i,rt i] at a
    unfold base at a d
    omega
  have eq (i : Nat) : s i=t i := by
    induction i with
    | zero => rw [hs,ht]
    | succ i ih => exact (aux i ih).2
  exact funext fun i => (aux i (eq i)).1
def mass : P → Nat
 | [] => 0
 | a::p => a.natAbs + mass p
theorem massCf (p : P) (i : Nat) : (cf p i).natAbs ≤ mass p := by
  induction p generalizing i with
  | nil => exact Nat.le_refl _
  | cons a p ih =>
    cases i with
    | zero => exact Nat.le_add_right _ _
    | succ i => exact Nat.le_trans (ih i) (Nat.le_add_left _ _)
theorem boundAct (p q : P) (n : Nat) : (act p (cf q) n).natAbs ≤ mass p * mass q := by
  induction p generalizing n with
  | nil => simp [act,zero,mass]
  | cons a p ih =>
    rw [mass,Nat.add_mul]
    cases n with
    | zero =>
      rw [hd,Int.natAbs_mul]
      exact Nat.le_trans (Nat.mul_le_mul_left _ (massCf _ _)) (Nat.le_add_right _ _)
    | succ n =>
      rw [tl]
      apply Nat.le_trans (Int.natAbs_add_le _ _)
      rw [Int.natAbs_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (massCf _ _)) (ih n)
theorem packedEq (a b p q : P)
    (e : pack a * pack p = pack b * pack q)
    (bound : mass a * mass p + mass b * mass q < base.natAbs) :
    act a (cf p) = act b (cf q) := by
  have h := spellsAct a (spellsP p)
  rw [e] at h
  exact unique h (spellsAct b (spellsP q)) fun i =>
    Nat.lt_of_le_of_lt (Nat.add_le_add (boundAct _ _ i) (boundAct _ _ i)) bound
theorem packedBez (p q a b c : P)
    (e : pack a * pack p + pack b * pack q = 1+17*pack c)
    (bound : mass a * mass p + mass b * mass q + (1+17*mass c) < base.natAbs) :
    Bez p q a b c := by
  have h := spellsAdd (spellsAct a (spellsP p)) (spellsAct b (spellsP q))
  rw [e] at h
  apply unique h (spellsAdd spellsOne (spellsSm 17 (spellsP c)))
  intro i
  apply Nat.lt_of_le_of_lt _ bound
  unfold add sm
  apply Nat.add_le_add
  · exact Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add (boundAct _ _ _) (boundAct _ _ _))
  · apply Nat.le_trans (Int.natAbs_add_le _ _)
    rw [Int.natAbs_mul]
    exact Nat.add_le_add (by cases i <;> simp [one]) (Nat.mul_le_mul_left _ (massCf _ _))
#print axioms packedBez
end GF
