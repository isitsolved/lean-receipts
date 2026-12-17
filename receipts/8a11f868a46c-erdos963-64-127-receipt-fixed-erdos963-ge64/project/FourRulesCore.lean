import FourShape
import LowProof
import TwoPairRule
open Finset
namespace H17Proof

abbrev FourNat := Fin 4 → ℕ

def shape4 (s m : FourNat) : Profile := List.ofFn (fun i => ((s i : ℤ),m i))

def Solves4 (s : FourNat) (rows : List FourNat) : Prop :=
  ∀ r ∈ rows, Solved (shape4 s r)

lemma solves4_nil (s : FourNat) : Solves4 s [] := by simp [Solves4]

lemma solves4_add {s r : FourNat} {rows : List FourNat}
    (head : Solved (shape4 s r)) (tail : Solves4 s rows) : Solves4 s (r::rows) := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl|hi
  · exact head
  · exact tail q hi

def count4 (a b c : Fin 8) : FourNat :=
  ![a.val+1,b.val+1,c.val+1,17-(a.val+1)-(b.val+1)-(c.val+1)]

def tested4 (rows : List FourNat) : Prop :=
  ∀ a b c : Fin 8,
    b.val ≤ a.val → c.val ≤ a.val → (count4 a b c) 3 ≤ a.val+1 →
    0 < (count4 a b c) 3 →
    rows.any (fun p => decide (∀ i, p i ≤ count4 a b c i)) = true

theorem fourCovered {s : FourNat} {rows : List FourNat}
    (hs : Solves4 s rows) (checked : tested4 rows) (m : FourNat)
    (tot : m 0 + m 1 + m 2 + m 3 = 17)
    (pos : ∀ i, 0 < m i) (max : ∀ i, m i ≤ m 0) (cap : m 0 ≤ 8) :
    Solved (shape4 s m) := by
  have p0 := pos 0
  have p1 := pos 1
  have p2 := pos 2
  have p3 := pos 3
  have m1 := max 1
  have m2 := max 2
  have m3 := max 3
  let a : Fin 8 := ⟨m 0 - 1,by omega⟩
  let b : Fin 8 := ⟨m 1 - 1,by omega⟩
  let c : Fin 8 := ⟨m 2 - 1,by omega⟩
  have eq : count4 a b c = m := by
    funext i
    fin_cases i
    · change m 0 - 1 + 1 = m 0; omega
    · change m 1 - 1 + 1 = m 1; omega
    · change m 2 - 1 + 1 = m 2; omega
    · change 17 - (m 0 - 1 + 1) - (m 1 - 1 + 1) - (m 2 - 1 + 1) = m 3
      omega
  have test := checked a b c (by dsimp [a,b]; omega) (by dsimp [a,c]; omega)
  rw [eq] at test
  obtain ⟨row,inRows,ok⟩ := List.any_eq_true.mp (test (by dsimp [a]; omega) p3)
  intro A u present
  apply hs row inRows A u
  intro x hx
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  exact (of_decide_eq_true ok i).trans (present _ (List.mem_ofFn.mpr ⟨i,rfl⟩))

end H17Proof
