import Nar
import Fib
import PadA
import PadB
import PadC
import PadD
import A485
import A487
import A489
import A486
import A488
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
namespace Trip
inductive Family | Nar | Pad | Fib | A485 | A486 | A487 | A488 | A489 deriving DecidableEq
def law : Family → (Nat → Nat) → Prop
 | .Nar, m => ∀ n, 3 ≤ n → m n = m (n-1) + m (n-3)
 | .Pad, m => ∀ n, 3 ≤ n → m n = m (n-2) + m (n-3)
 | .Fib, m => ∀ i, m (i+2) = m (i+1) + m i
 | .A485, m => ∀ n, 6 ≤ n → m n + m (n-6) = 2*m (n-2) + m (n-4)
 | .A486, m => ∀ n, 24 ≤ n →
      A486.sumTerms (fun i => (m (n+14*A486.degree n*i) : Int))
        (A486.coefficients (A486.degree n)) 0 = 0
 | .A487, m => ∀ n, 10 ≤ n → m n = 2*m (n-3) + 2*m (n-6) + m (n-9)
 | .A488, m => ∀ n, 56 ≤ n → m n + 15*m (n-16) + 4*m (n-36) =
      4*m (n-4) + 15*m (n-24) + m (n-40)
 | .A489, m => ∀ n, 14 ≤ n → m n = 2*m (n-3) + m (n-6) + m (n-9)

def table : List (Rule × Family) := [
  ((.p13, .e), .A485),
  ((.p123, .p12), .A485),
  ((.p13, .p12), .Nar),
  ((.p13, .p23), .A486),
  ((.p23, .p12), .A486),
  ((.p13, .p132), .A487),
  ((.p132, .p12), .A487),
  ((.p23, .e), .A488),
  ((.p123, .p23), .A488),
  ((.p23, .p23), .Pad),
  ((.p23, .p132), .Pad),
  ((.p132, .p23), .Pad),
  ((.p132, .p132), .Pad),
  ((.p123, .e), .Fib),
  ((.p123, .p132), .A489),
  ((.p132, .e), .A489)]
theorem table_law (F : Rule) (g : Family) (h : (F,g) ∈ table) : law g (M F) := by
  simp only [table,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact A485.recTail
  · rw [← mirror485]
    exact A485.recTail
  · exact Nar.recTail
  · exact A486.linear24
  · rw [← mirror486]
    exact A486.linear24
  · exact A487.recTail
  · rw [← mirror487]
    exact A487.recTail
  · exact A488.recTail
  · rw [← mirror488]
    exact A488.recTail
  · exact PadA.recTail
  · exact PadB.recTail
  · exact PadC.recTail
  · exact PadD.recTail
  · exact Fib.fibonacci
  · exact A489.recTail
  · rw [← mirror489]
    exact A489.recTail

def perms : List Perm := [.e,.p12,.p13,.p23,.p123,.p132]
-- Composition in row-vector order.
def compose : Perm → Perm → Perm
 | .e, .e => .e
 | .e, .p12 => .p12
 | .e, .p13 => .p13
 | .e, .p23 => .p23
 | .e, .p123 => .p123
 | .e, .p132 => .p132
 | .p12, .e => .p12
 | .p12, .p12 => .e
 | .p12, .p13 => .p123
 | .p12, .p23 => .p132
 | .p12, .p123 => .p13
 | .p12, .p132 => .p23
 | .p13, .e => .p13
 | .p13, .p12 => .p132
 | .p13, .p13 => .e
 | .p13, .p23 => .p123
 | .p13, .p123 => .p23
 | .p13, .p132 => .p12
 | .p23, .e => .p23
 | .p23, .p12 => .p123
 | .p23, .p13 => .p132
 | .p23, .p23 => .e
 | .p23, .p123 => .p12
 | .p23, .p132 => .p13
 | .p123, .e => .p123
 | .p123, .p12 => .p23
 | .p123, .p13 => .p12
 | .p123, .p23 => .p13
 | .p123, .p123 => .p132
 | .p123, .p132 => .e
 | .p132, .e => .p132
 | .p132, .p12 => .p13
 | .p132, .p13 => .p23
 | .p132, .p23 => .p12
 | .p132, .p123 => .e
 | .p132, .p132 => .p123
theorem compose_ok (p q : Perm) (x : V) :
    turn (compose p q) x = turn q (turn p x) := by cases p <;> cases q <;> rfl
abbrev Triple := Perm × Rule
def translate (p : Perm) (F : Rule) : Triple :=
  (p,compose F.1 (inv p),compose F.2 (inv p))
def actual (t : Triple) (b : Bool) (x : V) := step t.2 b (turn t.1 x)
theorem matchesFull (p : Perm) (F : Rule) : actual (translate p F) = fullStep p F := by
  funext b x
  cases b
  · exact compose_ok F.1 (inv p) ((turn p x).2.1,(turn p x).2.2,(turn p x).1+(turn p x).2.2)
  · exact compose_ok F.2 (inv p) ((turn p x).1,(turn p x).2.1,(turn p x).1+(turn p x).2.2)
def cases96 : List (Triple × Family) :=
  table.flatMap fun r => perms.map fun p => (translate p r.1,r.2)
theorem count96 : cases96.length = 96 ∧ (cases96.map Prod.fst).Nodup := by decide +kernel
def rowProperty (t : Triple) (m : Nat → Nat) :=
  ∀ n u, m n ≤ u ↔ ∀ w : List Bool, w.length = n → peak (walk (actual t) w) ≤ u
theorem classification96 (t : Triple) (g : Family) (h : (t,g) ∈ cases96) :
    ∃ m : Nat → Nat, rowProperty t m ∧ law g m := by
  obtain ⟨⟨F,z⟩,hf,ht⟩ := List.mem_flatMap.mp h
  obtain ⟨p,_,e⟩ := List.mem_map.mp ht
  change (translate p F,z) = (t,g) at e
  cases e
  exact ⟨M F,fun n u => by rw [matchesFull]; exact full_max p F n u, table_law F _ hf⟩
def representative : Family → Rule
  | .Nar => Nar.f
  | .Fib => Fib.f
  | .Pad => PadA.f
  | .A485 => A485.f
  | .A486 => A486.f
  | .A487 => A487.f
  | .A488 => A488.f
  | .A489 => A489.f
def initial : Family → List Nat
  | .Nar => [1,2,3,4,6,9,13,19]
  | .Fib => [1,2,3,5,8,13,21,34]
  | .Pad => [1,2,2,3,4,5,7,9]
  | .A485 => [1,2,3,5,7,11,16,25]
  | .A486 => [1,2,3,4,6,8,11,16]
  | .A487 => [1,2,3,4,6,8,11,17]
  | .A488 => [1,2,3,4,5,8,11,15]
  | .A489 => [1,2,3,4,5,7,10,13]
theorem initial_ok (g : Family) : (List.range 8).map (M (representative g)) = initial g := by
  cases g <;> decide +kernel
theorem distinct (g h : Family) : M (representative g) = M (representative h) ↔ g = h := by
  constructor
  · intro e
    have d : initial g = initial h := by rw [← initial_ok,← initial_ok,e]
    cases g <;> cases h <;> trivial
  · rintro rfl; rfl
theorem same_pad {m t : Nat → Nat} (a : law .Pad m) (b : law .Pad t)
    (e : m 0 = t 0) (f : m 1 = t 1) (g : m 2 = t 2) : m = t := by
  funext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : 3 ≤ n
    · rw [a n h,b n h,ih (n-2) (by omega),ih (n-3) (by omega)]
    rcases (show n=0 ∨ n=1 ∨ n=2 by omega) with rfl|rfl|rfl
    · exact e
    · exact f
    · exact g
theorem same (F : Rule) (g : Family) (h : (F,g) ∈ table) : M F = M (representative g) := by
  simp only [table,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  · exact mirror485.symm
  · rfl
  · rfl
  · exact mirror486.symm
  · rfl
  · exact mirror487.symm
  · rfl
  · exact mirror488.symm
  · rfl
  · exact same_pad PadB.recTail PadA.recTail (by rfl) (by rfl) (by rfl)
  · exact same_pad PadC.recTail PadA.recTail (by rfl) (by rfl) (by rfl)
  · exact same_pad PadD.recTail PadA.recTail (by rfl) (by rfl) (by rfl)
  · rfl
  · rfl
  · exact mirror489.symm
theorem allMaxima (t : Triple) (g : Family) (h : (t,g) ∈ cases96) :
    rowProperty t (M (representative g)) ∧ law g (M (representative g)) := by
  obtain ⟨⟨F,z⟩,hf,ht⟩ := List.mem_flatMap.mp h
  obtain ⟨p,_,e⟩ := List.mem_map.mp ht
  change (translate p F,z) = (t,g) at e
  cases e
  rw [← same F g hf]
  exact ⟨fun n u => by rw [matchesFull]; exact full_max p F n u,table_law F _ hf⟩
#print axioms distinct
#print axioms allMaxima
theorem exception10 : M A489.f 10 ≠ 2*M A489.f 7 + M A489.f 4 + M A489.f 1 := by
  rw [A489.m10,A489.m7,A489.m4,A489.m1]; decide
theorem exception13 : M A489.f 13 ≠ 2*M A489.f 10 + M A489.f 7 + M A489.f 4 := by
  rw [A489.m13,A489.m10,A489.m7,A489.m4]; decide
theorem exception9 : M A487.f 9 ≠ 2*M A487.f 6 + 2*M A487.f 3 + M A487.f 0 := by
  rw [A487.m9,A487.m6,A487.m3,A487.m0]; decide
#print axioms count96
#print axioms classification96
end Trip
