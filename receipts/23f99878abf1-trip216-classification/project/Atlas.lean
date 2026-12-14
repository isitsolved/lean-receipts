import LongGF
set_option autoImplicit false
set_option maxHeartbeats 12800000
set_option maxRecDepth 18000
open GF
namespace Trip.Result
def values (g : Family) : S := fun n => (M (representative g) n : Int)
def num : Family → P
 | .A485 => A485.p
 | .Nar => Nar.p
 | .A486 => A486.p
 | .A487 => A487.p
 | .A488 => A488.p
 | .Pad => Pad.p
 | .Fib => Fib.p
 | .A489 => A489.p
def den : Family → P
 | .A485 => A485.q
 | .Nar => Nar.q
 | .A486 => A486.q
 | .A487 => A487.q
 | .A488 => A488.q
 | .Pad => Pad.q
 | .Fib => Fib.q
 | .A489 => A489.q
def order : Family → Nat
 | .A485 => 6
 | .Nar => 3
 | .A486 => 1008
 | .A487 => 9
 | .A488 => 40
 | .Pad => 3
 | .Fib => 2
 | .A489 => 9
def first : Family → Nat
 | .A485 => 6
 | .Nar => 3
 | .A486 => 1032
 | .A487 => 10
 | .A488 => 56
 | .Pad => 3
 | .Fib => 2
 | .A489 => 14

-- Standard coefficientwise identity Q(z) M(z) = P(z).
theorem rational (g : Family) : act (den g) (values g) = cf (num g) := by
  cases g
  · exact Nar.rational
  · exact Pad.rational
  · exact Fib.rational
  · exact A485.rational
  · exact A486.rational
  · exact A487.rational
  · exact A488.rational
  · exact A489.rational
theorem minimal (g : Family) : Minimal (values g) (order g) := by
  cases g
  · exact Nar.least
  · exact Pad.least
  · exact Fib.least
  · exact A485.least
  · exact A486.least
  · exact A487.least
  · exact A488.least
  · exact A489.least
theorem lengths (g : Family) :
    (num g).length = first g ∧ (den g).length = order g + 1 ∧
    cf (num g) (first g-1) ≠ 0 ∧ cf (den g) (order g) ≠ 0 ∧
    cf (den g) 0 = 1 ∧ order g ≤ first g := by
  cases g <;> decide +kernel
theorem sharp (g : Family) (start : Nat) :
    Ends (act (den g) (values g)) start ↔ first g ≤ start := by
  rw [rational]
  constructor
  · intro h
    apply Classical.byContradiction; intro e
    exact (lengths g).2.2.1 (h _ (by omega))
  · intro h i hi
    exact ends (num g) i (by rw [(lengths g).1];omega)
theorem classification (t : Triple) : ∃ g : Family,
    (t,g) ∈ allCases ∧ rowProperty t (M (representative g)) ∧
    act (den g) (values g) = cf (num g) ∧ Minimal (values g) (order g) ∧
    (∀ start, Ends (act (den g) (values g)) start ↔ first g ≤ start) := by
  obtain ⟨g,hg⟩ := every t
  exact ⟨g,hg,(all216 t g hg).1,rational g,minimal g,sharp g⟩
#print axioms classification
end Trip.Result
