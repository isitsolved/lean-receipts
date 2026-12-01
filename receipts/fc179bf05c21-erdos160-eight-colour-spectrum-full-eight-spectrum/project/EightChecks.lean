import EightData

namespace ProgressionColours.Eight

set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

def shade (w : Word) (i : ℕ) : Fin 8 :=
  ⟨((words[w.val]?.getD 0) >>> (3*i))%8,Nat.mod_lt _ (by decide)⟩

def mask (c : Fin 8) : ℕ := lanes[c.val]?.getD 0

def forbidden (m d : ℕ) := m &&& (m >>> d) &&& (m >>> (2*d)) &&& (m >>> (3*d))

theorem bit_correct : ∀ w : Word, ∀ i : Fin 78, (mask (shade w i)).testBit (128*w.val+i.val) = true := by decide

theorem masks_correct : ∀ u v : Fin 8, ∀ d : Fin 26, 0<d.val →
    forbidden (mask u ||| mask v) d.val = 0 := by decide

def pick (a d : ℕ) : ℕ := ((selections[d]?.getD 0) >>> (7*a))%128

def witness (a d i : ℕ) : Fin 8 :=
  let t := pick a d
  shade ⟨(t/2)%55,Nat.mod_lt _ (by decide)⟩ (if t%2=0 then i else 77-i)

theorem marked_checks : ∀ a : Fin 78, ∀ d : Fin 39,
    0<d.val → a.val+2*d.val<78 → a.val<d.val → 78≤a.val+3*d.val →
      witness a d a=witness a d (a+d.val) ∧ witness a d a=witness a d (a+2*d.val) := by decide

end ProgressionColours.Eight
