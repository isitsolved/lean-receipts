import SignedVerify

namespace SignedExample

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Enumerate the submasks in increasing order, appending a copy with the highest
available bit set. -/
def submasks (m : ℕ) : ℕ → List ℕ
  | 0 => [0]
  | h+1 => let a := submasks m h
           if m.testBit h then a ++ a.map (fun t => t+2^h) else a

def naiveMasks (m : Mask) := (List.range 256).filter fun j => BitVec.ofNat 8 j &&& m == BitVec.ofNat 8 j

private theorem enumeration (m : Mask) : submasks m.toNat 8 = naiveMasks m := by
  have table : verify (fun i => decide (submasks i 8 = naiveMasks (BitVec.ofNat 8 i))) 256 = true := by rfl
  have hh := @verify_sound _ _ table m.toNat m.isLt
  simpa using hh

private theorem range_sum (f : ℕ → ℕ) (n : ℕ) : sumUntil f n = ((List.range n).map f).sum := by
  induction n with
  | zero => simp [sumUntil]
  | succ n ih => rw [sumUntil,ih,List.range_succ]; simp

private theorem filter_sum (p : ℕ → Bool) (f : ℕ → ℕ) (l : List ℕ) :
    (l.map fun i => if p i then f i else 0).sum = ((l.filter p).map f).sum := by
  induction l with
  | nil => rfl
  | cons i l ih => cases hi : p i <;> simp [hi,ih]

def substep (w a : ℕ) (m : Mask) : ℕ := ((submasks m.toNat 8).map fun j =>
  let t := BitVec.ofNat 8 j
  if t=0 then 0 else packedEntry w t * packedEntry a (m &&& ~~~t)).sum

theorem fast_eq_sub (w a : ℕ) (m : Mask) : fastStep w a m = substep w a m := by
  rw [fastStep,range_sum,substep,enumeration]
  unfold naiveMasks
  rw [←filter_sum]
  congr 1
  apply List.map_congr_left
  intro i _
  dsimp only
  by_cases h₀ : BitVec.ofNat 8 i = 0 <;> by_cases h : BitVec.ofNat 8 i &&& m = BitVec.ofNat 8 i <;>
    simp [h₀,h]

def checkSubRow (w a b : ℕ) (start len : ℕ) : Bool := verify (fun i =>
  decide (substep w a (BitVec.ofNat 8 (start+i)) = packedEntry b (BitVec.ofNat 8 (start+i)))) len

theorem subRow_sound {w a b : ℕ} (h : ∀ chunk : Fin 16, checkSubRow w a b (16*chunk.val) 16 = true)
    (m : Mask) : fastStep w a m = packedEntry b m := by
  let chunk : Fin 16 := ⟨m.toNat/16,by have := m.isLt; omega⟩
  have hh := @verify_sound _ _ (h chunk) (m.toNat%16) (by omega)
  have he : 16*chunk.val + m.toNat%16=m.toNat := by dsimp [chunk]; omega
  rw [fast_eq_sub]; simpa [he] using hh

end SignedExample
