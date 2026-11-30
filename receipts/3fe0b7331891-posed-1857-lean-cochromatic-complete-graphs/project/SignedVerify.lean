import SignedFast

namespace SignedExample

/-- Boolean universal quantification over the first n natural numbers. -/
def verify (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => verify p n && p n

theorem verify_sound (p : ℕ → Bool) {n : ℕ} (h : verify p n=true) {i : ℕ}
    (hi : i<n) : p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [verify,Bool.and_eq_true] at h
    obtain ⟨h₁,h₂⟩ := h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h'|rfl
    · exact ih h₁ h'
    · exact h₂

def checkRow (w a b : ℕ) : Bool := verify (fun i =>
  decide (fastStep w a (BitVec.ofNat 8 i) = packedEntry b (BitVec.ofNat 8 i))) 256

theorem row_sound {w a b : ℕ} (h : checkRow w a b = true) (m : Mask) :
    fastStep w a m = packedEntry b m := by
  have hh := @verify_sound _ _ h m.toNat m.isLt
  simpa using hh

end SignedExample
