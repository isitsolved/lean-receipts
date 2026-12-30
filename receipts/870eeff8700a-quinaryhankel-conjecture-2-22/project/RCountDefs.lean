import RContinuant

/-! Two integer-valued statistics of the five-letter blocks. -/
namespace FiveHan

def companion (i : ℕ) : ℕ := if bit i = 0 then extra (i+1) else extra i

def upperCount (N : ℕ) : ℕ := ∑ i ∈ Finset.range N, extra i

def companionCount (N : ℕ) : ℕ := ∑ i ∈ Finset.range N, companion i

end FiveHan
