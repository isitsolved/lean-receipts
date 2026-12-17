import RootGraphData

namespace SubsetSums153

def addBitToCols (m12 bit : Nat) : Nat → List Nat → List Nat
  | _, [] => []
  | j, c :: cs => (if Nat.testBit m12 j then c ||| bit else c) :: addBitToCols m12 bit (j + 1) cs

def transposeBits : Nat → List Nat → List Nat → List Nat
  | _, [], acc => acc
  | i, m :: ms, acc => transposeBits (i + 1) ms (addBitToCols m (1 <<< i) 0 acc)

def eqMaskList : List Nat → List Nat → Bool
  | [], [] => true
  | a :: as, b :: bs => (a == b) && eqMaskList as bs
  | _, _ => false

def checkSymmPair (c1 c2 : Nat) : Bool :=
  eqMaskList (transposeBits 0 ((initAdj[c1]!)[c2]!).toList (List.replicate (rootStates[c2]!).size 0))
             ((initAdj[c2]!)[c1]!).toList

lemma eqMaskList_eq : ∀ {a b : List Nat}, eqMaskList a b = true → a = b
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [eqMaskList, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, eqMaskList_eq h.2]
  | [], _ :: _, h => by simp [eqMaskList] at h
  | _ :: _, [], h => by simp [eqMaskList] at h

private lemma addBitToCols_length (m12 bit : Nat) :
    ∀ (off : Nat) (acc : List Nat), (addBitToCols m12 bit off acc).length = acc.length
  | _, [] => rfl
  | off, _ :: cs => by simp [addBitToCols, addBitToCols_length m12 bit (off + 1) cs]

private lemma addBitToCols_preserves (m12 bit : Nat) :
    ∀ (off : Nat) (acc : List Nat) (idx k : Nat), idx < acc.length →
      Nat.testBit acc[idx]! k = true →
      Nat.testBit (addBitToCols m12 bit off acc)[idx]! k = true
  | _, [], idx, _, hlt, _ => by simp at hlt
  | off, c :: cs, idx, k, hlt, hb => by
    cases idx with
    | zero =>
      simp only [addBitToCols, List.getElem!_cons_zero] at hb ⊢
      split_ifs
      · rw [Nat.testBit_or, hb]; rfl
      · exact hb
    | succ m =>
      exact addBitToCols_preserves m12 bit (off + 1) cs m k (by simpa using hlt) (by simpa using hb)

private lemma addBitToCols_sets (m12 i : Nat) :
    ∀ (off : Nat) (acc : List Nat) (idx : Nat), idx < acc.length →
      Nat.testBit m12 (off + idx) = true →
      Nat.testBit (addBitToCols m12 (1 <<< i) off acc)[idx]! i = true
  | _, [], idx, hlt, _ => by simp at hlt
  | off, c :: cs, idx, hlt, hb => by
    cases idx with
    | zero =>
      simp only [Nat.add_zero] at hb
      simp only [addBitToCols, List.getElem!_cons_zero, hb, ↓reduceIte, Nat.testBit_or]
      have hsh : Nat.testBit (1 <<< i) i = true := by
        rw [Nat.testBit_shiftLeft]; simp
      rw [hsh]; simp
    | succ m =>
      have hadd : off + 1 + m = off + (m + 1) := by omega
      exact addBitToCols_sets m12 i (off + 1) cs m (by simpa using hlt) (by simpa [hadd] using hb)

private lemma transposeBits_preserves :
    ∀ (off : Nat) (ms acc : List Nat) (idx k : Nat), idx < acc.length →
      Nat.testBit acc[idx]! k = true →
      Nat.testBit (transposeBits off ms acc)[idx]! k = true
  | _, [], acc, _, _, _, hb => hb
  | off, m :: ms, acc, idx, k, hlt, hb =>
    transposeBits_preserves (off + 1) ms (addBitToCols m (1 <<< off) 0 acc) idx k
      (by rw [addBitToCols_length]; exact hlt)
      (addBitToCols_preserves m (1 <<< off) 0 acc idx k hlt hb)

lemma transposeBits_sets :
    ∀ (off : Nat) (ms acc : List Nat) (r idx : Nat),
      r < ms.length → idx < acc.length →
      Nat.testBit ms[r]! idx = true →
      Nat.testBit (transposeBits off ms acc)[idx]! (off + r) = true
  | _, [], _, r, _, hr, _, _ => by simp at hr
  | off, m :: ms, acc, r, idx, hr, hidx, hb => by
    cases r with
    | zero =>
      simp only [Nat.add_zero]
      simp only [List.getElem!_cons_zero] at hb
      exact transposeBits_preserves (off + 1) ms (addBitToCols m (1 <<< off) 0 acc) idx off
        (by rw [addBitToCols_length]; exact hidx)
        (addBitToCols_sets m off 0 acc idx hidx (by simpa using hb))
    | succ r' =>
      have hadd : off + 1 + r' = off + (r' + 1) := by omega
      simpa [hadd] using transposeBits_sets (off + 1) ms (addBitToCols m (1 <<< off) 0 acc) r' idx
        (by simpa using hr) (by rw [addBitToCols_length]; exact hidx) (by simpa using hb)

end SubsetSums153
