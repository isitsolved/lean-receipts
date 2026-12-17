import RootGraphData
import Pop512SWAR

namespace SubsetSums153

/-- Complete fast incompatibility check (`k ≤ l` assumed), using `pop512SWAR` and precomputed
    cut-pair flags so the Lean kernel evaluates zero redundant thunks inside the inner loop. -/
def incompatFast (k l : Nat)
    (fVrI_s fVrJ_s fWrI_s fWrJ_s fVrI_p fWrJ_p fVrJ_p fWrI_p : Bool)
    (J V rJ I W rI : Nat) : Bool :=
  ((J &&& I) != J) ||
  (fVrI_s && (V &&& rI) != V) ||
  (fVrJ_s && (V &&& rJ) != V) ||
  (fWrI_s && (W &&& rI) != W) ||
  (fWrJ_s && (W &&& rJ) != W) ||
  (fVrI_p && decide (pop512SWAR (V ||| rI) > k + 151)) ||
  (fWrJ_p && decide (pop512SWAR (W ||| rJ) > l + 151)) ||
  (fVrJ_p && decide (pop512SWAR (V ||| rJ) > k + 151)) ||
  (fWrI_p && decide (pop512SWAR (W ||| rI) > l + 151)) ||
  decide (pop512SWAR (V ||| W) > l + 151)

lemma incompatFast_imp_not_compat (k J V rJ l I W rI : Nat) (hkl : k ≤ l)
    (hV : V < 2 ^ 512) (hW : W < 2 ^ 512) (hrJ : rJ < 2 ^ 512) (hrI : rI < 2 ^ 512)
    (h : incompatFast k l
           (decide (512 - l ≥ k + 151))
           (decide (512 - k ≥ k + 151))
           (decide (512 - l ≥ l + 151))
           (decide (512 - k ≥ l + 151))
           (decide (512 - l < k + 151))
           (decide (512 - k < l + 151))
           (decide (512 - k < k + 151))
           (decide (512 - l < l + 151))
           J V rJ I W rI = true) :
    compatWithRefl k J V rJ l I W rI = false := by
  by_contra hc
  have hct : compatWithRefl k J V rJ l I W rI = true := by
    cases h' : compatWithRefl k J V rJ l I W rI <;> simp_all
  unfold compatWithRefl at hct
  dsimp only at hct
  simp only [Bool.and_eq_true] at hct
  rcases hct with ⟨⟨⟨⟨⟨⟨hJI, _⟩, _⟩, _⟩, _⟩, _⟩,
    ⟨⟨⟨⟨⟨⟨⟨⟨_, hVrJ⟩, _⟩, hVrI⟩, _⟩, hWrJ⟩, _⟩, hWrI⟩, hVW⟩⟩
  unfold incompatFast at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h
  rcases h with ((((((((c1 | ⟨c2a, c2b⟩) | ⟨c3a, c3b⟩) | ⟨c4a, c4b⟩) | ⟨c5a, c5b⟩) | ⟨c6a, c6b⟩) | ⟨c7a, c7b⟩) | ⟨c8a, c8b⟩) | ⟨c9a, c9b⟩) | c10
  · rw [if_pos hkl, beq_iff_eq] at hJI; exact c1 hJI
  · rw [if_pos c2a, beq_iff_eq] at hVrI; exact c2b hVrI
  · rw [if_pos c3a, beq_iff_eq] at hVrJ; exact c3b hVrJ
  · rw [if_pos c4a, beq_iff_eq] at hWrI; exact c4b hWrI
  · rw [if_pos c5a, beq_iff_eq] at hWrJ; exact c5b hWrJ
  · rw [if_neg (by omega), decide_eq_true_eq] at hVrI
    rw [pop512SWAR_eq _ (Nat.or_lt_two_pow hV hrI)] at c6b; omega
  · rw [if_neg (by omega), decide_eq_true_eq] at hWrJ
    rw [pop512SWAR_eq _ (Nat.or_lt_two_pow hW hrJ)] at c7b; omega
  · rw [if_neg (by omega), decide_eq_true_eq] at hVrJ
    rw [pop512SWAR_eq _ (Nat.or_lt_two_pow hV hrJ)] at c8b; omega
  · rw [if_neg (by omega), decide_eq_true_eq] at hWrI
    rw [pop512SWAR_eq _ (Nat.or_lt_two_pow hW hrI)] at c9b; omega
  · rw [decide_eq_true_eq] at hVW
    rw [pop512SWAR_eq _ (Nat.or_lt_two_pow hV hW)] at c10
    have : max k l = l := Nat.max_eq_right hkl
    omega

/-- Forward inner loop: traverses `s2, r2` only (never touches `initAdj` inside the inner loop!). -/
def checkRowFwd (k l : Nat)
    (f1 f2 f3 f4 f5 f6 f7 f8 : Bool) (J V rJ m12 : Nat) :
    Nat → List (Nat × Nat) → List Nat → Bool
  | j, (I, W) :: s2', rI :: r2' =>
    (if Nat.testBit m12 j then true
     else incompatFast k l f1 f2 f3 f4 f5 f6 f7 f8 J V rJ I W rI) &&
    checkRowFwd k l f1 f2 f3 f4 f5 f6 f7 f8 J V rJ m12 (j + 1) s2' r2'
  | _, [], [] => true
  | _, _, _ => false

/-- Forward outer loop: evaluates `((initAdj[c1]!)[c2]!).toList` ONCE! -/
def checkRowsFwd (k l : Nat)
    (f1 f2 f3 f4 f5 f6 f7 f8 : Bool)
    (s2 : List (Nat × Nat)) (r2 : List Nat) :
    List (Nat × Nat) → List Nat → List Nat → Bool
  | (J, V) :: s1', rJ :: r1', m12 :: e12' =>
    checkRowFwd k l f1 f2 f3 f4 f5 f6 f7 f8 J V rJ m12 0 s2 r2 &&
    checkRowsFwd k l f1 f2 f3 f4 f5 f6 f7 f8 s2 r2 s1' r1' e12'
  | [], [], [] => true
  | _, _, _ => false

/-- Check one cut pair `(c1, c2)` in the forward direction, evaluating `initAdj` ONLY ONCE!
    Symmetry (`initAdj[c1][c2][i]` bit `j` → `initAdj[c2][c1][j]` bit `i`) is checked separately
    in `RootGraphFinal.lean` with zero popcount calls. -/
def checkCutPairFast (c1 c2 : Nat) : Bool :=
  let k := Kcuts[c1]!
  let l := Kcuts[c2]!
  let f1 := decide (512 - l ≥ k + 151)
  let f2 := decide (512 - k ≥ k + 151)
  let f3 := decide (512 - l ≥ l + 151)
  let f4 := decide (512 - k ≥ l + 151)
  let f5 := decide (512 - l < k + 151)
  let f6 := decide (512 - k < l + 151)
  let f7 := decide (512 - k < k + 151)
  let f8 := decide (512 - l < l + 151)
  checkRowsFwd k l f1 f2 f3 f4 f5 f6 f7 f8
    rootStates[c2]!.toList rootRefl[c2]!.toList
    rootStates[c1]!.toList rootRefl[c1]!.toList ((initAdj[c1]!)[c2]!).toList

private lemma arr_toList_getElem {α : Type} [Inhabited α] (a : Array α) (i : Nat) (hi : i < a.size) :
    a.toList[i]'(by rw [Array.length_toList]; exact hi) = a[i]! := by
  rw [Array.getElem!_eq_getD, Array.getD, dif_pos hi]; rfl

private lemma arr_toList_getElemBang {α : Type} [Inhabited α] (a : Array α) (i : Nat) (hi : i < a.size) :
    a.toList[i]! = a[i]! := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [Array.length_toList]; exact hi),
      Option.getD_some, arr_toList_getElem a i hi]

private lemma checkRowFwd_sound (k l : Nat) (f1 f2 f3 f4 f5 f6 f7 f8 : Bool) (J V rJ m12 : Nat) :
    ∀ (off : Nat) (s2 : List (Nat × Nat)) (r2 : List Nat) (idx : Nat),
      s2.length = r2.length → idx < s2.length →
      checkRowFwd k l f1 f2 f3 f4 f5 f6 f7 f8 J V rJ m12 off s2 r2 = true →
      Nat.testBit m12 (off + idx) = true ∨
      incompatFast k l f1 f2 f3 f4 f5 f6 f7 f8 J V rJ s2[idx]!.1 s2[idx]!.2 r2[idx]! = true
  | off, [], _, idx, _, hlt, _ => by simp at hlt
  | off, (I, W) :: s2', r2, idx, h1, hlt, h => by
    cases r2 with
    | nil => simp at h1
    | cons rI r2' =>
      simp only [checkRowFwd, Bool.and_eq_true] at h
      cases idx with
      | zero =>
        simp only [Nat.add_zero, List.getElem!_cons_zero]
        have h0 := h.1
        by_cases hb : Nat.testBit m12 off = true
        · exact Or.inl hb
        · right; rw [if_neg hb] at h0; exact h0
      | succ m =>
        have hrec := checkRowFwd_sound k l f1 f2 f3 f4 f5 f6 f7 f8 J V rJ m12 (off + 1) s2' r2' m
          (by simpa using h1) (by simpa using hlt) h.2
        have hadd : off + 1 + m = off + (m + 1) := by omega
        simpa [hadd] using hrec

private lemma checkRowsFwd_sound (k l : Nat) (f1 f2 f3 f4 f5 f6 f7 f8 : Bool)
    (s2 : List (Nat × Nat)) (r2 : List Nat) :
    ∀ (s1 : List (Nat × Nat)) (r1 e12 : List Nat) (idx : Nat),
      s1.length = r1.length → s1.length = e12.length → idx < s1.length →
      checkRowsFwd k l f1 f2 f3 f4 f5 f6 f7 f8 s2 r2 s1 r1 e12 = true →
      checkRowFwd k l f1 f2 f3 f4 f5 f6 f7 f8 s1[idx]!.1 s1[idx]!.2 r1[idx]! e12[idx]! 0 s2 r2 = true
  | [], _, _, idx, _, _, hlt, _ => by simp at hlt
  | (J, V) :: s1', r1, e12, idx, h1, h2, hlt, h => by
    cases r1 with
    | nil => simp at h1
    | cons rJ r1' =>
      cases e12 with
      | nil => simp at h2
      | cons m12 e12' =>
        simp only [checkRowsFwd, Bool.and_eq_true] at h
        cases idx with
        | zero => simpa using h.1
        | succ m =>
          exact checkRowsFwd_sound k l f1 f2 f3 f4 f5 f6 f7 f8 s2 r2 s1' r1' e12' m
            (by simpa using h1) (by simpa using h2) (by simpa using hlt) h.2

lemma checkCutPairFast_sound (c1 c2 : Nat)
    (hsz1 : rootRefl[c1]!.size = rootStates[c1]!.size ∧ ((initAdj[c1]!)[c2]!).size = rootStates[c1]!.size)
    (hsz2 : rootRefl[c2]!.size = rootStates[c2]!.size ∧ ((initAdj[c2]!)[c1]!).size = rootStates[c2]!.size)
    (hchk : checkCutPairFast c1 c2 = true)
    (i : Nat) (hi : i < rootStates[c1]!.size)
    (j : Nat) (hj : j < rootStates[c2]!.size) :
    Nat.testBit (((initAdj[c1]!)[c2]!)[i]!) j = true ∨
    incompatFast Kcuts[c1]! Kcuts[c2]!
      (decide (512 - Kcuts[c2]! ≥ Kcuts[c1]! + 151))
      (decide (512 - Kcuts[c1]! ≥ Kcuts[c1]! + 151))
      (decide (512 - Kcuts[c2]! ≥ Kcuts[c2]! + 151))
      (decide (512 - Kcuts[c1]! ≥ Kcuts[c2]! + 151))
      (decide (512 - Kcuts[c2]! < Kcuts[c1]! + 151))
      (decide (512 - Kcuts[c1]! < Kcuts[c2]! + 151))
      (decide (512 - Kcuts[c1]! < Kcuts[c1]! + 151))
      (decide (512 - Kcuts[c2]! < Kcuts[c2]! + 151))
      (rootStates[c1]!)[i]!.1 (rootStates[c1]!)[i]!.2 (rootRefl[c1]!)[i]!
      (rootStates[c2]!)[j]!.1 (rootStates[c2]!)[j]!.2 (rootRefl[c2]!)[j]! = true := by
  unfold checkCutPairFast at hchk
  dsimp only at hchk
  have hf1 := checkRowsFwd_sound Kcuts[c1]! Kcuts[c2]! _ _ _ _ _ _ _ _
    rootStates[c2]!.toList rootRefl[c2]!.toList
    rootStates[c1]!.toList rootRefl[c1]!.toList ((initAdj[c1]!)[c2]!).toList i
    (by simp [Array.length_toList, hsz1.1])
    (by simp [Array.length_toList, hsz1.2])
    (by simp [Array.length_toList, hi]) hchk
  have hf2 := checkRowFwd_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ 0
    rootStates[c2]!.toList rootRefl[c2]!.toList j
    (by simp [Array.length_toList, hsz2.1])
    (by simp [Array.length_toList, hj]) hf1
  simp only [Nat.zero_add] at hf2
  rw [arr_toList_getElemBang (rootStates[c1]!) i hi,
      arr_toList_getElemBang (rootRefl[c1]!) i (by omega),
      arr_toList_getElemBang ((initAdj[c1]!)[c2]!) i (by omega),
      arr_toList_getElemBang (rootStates[c2]!) j hj,
      arr_toList_getElemBang (rootRefl[c2]!) j (by omega)] at hf2
  exact hf2

end SubsetSums153
