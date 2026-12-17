import RowVerifier

open Finset BigOperators

namespace SubsetSums153

/-! ### Pairwise state compatibility and `RankTree` soundness -/

/-- Reverse the 512 bits of a 512-bit mask `J`: bit `m` becomes bit `511 - m`. -/
def revBits512 (J : Nat) : Nat :=
  (List.range 512).foldl (fun acc m => if Nat.testBit J m then acc ||| (1 <<< (511 - m)) else acc) 0

lemma testBit_revBits512 (J : Nat) (m : Fin 512) :
    Nat.testBit (revBits512 J) m.val = Nat.testBit J (511 - m.val) := by
  have hfold : ∀ (ls : List Nat) (acc : Nat),
      Nat.testBit (ls.foldl (fun s x => if Nat.testBit J x then s ||| (1 <<< (511 - x)) else s) acc) m.val = true ↔
        Nat.testBit acc m.val = true ∨ ∃ x ∈ ls, Nat.testBit J x = true ∧ m.val = 511 - x := by
    intro ls
    induction ls with
    | nil => intro acc; simp
    | cons x rest ih =>
      intro acc
      simp only [List.foldl_cons, ih, List.mem_cons]
      cases hJ : Nat.testBit J x with
      | true =>
        simp only [↓reduceIte, Nat.testBit_or, Bool.or_eq_true]
        have htb : Nat.testBit (1 <<< (511 - x)) m.val = true ↔ m.val = 511 - x := by
          rw [Nat.testBit_shiftLeft]
          by_cases h : m.val = 511 - x
          · rw [h]; simp
          · by_cases hle : 511 - x ≤ m.val
            · cases hk : m.val - (511 - x) with
              | zero => omega
              | succ k => simp [hle, Nat.testBit_succ, h]
            · simp [hle, h]
        rw [htb]
        constructor
        · rintro ((hacc | hm) | ⟨y, hy, hJy, hmy⟩)
          · exact Or.inl hacc
          · exact Or.inr ⟨x, Or.inl rfl, hJ, hm⟩
          · exact Or.inr ⟨y, Or.inr hy, hJy, hmy⟩
        · rintro (hacc | ⟨y, rfl | hy, hJy, hmy⟩)
          · exact Or.inl (Or.inl hacc)
          · exact Or.inl (Or.inr hmy)
          · exact Or.inr ⟨y, hy, hJy, hmy⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        constructor
        · rintro (hacc | ⟨y, hy, hJy, hmy⟩)
          · exact Or.inl hacc
          · exact Or.inr ⟨y, Or.inr hy, hJy, hmy⟩
        · rintro (hacc | ⟨y, rfl | hy, hJy, hmy⟩)
          · exact Or.inl hacc
          · rw [hJ] at hJy; exact (Bool.false_ne_true hJy).elim
          · exact Or.inr ⟨y, hy, hJy, hmy⟩
  apply Bool.eq_iff_iff.mpr
  unfold revBits512
  rw [hfold (List.range 512) 0]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, List.mem_range]
  constructor
  · rintro ⟨x, hx, hJx, hm⟩
    have : x = 511 - m.val := by have := m.isLt; omega
    rwa [← this]
  · intro hJ
    refine ⟨511 - m.val, by have := m.isLt; omega, hJ, by have := m.isLt; omega⟩

/-- Fast pairwise compatibility check matching `audit_root_graph.py`'s `good`,
    given precomputed `rJ = ALL512 ^^^ revBits512 J` and `rI = ALL512 ^^^ revBits512 I`. -/
def compatWithRefl (k J V rJ l I W rI : Nat) : Bool :=
  let exactOk :=
    (if k ≤ l then (J &&& I) == J else (I &&& J) == I) &&
    (if k ≤ 512 - k then (J &&& rJ) == J else (rJ &&& J) == rJ) &&
    (if k ≤ 512 - l then (J &&& rI) == J else (rI &&& J) == rI) &&
    (if 512 - k ≤ l then (rJ &&& I) == rJ else (I &&& rJ) == I) &&
    (if 512 - k ≤ 512 - l then (rJ &&& rI) == rJ else (rI &&& rJ) == rI) &&
    (if l ≤ 512 - l then (I &&& rI) == I else (rI &&& I) == rI)
  let checkNbr (r U t S : Nat) : Bool :=
    if t ≥ r then (U &&& S) == U
    else decide (popBits 64 (U ||| S) ≤ r)
  let nbrOk :=
    checkNbr (k + 151) V k J &&
    checkNbr (k + 151) V (512 - k) rJ &&
    checkNbr (k + 151) V l I &&
    checkNbr (k + 151) V (512 - l) rI &&
    checkNbr (l + 151) W k J &&
    checkNbr (l + 151) W (512 - k) rJ &&
    checkNbr (l + 151) W l I &&
    checkNbr (l + 151) W (512 - l) rI &&
    decide (popBits 64 (V ||| W) ≤ max k l + 151)
  exactOk && nbrOk

private lemma testBit_refl_realizes (T : SepTuple) {k J V : Nat} (hk512 : k ≤ 512)
    (hreal : realizes T k J V) (m : Fin 512) :
    Nat.testBit (ALL512 ^^^ revBits512 J) m.val = true ↔ rk T m ≤ 512 - k := by
  rw [Nat.testBit_xor, testBit_revBits512 J m]
  have h512 : Nat.testBit ALL512 m.val = true := by
    unfold ALL512; rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]; exact decide_eq_true m.isLt
  rw [h512]
  have hcomp := rk_complMask T m
  have hcm : complMask m = ⟨511 - m.val, by have := m.isLt; omega⟩ := Fin.ext rfl
  rw [hcm] at hcomp
  have hJ : Nat.testBit J (511 - m.val) = true ↔ rk T ⟨511 - m.val, by have := m.isLt; omega⟩ ≤ k := by
    have htb := testBit_finset512ToBits (prefixSet T k) ⟨511 - m.val, by have := m.isLt; omega⟩
    simp only [Fin.val_mk] at htb
    rw [← hreal.1, prefixBits, htb]
    simp [prefixSet]
  have hrm1 := rk_pos T m
  have hrm2 := rk_le_512 T m
  cases htb : Nat.testBit J (511 - m.val) with
  | true =>
    simp only [Bool.xor_self, Bool.false_eq_true, false_iff, not_le]
    have hle := hJ.mp htb
    omega
  | false =>
    simp only [Bool.xor_false, true_iff]
    by_contra hnot
    have hgt : 512 - k < rk T m := by omega
    have hle : rk T ⟨511 - m.val, by have := m.isLt; omega⟩ ≤ k := by omega
    have ht := hJ.mpr hle
    rw [htb] at ht; exact Bool.false_ne_true ht

private lemma prefix_subset_bits {A B : Nat} (hA : A < 2 ^ 512)
    (hsub : ∀ m : Fin 512, Nat.testBit A m.val = true → Nat.testBit B m.val = true) :
    (A &&& B) = A := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and]
  by_cases hi : i < 512
  · cases ha : Nat.testBit A i with
    | false => simp
    | true => rw [hsub ⟨i, hi⟩ ha]; rfl
  · have hlt : A < 2 ^ i := lt_of_lt_of_le hA (Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 512 ≤ i))
    rw [Nat.testBit_lt_two_pow hlt]; simp

private lemma union_card_le_of_rk_le (T : SepTuple) {U S r : Nat}
    (hU : U < 2 ^ 512) (hS : S < 2 ^ 512) (hr : r ≤ 512)
    (hUrk : ∀ m : Fin 512, Nat.testBit U m.val = true → rk T m ≤ r)
    (hSrk : ∀ m : Fin 512, Nat.testBit S m.val = true → rk T m ≤ r) :
    popBits 64 (U ||| S) ≤ r := by
  have hlt : U ||| S < 2 ^ 512 := Nat.or_lt_two_pow hU hS
  rw [popBits_eq_card 9 64 (by norm_num) (U ||| S) hlt]
  have hsub : Finset.univ.filter (fun m : Fin 512 => Nat.testBit (U ||| S) m.val = true) ⊆ prefixSet T r := by
    intro m hm
    have htb := (mem_filter.mp hm).2
    rw [Nat.testBit_or, Bool.or_eq_true] at htb
    simp only [prefixSet, mem_filter, mem_univ, true_and]
    rcases htb with h1 | h2
    · exact hUrk m h1
    · exact hSrk m h2
  have hle := card_le_card hsub
  rw [card_prefixSet T r hr] at hle
  exact hle

private lemma revBits512_lt (J : Nat) : revBits512 J < 2 ^ 512 := by
  unfold revBits512
  have hfold : ∀ (ls : List Nat) (acc : Nat), acc < 2 ^ 512 → (∀ x ∈ ls, x < 512) →
      ls.foldl (fun s x => if Nat.testBit J x then s ||| (1 <<< (511 - x)) else s) acc < 2 ^ 512 := by
    intro ls
    induction ls with
    | nil => intro acc hacc _; exact hacc
    | cons x rest ih =>
      intro acc hacc hlt
      simp only [List.foldl_cons]
      apply ih _ _ (fun y hy => hlt y (List.Mem.tail _ hy))
      split_ifs
      · apply Nat.or_lt_two_pow hacc
        rw [Nat.shiftLeft_eq, one_mul]
        have hx := hlt x (List.Mem.head _)
        exact Nat.pow_lt_pow_right (by omega : 1 < 2) (by omega)
      · exact hacc
  exact hfold (List.range 512) 0 (Nat.two_pow_pos 512) (fun x hx => List.mem_range.mp hx)

private lemma refl_lt_512 (J : Nat) : ALL512 ^^^ revBits512 J < 2 ^ 512 := by
  apply Nat.xor_lt_two_pow _ (revBits512_lt J)
  unfold ALL512; rw [Nat.shiftLeft_eq, one_mul]
  have : 1 ≤ 2 ^ 512 := Nat.one_le_two_pow; omega

/-- Soundness of `compatWithRefl`: any two realized states of the same `SepTuple` MUST be compatible! -/
theorem compatWithRefl_sound (T : SepTuple) {k J V l I W : Nat}
    (hk : k + 151 ≤ 512) (hl : l + 151 ≤ 512)
    (h1 : realizes T k J V) (h2 : realizes T l I W) :
    compatWithRefl k J V (ALL512 ^^^ revBits512 J) l I W (ALL512 ^^^ revBits512 I) = true := by
  have hJ_lt : J < 2 ^ 512 := h1.1 ▸ finset512ToBits_lt _
  have hV_lt : V < 2 ^ 512 := h1.2.1 ▸ finset512ToBits_lt _
  have hI_lt : I < 2 ^ 512 := h2.1 ▸ finset512ToBits_lt _
  have hW_lt : W < 2 ^ 512 := h2.2.1 ▸ finset512ToBits_lt _
  have hrJ_lt : ALL512 ^^^ revBits512 J < 2 ^ 512 := refl_lt_512 J
  have hrI_lt : ALL512 ^^^ revBits512 I < 2 ^ 512 := refl_lt_512 I
  have hJ_iff : ∀ m : Fin 512, Nat.testBit J m.val = true ↔ rk T m ≤ k := fun m => by
    rw [← h1.1, prefixBits, testBit_finset512ToBits]; simp [prefixSet]
  have hI_iff : ∀ m : Fin 512, Nat.testBit I m.val = true ↔ rk T m ≤ l := fun m => by
    rw [← h2.1, prefixBits, testBit_finset512ToBits]; simp [prefixSet]
  have hrJ_iff := testBit_refl_realizes T (by omega : k ≤ 512) h1
  have hrI_iff := testBit_refl_realizes T (by omega : l ≤ 512) h2
  have hexact : ∀ (r A t B : Nat), A < 2 ^ 512 → B < 2 ^ 512 →
      (∀ m : Fin 512, Nat.testBit A m.val = true ↔ rk T m ≤ r) →
      (∀ m : Fin 512, Nat.testBit B m.val = true ↔ rk T m ≤ t) →
      (if r ≤ t then (A &&& B) == A else (B &&& A) == B) = true := by
    intro r A t B hA hB hAi hBi
    split_ifs with hrt
    · exact beq_iff_eq.mpr (prefix_subset_bits hA (fun m hm => (hBi m).mpr (le_trans ((hAi m).mp hm) hrt)))
    · exact beq_iff_eq.mpr (prefix_subset_bits hB (fun m hm => (hAi m).mpr (le_trans ((hBi m).mp hm) (by omega))))
  have hnbr : ∀ (r U t S : Nat), r ≤ 512 → U < 2 ^ 512 → S < 2 ^ 512 →
      (∀ m : Fin 512, Nat.testBit U m.val = true → rk T m ≤ r) →
      (∀ m : Fin 512, Nat.testBit S m.val = true ↔ rk T m ≤ t) →
      (if t ≥ r then (U &&& S) == U else decide (popBits 64 (U ||| S) ≤ r)) = true := by
    intro r U t S hr hU hS hUrk hSi
    split_ifs with htr
    · exact beq_iff_eq.mpr (prefix_subset_bits hU (fun m hm => (hSi m).mpr (le_trans (hUrk m hm) htr)))
    · exact decide_eq_true (union_card_le_of_rk_le T hU hS hr hUrk (fun m hm => le_trans ((hSi m).mp hm) (by omega)))
  unfold compatWithRefl
  dsimp only
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨hexact k J l I hJ_lt hI_lt hJ_iff hI_iff,
              hexact k J (512 - k) _ hJ_lt hrJ_lt hJ_iff hrJ_iff⟩,
              hexact k J (512 - l) _ hJ_lt hrI_lt hJ_iff hrI_iff⟩,
              hexact (512 - k) _ l I hrJ_lt hI_lt hrJ_iff hI_iff⟩,
              hexact (512 - k) _ (512 - l) _ hrJ_lt hrI_lt hrJ_iff hrI_iff⟩,
              hexact l I (512 - l) _ hI_lt hrI_lt hI_iff hrI_iff⟩,
          ⟨⟨⟨⟨⟨⟨⟨⟨hnbr (k + 151) V k J hk hV_lt hJ_lt h1.2.2 hJ_iff,
                  hnbr (k + 151) V (512 - k) _ hk hV_lt hrJ_lt h1.2.2 hrJ_iff⟩,
                  hnbr (k + 151) V l I hk hV_lt hI_lt h1.2.2 hI_iff⟩,
                  hnbr (k + 151) V (512 - l) _ hk hV_lt hrI_lt h1.2.2 hrI_iff⟩,
                  hnbr (l + 151) W k J hl hW_lt hJ_lt h2.2.2 hJ_iff⟩,
                  hnbr (l + 151) W (512 - k) _ hl hW_lt hrJ_lt h2.2.2 hrJ_iff⟩,
                  hnbr (l + 151) W l I hl hW_lt hI_lt h2.2.2 hI_iff⟩,
                  hnbr (l + 151) W (512 - l) _ hl hW_lt hrI_lt h2.2.2 hrI_iff⟩,
                  decide_eq_true (union_card_le_of_rk_le T hV_lt hW_lt (by omega)
                    (fun m hm => le_trans (h1.2.2 m hm) (by omega))
                    (fun m hm => le_trans (h2.2.2 m hm) (by omega)))⟩⟩

/-! ### Rank DFS Proof Tree (`RankTree`) and Soundness -/

/-- A profile of active states across all 16 cuts, valid for `T` with respect to `adj`. -/
def profileValid (T : SepTuple) (adj : Nat → Nat → Nat → Nat) (p : Fin 16 → Nat) : Prop :=
  (∀ c : Fin 16,
    1 ≤ Kcuts[c.val]! ∧ Kcuts[c.val]! ≤ 512 ∧
    p c < (rootStates[c.val]!).size ∧
    realizes T Kcuts[c.val]! (rootStates[c.val]!)[p c]!.1 (rootStates[c.val]!)[p c]!.2) ∧
  (∀ c1 c2 : Fin 16, c1 ≠ c2 → Nat.testBit (adj c1.val c2.val (p c1)) (p c2) = true)

/-- Proof tree refuting a rank DFS subtree. -/
inductive RankTree where
  | emptyDom (cIdx : Nat)
  | cert (rows : List CertRow)
  | profile (pIdx : Nat)
  | acElim (cIdx stIdx witCut : Nat) (next : RankTree)
  | force (cIdx stIdx : Nat) (next : RankTree)
  | branch (cIdx : Nat) (children : List (Nat × RankTree))

/-- Remove entry with key `cIdx` from `dom`. -/
def removeDom (cIdx : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | (c, m) :: rest => if c == cIdx then rest else (c, m) :: removeDom cIdx rest

/-- Replace mask for `cIdx` in `dom` by `mask &&& (mask ^^^ (1 <<< stIdx))` (clear bit `stIdx`). -/
def clearDomBit (cIdx stIdx : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | (c, m) :: rest =>
    if c == cIdx then (c, if Nat.testBit m stIdx then m ^^^ (1 <<< stIdx) else m) :: rest
    else (c, m) :: clearDomBit cIdx stIdx rest

/-- Filter every remaining `(l, mask)` in `dom` by `adj cIdx l stIdx`. -/
def filterDomAdj (adj : Nat → Nat → Nat → Nat) (cIdx stIdx : Nat) :
    List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | (l, m) :: rest => (l, m &&& adj cIdx l stIdx) :: filterDomAdj adj cIdx stIdx rest

/- Pure-`Nat` checker for `RankTree`. -/
mutual
def checkRankTree (adj : Nat → Nat → Nat → Nat) (profiles : Array (List (Nat × Nat)))
    (sel : List SelEntry) (selIdx : List (Nat × Nat)) (dom : List (Nat × Nat)) :
    RankTree → Bool
  | .emptyDom cIdx =>
    match findDom dom cIdx with
    | some 0 => true
    | _ => false
  | .cert rows => checkCert sel dom [] rows
  | .profile pIdx =>
    if pIdx < profiles.size then profiles[pIdx]! == selIdx else false
  | .acElim cIdx stIdx witCut next =>
    if cIdx < 16 && witCut < 16 && cIdx != witCut then
      match findDom dom witCut with
      | some wMask =>
        if (adj cIdx witCut stIdx &&& wMask) == 0 then
          checkRankTree adj profiles sel selIdx (clearDomBit cIdx stIdx dom) next
        else false
      | none => false
    else false
  | .force cIdx stIdx next =>
    if cIdx < 16 then
      let stArr := rootStates[cIdx]!
      if stIdx < stArr.size then
        match findDom dom cIdx with
        | some mask =>
          if mask == (1 <<< stIdx) then
            let stPair := stArr[stIdx]!
            let sel' := (cIdx, Kcuts[cIdx]!, stPair.1, stPair.2) :: sel
            let selIdx' := (cIdx, stIdx) :: selIdx
            let dom' := filterDomAdj adj cIdx stIdx (removeDom cIdx dom)
            checkRankTree adj profiles sel' selIdx' dom' next
          else false
        | none => false
      else false
    else false
  | .branch cIdx children =>
    if cIdx < 16 then
      match findDom dom cIdx with
      | some mask =>
        checkBranchChildren adj profiles sel selIdx (removeDom cIdx dom) cIdx mask children 0
      | none => false
    else false

def checkBranchChildren (adj : Nat → Nat → Nat → Nat) (profiles : Array (List (Nat × Nat)))
    (sel : List SelEntry) (selIdx : List (Nat × Nat)) (domRem : List (Nat × Nat))
    (cIdx mask : Nat) : List (Nat × RankTree) → Nat → Bool
  | [], covered => (mask &&& covered) == mask
  | (stIdx, child) :: rest, covered =>
    let stArr := rootStates[cIdx]!
    if stIdx < stArr.size then
      let stPair := stArr[stIdx]!
      let sel' := (cIdx, Kcuts[cIdx]!, stPair.1, stPair.2) :: sel
      let selIdx' := (cIdx, stIdx) :: selIdx
      let dom' := filterDomAdj adj cIdx stIdx domRem
      if checkRankTree adj profiles sel' selIdx' dom' child then
        checkBranchChildren adj profiles sel selIdx domRem cIdx mask rest (covered ||| (1 <<< stIdx))
      else false
    else false
end

/-- Invariant: `sel`, `selIdx`, and `dom` agree with the true profile `p` of `T`. -/
def stateMatchesProfile (p : Fin 16 → Nat) (sel : List SelEntry)
    (selIdx : List (Nat × Nat)) (dom : List (Nat × Nat)) : Prop :=
  (∀ c k J V, (c, k, J, V) ∈ sel →
    ∃ hc : c < 16, k = Kcuts[c]! ∧ J = (rootStates[c]!)[p ⟨c, hc⟩]!.1 ∧ V = (rootStates[c]!)[p ⟨c, hc⟩]!.2) ∧
  (∀ c idx, (c, idx) ∈ selIdx → ∃ hc : c < 16, idx = p ⟨c, hc⟩) ∧
  (∀ c mask, (c, mask) ∈ dom → ∃ hc : c < 16, Nat.testBit mask (p ⟨c, hc⟩) = true)

private lemma selValid_of_matches {T : SepTuple} {adj : Nat → Nat → Nat → Nat} {p : Fin 16 → Nat}
    (hp : profileValid T adj p) {sel : List SelEntry} {selIdx dom : List (Nat × Nat)}
    (hm : stateMatchesProfile p sel selIdx dom) : selValid T sel := by
  intro c k J V hmem
  obtain ⟨hc, rfl, rfl, rfl⟩ := hm.1 c k J V hmem
  have hpc := hp.1 ⟨c, hc⟩
  exact ⟨hpc.1, hpc.2.1, hpc.2.2.2⟩

private lemma domValid_of_matches {T : SepTuple} {adj : Nat → Nat → Nat → Nat} {p : Fin 16 → Nat}
    (hp : profileValid T adj p) {sel : List SelEntry} {selIdx dom : List (Nat × Nat)}
    (hm : stateMatchesProfile p sel selIdx dom) : domValid T dom := by
  intro c mask hmem
  obtain ⟨hc, hbit⟩ := hm.2.2 c mask hmem
  have hpc := hp.1 ⟨c, hc⟩
  exact ⟨hc, hpc.1, hpc.2.1, p ⟨c, hc⟩, hpc.2.2.1, hbit, hpc.2.2.2⟩

private lemma mem_removeDom_imp {cIdx c mask : Nat} {dom : List (Nat × Nat)}
    (h : (c, mask) ∈ removeDom cIdx dom) : (c, mask) ∈ dom := by
  induction dom with
  | nil => simp [removeDom] at h
  | cons hd tl ih =>
    rcases hd with ⟨c', m'⟩
    simp only [removeDom] at h
    split_ifs at h with heq
    · exact List.Mem.tail _ h
    · rcases List.mem_cons.mp h with hhd | htl
      · rw [hhd]; exact List.Mem.head _
      · exact List.Mem.tail _ (ih htl)

private lemma mem_clearDomBit_imp {cIdx stIdx c mask : Nat} {dom : List (Nat × Nat)}
    (h : (c, mask) ∈ clearDomBit cIdx stIdx dom) :
    (c, mask) ∈ dom ∨
    (c = cIdx ∧ ∃ m0, (cIdx, m0) ∈ dom ∧ mask = if Nat.testBit m0 stIdx then m0 ^^^ (1 <<< stIdx) else m0) := by
  induction dom with
  | nil => simp [clearDomBit] at h
  | cons hd tl ih =>
    rcases hd with ⟨c', m'⟩
    simp only [clearDomBit] at h
    by_cases heq : (c' == cIdx) = true
    · rw [if_pos heq] at h
      have hc' : c' = cIdx := beq_iff_eq.mp heq
      subst hc'
      rcases List.mem_cons.mp h with hhd | htl
      · rcases hhd with ⟨rfl, rfl⟩
        exact Or.inr ⟨rfl, m', List.Mem.head _, rfl⟩
      · exact Or.inl (List.Mem.tail _ htl)
    · rw [if_neg heq] at h
      rcases List.mem_cons.mp h with hhd | htl
      · rw [hhd]; exact Or.inl (List.Mem.head _)
      · rcases ih htl with h1 | ⟨rfl, m0, hm0, rfl⟩
        · exact Or.inl (List.Mem.tail _ h1)
        · exact Or.inr ⟨rfl, m0, List.Mem.tail _ hm0, rfl⟩

private lemma mem_filterDomAdj_imp {adj : Nat → Nat → Nat → Nat} {cIdx stIdx l mask : Nat}
    {dom : List (Nat × Nat)} (h : (l, mask) ∈ filterDomAdj adj cIdx stIdx dom) :
    ∃ m0, (l, m0) ∈ dom ∧ mask = m0 &&& adj cIdx l stIdx := by
  induction dom with
  | nil => simp [filterDomAdj] at h
  | cons hd tl ih =>
    rcases hd with ⟨l', m'⟩
    simp only [filterDomAdj, List.mem_cons] at h
    rcases h with hhd | htl
    · rcases hhd with ⟨rfl, rfl⟩; exact ⟨m', List.Mem.head _, rfl⟩
    · obtain ⟨m0, hm0, rfl⟩ := ih htl
      exact ⟨m0, List.Mem.tail _ hm0, rfl⟩

private lemma findDom_mem_local {dom : List (Nat × Nat)} {cIdx mask : Nat}
    (h : findDom dom cIdx = some mask) : (cIdx, mask) ∈ dom := by
  induction dom with
  | nil => simp [findDom] at h
  | cons hd tl ih =>
    rcases hd with ⟨c, m⟩
    simp only [findDom] at h
    by_cases hc : c = cIdx
    · subst hc; simp at h; subst h; exact List.Mem.head _
    · have hne : (c == cIdx) = false := beq_false_of_ne hc
      rw [hne] at h; simp at h; exact List.Mem.tail _ (ih h)

private lemma testBit_one_shiftLeft_iff (x y : Nat) :
    Nat.testBit (1 <<< x) y = true ↔ y = x := by
  rw [Nat.testBit_shiftLeft]
  by_cases h : y = x
  · subst h; simp
  · by_cases hle : x ≤ y
    · cases hk : y - x with
      | zero => omega
      | succ k => simp [hle, Nat.testBit_succ, h]
    · simp [hle, h]

private lemma step_matches {T : SepTuple} {adj : Nat → Nat → Nat → Nat} {p : Fin 16 → Nat}
    (hp : profileValid T adj p) {sel : List SelEntry} {selIdx dom : List (Nat × Nat)}
    (hm : stateMatchesProfile p sel selIdx dom)
    {cIdx : Nat} (hc16 : cIdx < 16)
    (huniq : ∀ m, (cIdx, m) ∈ removeDom cIdx dom → False) :
    stateMatchesProfile p
      ((cIdx, Kcuts[cIdx]!, (rootStates[cIdx]!)[p ⟨cIdx, hc16⟩]!.1, (rootStates[cIdx]!)[p ⟨cIdx, hc16⟩]!.2) :: sel)
      ((cIdx, p ⟨cIdx, hc16⟩) :: selIdx)
      (filterDomAdj adj cIdx (p ⟨cIdx, hc16⟩) (removeDom cIdx dom)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro c k J V hmem
    rcases List.mem_cons.mp hmem with heq | htl
    · rcases heq with ⟨rfl, rfl, rfl, rfl⟩; exact ⟨hc16, rfl, rfl, rfl⟩
    · exact hm.1 c k J V htl
  · intro c idx hmem
    rcases List.mem_cons.mp hmem with heq | htl
    · rcases heq with ⟨rfl, rfl⟩; exact ⟨hc16, rfl⟩
    · exact hm.2.1 c idx htl
  · intro l mask hmem
    obtain ⟨m0, hm0, rfl⟩ := mem_filterDomAdj_imp hmem
    obtain ⟨hl16, hbit0⟩ := hm.2.2 l m0 (mem_removeDom_imp hm0)
    have hne : (⟨cIdx, hc16⟩ : Fin 16) ≠ ⟨l, hl16⟩ := by
      intro heq
      have hcl : cIdx = l := congrArg Fin.val heq
      subst hcl; exact huniq m0 hm0
    have hadj := hp.2 ⟨cIdx, hc16⟩ ⟨l, hl16⟩ hne
    refine ⟨hl16, ?_⟩
    rw [Nat.testBit_and, hbit0, hadj]; rfl

/-- Distinct cut keys in `dom` (so `removeDom cIdx` removes the unique entry for `cIdx`). -/
def domNodupKeys (dom : List (Nat × Nat)) : Prop :=
  (dom.map Prod.fst).Nodup

private lemma nodup_removeDom {cIdx : Nat} {dom : List (Nat × Nat)} (hnd : domNodupKeys dom) :
    domNodupKeys (removeDom cIdx dom) ∧ ∀ m, (cIdx, m) ∈ removeDom cIdx dom → False := by
  induction dom with
  | nil => exact ⟨hnd, fun _ h => by simp [removeDom] at h⟩
  | cons hd tl ih =>
    rcases hd with ⟨c, m⟩
    unfold domNodupKeys at hnd
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases hnd with ⟨hnot, hnd_tl⟩
    simp only [removeDom]
    split_ifs with heq
    · have hc : c = cIdx := beq_iff_eq.mp heq
      subst hc
      refine ⟨hnd_tl, fun m' hm' => hnot ?_⟩
      exact List.mem_map.mpr ⟨(c, m'), hm', rfl⟩
    · obtain ⟨hnd', hno'⟩ := ih hnd_tl
      refine ⟨?_, ?_⟩
      · unfold domNodupKeys
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hmem => hnot ?_, hnd'⟩
        obtain ⟨⟨x, y⟩, hxy, rfl⟩ := List.mem_map.mp hmem
        exact List.mem_map.mpr ⟨(x, y), mem_removeDom_imp hxy, rfl⟩
      · intro m' hm'
        rcases List.mem_cons.mp hm' with hhd | htl
        · rcases hhd with ⟨rfl, rfl⟩
          exact (heq (beq_self_eq_true cIdx)).elim
        · exact hno' m' htl

private lemma nodup_clearDomBit {cIdx stIdx : Nat} {dom : List (Nat × Nat)} (hnd : domNodupKeys dom) :
    domNodupKeys (clearDomBit cIdx stIdx dom) := by
  have hmap : ∀ (d : List (Nat × Nat)), (clearDomBit cIdx stIdx d).map Prod.fst = d.map Prod.fst := by
    intro d
    induction d with
    | nil => rfl
    | cons hd tl ih =>
      rcases hd with ⟨c, m⟩
      simp only [clearDomBit]
      split_ifs <;> simp [ih]
  unfold domNodupKeys; rw [hmap dom]; exact hnd

private lemma nodup_filterDomAdj {adj : Nat → Nat → Nat → Nat} {cIdx stIdx : Nat}
    {dom : List (Nat × Nat)} (hnd : domNodupKeys dom) :
    domNodupKeys (filterDomAdj adj cIdx stIdx dom) := by
  have hmap : ∀ (d : List (Nat × Nat)), (filterDomAdj adj cIdx stIdx d).map Prod.fst = d.map Prod.fst := by
    intro d
    induction d with
    | nil => rfl
    | cons hd tl ih =>
      rcases hd with ⟨c, m⟩
      simp only [filterDomAdj, List.map_cons, ih]
  unfold domNodupKeys; rw [hmap dom]; exact hnd

/- Soundness of `checkRankTree` and `checkBranchChildren`. -/
mutual
theorem checkRankTree_sound (T : SepTuple) (adj : Nat → Nat → Nat → Nat)
    (profiles : Array (List (Nat × Nat))) (p : Fin 16 → Nat)
    (hp : profileValid T adj p)
    (hprof : ∀ pIdx < profiles.size,
      (∀ c idx, (c, idx) ∈ profiles[pIdx]! → ∃ hc : c < 16, idx = p ⟨c, hc⟩) → False) :
    ∀ (t : RankTree) (sel : List SelEntry) (selIdx dom : List (Nat × Nat)),
      domNodupKeys dom →
      stateMatchesProfile p sel selIdx dom →
      checkRankTree adj profiles sel selIdx dom t = true → False
  | .emptyDom cIdx, sel, selIdx, dom, _, hm, hchk => by
    simp only [checkRankTree] at hchk
    cases hfind : findDom dom cIdx with
    | none => rw [hfind] at hchk; simp at hchk
    | some m =>
      rw [hfind] at hchk
      cases m with
      | zero =>
        obtain ⟨hc, hbit⟩ := hm.2.2 cIdx 0 (findDom_mem_local hfind)
        simp at hbit
      | succ k => simp at hchk
  | .cert rows, sel, selIdx, dom, _, hm, hchk =>
    checkCert_sound T sel dom [] (selValid_of_matches hp hm) (domValid_of_matches hp hm)
      (fun _ h => by simp at h) rows hchk
  | .profile pIdx, sel, selIdx, dom, _, hm, hchk => by
    simp only [checkRankTree] at hchk
    split_ifs at hchk with hlt
    · have heq : profiles[pIdx]! = selIdx := beq_iff_eq.mp hchk
      exact hprof pIdx hlt (heq ▸ hm.2.1)
  | .acElim cIdx stIdx witCut next, sel, selIdx, dom, hnd, hm, hchk => by
    simp only [checkRankTree] at hchk
    by_cases hcond : cIdx < 16 ∧ witCut < 16 ∧ cIdx ≠ witCut
    · rcases hcond with ⟨hc16, hw16, hne⟩
      have hc : (cIdx < 16 && witCut < 16 && (cIdx != witCut)) = true := by
        simp [hc16, hw16, hne]
      rw [if_pos hc] at hchk
      cases hfind : findDom dom witCut with
      | none => rw [hfind] at hchk; simp at hchk
      | some wMask =>
        rw [hfind] at hchk; dsimp only at hchk
        split_ifs at hchk with hzero
        · have hz : (adj cIdx witCut stIdx &&& wMask) = 0 := beq_iff_eq.mp hzero
          have hne_p : p ⟨cIdx, hc16⟩ ≠ stIdx := by
            intro hpeq
            obtain ⟨_, hwbit⟩ := hm.2.2 witCut wMask (findDom_mem_local hfind)
            have hadj := hp.2 ⟨cIdx, hc16⟩ ⟨witCut, hw16⟩ (fun heq => hne (congrArg Fin.val heq))
            rw [hpeq] at hadj
            have hbit : Nat.testBit (adj cIdx witCut stIdx &&& wMask) (p ⟨witCut, hw16⟩) = true := by
              rw [Nat.testBit_and, hadj, hwbit]; rfl
            rw [hz] at hbit; simp at hbit
          refine checkRankTree_sound T adj profiles p hp hprof next sel selIdx
            (clearDomBit cIdx stIdx dom) (nodup_clearDomBit hnd) ?_ hchk
          refine ⟨hm.1, hm.2.1, ?_⟩
          intro c mask hmem
          rcases mem_clearDomBit_imp hmem with hold | ⟨rfl, m0, hm0, rfl⟩
          · exact hm.2.2 c mask hold
          · obtain ⟨_, hbit0⟩ := hm.2.2 c m0 hm0
            refine ⟨hc16, ?_⟩
            split_ifs with htb
            · rw [Nat.testBit_xor, hbit0]
              have hnot : Nat.testBit (1 <<< stIdx) (p ⟨c, hc16⟩) = false := by
                rw [Bool.eq_false_iff]; intro ht
                exact hne_p ((testBit_one_shiftLeft_iff stIdx _).mp ht)
              rw [hnot]; rfl
            · exact hbit0
    · have hc : (cIdx < 16 && witCut < 16 && (cIdx != witCut)) = false := by
        by_cases h1 : cIdx < 16
        · by_cases h2 : witCut < 16
          · by_cases h3 : cIdx = witCut
            · subst h3; simp [h1]
            · exact (hcond ⟨h1, h2, h3⟩).elim
          · simp [h1, h2]
        · simp [h1]
      rw [if_neg (by simp [hc])] at hchk; simp at hchk
  | .force cIdx stIdx next, sel, selIdx, dom, hnd, hm, hchk => by
    simp only [checkRankTree] at hchk
    split_ifs at hchk with hc16 hst
    · cases hfind : findDom dom cIdx with
      | none => rw [hfind] at hchk; simp at hchk
      | some mask =>
        rw [hfind] at hchk; dsimp only at hchk
        split_ifs at hchk with hmask
        · have hmeq : mask = 1 <<< stIdx := beq_iff_eq.mp hmask
          obtain ⟨_, hbit⟩ := hm.2.2 cIdx mask (findDom_mem_local hfind)
          rw [hmeq] at hbit
          have hpeq : p ⟨cIdx, hc16⟩ = stIdx := (testBit_one_shiftLeft_iff stIdx _).mp hbit
          obtain ⟨hnd', huniq⟩ := nodup_removeDom (cIdx := cIdx) hnd
          have hstep := step_matches hp hm hc16 huniq
          rw [hpeq] at hstep
          exact checkRankTree_sound T adj profiles p hp hprof next _ _ _
            (nodup_filterDomAdj hnd') hstep hchk
  | .branch cIdx children, sel, selIdx, dom, hnd, hm, hchk => by
    simp only [checkRankTree] at hchk
    split_ifs at hchk with hc16
    · cases hfind : findDom dom cIdx with
      | none => rw [hfind] at hchk; simp at hchk
      | some mask =>
        rw [hfind] at hchk
        obtain ⟨_, hbit⟩ := hm.2.2 cIdx mask (findDom_mem_local hfind)
        obtain ⟨hnd', huniq⟩ := nodup_removeDom (cIdx := cIdx) hnd
        exact checkBranchChildren_sound T adj profiles p hp hprof sel selIdx (removeDom cIdx dom)
          cIdx hc16 mask children 0 hnd' huniq
          ⟨hm.1, hm.2.1, fun c m hmem => hm.2.2 c m (mem_removeDom_imp hmem)⟩
          (fun h => by simp at h) hchk hbit

theorem checkBranchChildren_sound (T : SepTuple) (adj : Nat → Nat → Nat → Nat)
    (profiles : Array (List (Nat × Nat))) (p : Fin 16 → Nat)
    (hp : profileValid T adj p)
    (hprof : ∀ pIdx < profiles.size,
      (∀ c idx, (c, idx) ∈ profiles[pIdx]! → ∃ hc : c < 16, idx = p ⟨c, hc⟩) → False)
    (sel : List SelEntry) (selIdx domRem : List (Nat × Nat))
    (cIdx : Nat) (hc16 : cIdx < 16) (mask : Nat) :
    ∀ (children : List (Nat × RankTree)) (covered : Nat),
      domNodupKeys domRem →
      (∀ m, (cIdx, m) ∈ domRem → False) →
      (∀ c k J V, (c, k, J, V) ∈ sel →
        ∃ hc : c < 16, k = Kcuts[c]! ∧ J = (rootStates[c]!)[p ⟨c, hc⟩]!.1 ∧ V = (rootStates[c]!)[p ⟨c, hc⟩]!.2) ∧
      (∀ c idx, (c, idx) ∈ selIdx → ∃ hc : c < 16, idx = p ⟨c, hc⟩) ∧
      (∀ c m, (c, m) ∈ domRem → ∃ hc : c < 16, Nat.testBit m (p ⟨c, hc⟩) = true) →
      (Nat.testBit covered (p ⟨cIdx, hc16⟩) = true → False) →
      checkBranchChildren adj profiles sel selIdx domRem cIdx mask children covered = true →
      Nat.testBit mask (p ⟨cIdx, hc16⟩) = true → False
  | [], covered, _, _, _, hnotcov, hchk, hbit => by
    simp only [checkBranchChildren, beq_iff_eq] at hchk
    have htb : Nat.testBit (mask &&& covered) (p ⟨cIdx, hc16⟩) = true := by rw [hchk]; exact hbit
    rw [Nat.testBit_and, Bool.and_eq_true] at htb
    exact hnotcov htb.2
  | (stIdx, child) :: rest, covered, hnd, huniq, hm, hnotcov, hchk, hbit => by
    simp only [checkBranchChildren] at hchk
    split_ifs at hchk with hst hchild
    · by_cases hpeq : p ⟨cIdx, hc16⟩ = stIdx
      · have hstep : stateMatchesProfile p
            ((cIdx, Kcuts[cIdx]!, (rootStates[cIdx]!)[stIdx]!.1, (rootStates[cIdx]!)[stIdx]!.2) :: sel)
            ((cIdx, stIdx) :: selIdx)
            (filterDomAdj adj cIdx stIdx domRem) := by
          refine ⟨?_, ?_, ?_⟩
          · intro c k J V hmem
            rcases List.mem_cons.mp hmem with heq | htl
            · rcases heq with ⟨rfl, rfl, rfl, rfl⟩; exact ⟨hc16, rfl, by rw [hpeq], by rw [hpeq]⟩
            · exact hm.1 c k J V htl
          · intro c idx hmem
            rcases List.mem_cons.mp hmem with heq | htl
            · rcases heq with ⟨rfl, rfl⟩; exact ⟨hc16, hpeq.symm⟩
            · exact hm.2.1 c idx htl
          · intro l m hmem
            obtain ⟨m0, hm0, rfl⟩ := mem_filterDomAdj_imp hmem
            obtain ⟨hl16, hbit0⟩ := hm.2.2 l m0 hm0
            have hne : (⟨cIdx, hc16⟩ : Fin 16) ≠ ⟨l, hl16⟩ := by
              intro heq; have hcl : cIdx = l := congrArg Fin.val heq; subst hcl; exact huniq m0 hm0
            have hadj := hp.2 ⟨cIdx, hc16⟩ ⟨l, hl16⟩ hne
            rw [hpeq] at hadj
            refine ⟨hl16, ?_⟩
            rw [Nat.testBit_and, hbit0, hadj]; rfl
        exact checkRankTree_sound T adj profiles p hp hprof child _ _ _
          (nodup_filterDomAdj hnd) hstep hchild
      · refine checkBranchChildren_sound T adj profiles p hp hprof sel selIdx domRem cIdx hc16 mask
          rest (covered ||| (1 <<< stIdx)) hnd huniq hm ?_ hchk hbit
        intro htb
        rw [Nat.testBit_or, Bool.or_eq_true] at htb
        rcases htb with hold | hnew
        · exact hnotcov hold
        · exact hpeq ((testBit_one_shiftLeft_iff stIdx _).mp hnew)
end

end SubsetSums153
