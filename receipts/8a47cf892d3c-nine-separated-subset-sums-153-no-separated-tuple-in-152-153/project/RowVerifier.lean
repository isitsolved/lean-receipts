import FastTablesProof
import RootStates

open Finset BigOperators

namespace SubsetSums153

/-! ### Witness-guided row, LP certificate, and sign/rank proof-tree verifier -/

/-- All 512 bits set: `2^512 - 1`. -/
def ALL512 : Nat := (1 <<< 512) - 1

/-- Check `harper9Fast` matches `harper9Lit` on `0..512` (instant `decide +kernel`). -/
theorem harper9Fast_check :
    (List.range 513).all (fun k => harper9Fast k == harper9Lit[k]!) = true := by
  decide +kernel

lemma harper9Fast_eq (k : Nat) (hk : k ≤ 512) : harper9Fast k = harper9Table[k]! := by
  have h := List.all_eq_true.mp harper9Fast_check k (List.mem_range.mpr (by omega))
  rw [beq_iff_eq.mp h, harper9Lit_eq k]

/-- Active selection entry: `(cIdx, k, J, V)`. -/
abbrev SelEntry := Nat × Nat × Nat × Nat

/-- Lookup `(k, J, V)` by `cIdx` in `sel`. -/
def findSel : List SelEntry → Nat → Option (Nat × Nat × Nat)
  | [], _ => none
  | (c, k, J, V) :: rest, cIdx => if c == cIdx then some (k, J, V) else findSel rest cIdx

/-- Lookup `dom` bitmask by `cIdx`. -/
def findDom : List (Nat × Nat) → Nat → Option Nat
  | [], _ => none
  | (c, mask) :: rest, cIdx => if c == cIdx then some mask else findDom rest cIdx

/-- Soundness predicate for a selection list `sel`. -/
def selValid (T : SepTuple) (sel : List SelEntry) : Prop :=
  ∀ c k J V, (c, k, J, V) ∈ sel → 1 ≤ k ∧ k ≤ 512 ∧ realizes T k J V

/-- Soundness predicate for a remaining-domain list `dom` relative to `rootStates`. -/
def domValid (T : SepTuple) (dom : List (Nat × Nat)) : Prop :=
  ∀ c mask, (c, mask) ∈ dom →
    c < 16 ∧ 1 ≤ Kcuts[c]! ∧ Kcuts[c]! ≤ 512 ∧
    ∃ idx < (rootStates[c]!).size,
      Nat.testBit mask idx = true ∧
      realizes T Kcuts[c]! (rootStates[c]!)[idx]!.1 (rootStates[c]!)[idx]!.2

/- Proof term for a rank lower bound `rk T m ≥ v` or upper bound `rk T m ≤ v`. -/
mutual
inductive LoProof where
  | base
  | prefixOut (cIdx : Nat)
  | refl (p : HiProof)
  | edge (i : Nat) (p : LoProof)
  | hallLo (a b : Nat) (pSelf : LoProof) (witnesses : List (Nat × LoProof × HiProof))
  | domLo (a : Nat) (witnesses : List (Nat × LoProof))

inductive HiProof where
  | base
  | prefixIn (cIdx : Nat)
  | nbrIn (cIdx : Nat)
  | refl (p : LoProof)
  | edge (i : Nat) (p : HiProof)
  | hallHi (a b : Nat) (pSelf : HiProof) (witnesses : List (Nat × LoProof × HiProof))
  | domHi (b : Nat) (witnesses : List (Nat × HiProof))
end

/- Evaluate `LoProof` / `HiProof` in pure `Nat` (kernel-reducible). -/
mutual
def evalLo (sel : List SelEntry) (m : Nat) : LoProof → Option Nat
  | .base => if m < 512 then some (popBits 64 (pre9Fast m)) else none
  | .prefixOut cIdx =>
    if m < 512 then
      match findSel sel cIdx with
      | some (k, J, _) =>
        if !(Nat.testBit J m) then some (k + popBits 64 (pre9Fast m &&& (ALL512 ^^^ J)))
        else none
      | none => none
    else none
  | .refl p =>
    if m < 512 then
      match evalHi sel (511 - m) p with
      | some h => if h ≤ 512 then some (513 - h) else none
      | none => none
    else none
  | .edge i p =>
    if m < 512 && i < 9 && !(Nat.testBit m i) then
      match evalLo sel (m + (1 <<< i)) p with
      | some v => some (v - (144 + i))
      | none => none
    else none
  | .hallLo a b pSelf ws =>
    if m < 512 && 1 ≤ a && a ≤ b && b ≤ 512 then
      match evalLo sel m pSelf with
      | some vSelf =>
        if a ≤ vSelf then
          match checkHallList sel a b 0 ws with
          | some seen =>
            if popBits 64 seen == b - a + 1 && !(Nat.testBit seen m) then some (b + 1)
            else none
          | none => none
        else none
      | none => none
    else none
  | .domLo a ws =>
    if m < 512 && 1 ≤ a then
      match checkDomLoList sel a (pre9Fast m) 0 ws with
      | some seen =>
        let cnt := popBits 64 seen
        if cnt ≥ 1 then some (a + cnt - 1) else none
      | none => none
    else none

def evalHi (sel : List SelEntry) (m : Nat) : HiProof → Option Nat
  | .base => if m < 512 then some (513 - popBits 64 (suc9Fast m)) else none
  | .prefixIn cIdx =>
    if m < 512 then
      match findSel sel cIdx with
      | some (k, J, _) =>
        if Nat.testBit J m then some (k + 1 - popBits 64 (suc9Fast m &&& J))
        else none
      | none => none
    else none
  | .nbrIn cIdx =>
    if m < 512 then
      match findSel sel cIdx with
      | some (k, _, V) =>
        if Nat.testBit V m then some (k + 152 - popBits 64 (suc9Fast m &&& V))
        else none
      | none => none
    else none
  | .refl p =>
    if m < 512 then
      match evalLo sel (511 - m) p with
      | some l => if 1 ≤ l then some (513 - l) else none
      | none => none
    else none
  | .edge i p =>
    if m < 512 && i < 9 && Nat.testBit m i then
      match evalHi sel (m - (1 <<< i)) p with
      | some h => some (h + (144 + i))
      | none => none
    else none
  | .hallHi a b pSelf ws =>
    if m < 512 && 1 ≤ a && a ≤ b && b ≤ 512 then
      match evalHi sel m pSelf with
      | some vSelf =>
        if vSelf ≤ b then
          match checkHallList sel a b 0 ws with
          | some seen =>
            if popBits 64 seen == b - a + 1 && !(Nat.testBit seen m) then some (a - 1)
            else none
          | none => none
        else none
      | none => none
    else none
  | .domHi b ws =>
    if m < 512 && b ≤ 512 then
      match checkDomHiList sel b (suc9Fast m) 0 ws with
      | some seen =>
        let cnt := popBits 64 seen
        if cnt ≥ 1 then some (b + 1 - cnt) else none
      | none => none
    else none

def checkHallList (sel : List SelEntry) (a b seen : Nat) :
    List (Nat × LoProof × HiProof) → Option Nat
  | [] => some seen
  | (x, pl, ph) :: rest =>
    if x < 512 && !(Nat.testBit seen x) then
      match evalLo sel x pl, evalHi sel x ph with
      | some vl, some vh =>
        if a ≤ vl && vh ≤ b then checkHallList sel a b (seen ||| (1 <<< x)) rest
        else none
      | _, _ => none
    else none

def checkDomLoList (sel : List SelEntry) (a preM seen : Nat) :
    List (Nat × LoProof) → Option Nat
  | [] => some seen
  | (x, pl) :: rest =>
    if x < 512 && !(Nat.testBit seen x) && Nat.testBit preM x then
      match evalLo sel x pl with
      | some vl => if a ≤ vl then checkDomLoList sel a preM (seen ||| (1 <<< x)) rest else none
      | none => none
    else none

def checkDomHiList (sel : List SelEntry) (b sucM seen : Nat) :
    List (Nat × HiProof) → Option Nat
  | [] => some seen
  | (x, ph) :: rest =>
    if x < 512 && !(Nat.testBit seen x) && Nat.testBit sucM x then
      match evalHi sel x ph with
      | some vh => if vh ≤ b then checkDomHiList sel b sucM (seen ||| (1 <<< x)) rest else none
      | none => none
    else none
end

/-! ### Soundness of `evalLo` and `evalHi` -/

private lemma findSel_mem {sel : List SelEntry} {cIdx k J V : Nat}
    (h : findSel sel cIdx = some (k, J, V)) : (cIdx, k, J, V) ∈ sel := by
  induction sel with
  | nil => simp [findSel] at h
  | cons hd tl ih =>
    rcases hd with ⟨c, k', J', V'⟩
    simp only [findSel] at h
    by_cases hc : c = cIdx
    · subst hc; simp at h; rcases h with ⟨rfl, rfl, rfl⟩; exact List.Mem.head _
    · have hne : (c == cIdx) = false := beq_false_of_ne hc
      rw [hne] at h; simp at h; exact List.Mem.tail _ (ih h)

private lemma findDom_mem {dom : List (Nat × Nat)} {cIdx mask : Nat}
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

private lemma testBit_ALL512 (i : Nat) (hi : i < 512) : Nat.testBit ALL512 i = true := by
  unfold ALL512
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hi

private lemma card_image_rk_le_Icc (T : SepTuple) (S : Finset (Fin 512)) (a b : Nat)
    (hsub : ∀ x ∈ S, a ≤ rk T x ∧ rk T x ≤ b) :
    S.card ≤ b + 1 - a := by
  have himg : S.image (rk T) ⊆ Finset.Icc a b := by
    intro r hr
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hr
    exact Finset.mem_Icc.mpr (hsub x hx)
  have hle := card_le_card himg
  rw [card_image_of_injective S (rk_injective T), Nat.card_Icc] at hle
  exact hle

private lemma rk_not_mem_Icc_of_hall (T : SepTuple) (S : Finset (Fin 512)) (a b : Nat)
    (hab : a ≤ b) (hcard : S.card = b - a + 1)
    (hsub : ∀ x ∈ S, a ≤ rk T x ∧ rk T x ≤ b)
    (m : Fin 512) (hm : m ∉ S) :
    rk T m < a ∨ b < rk T m := by
  have himg : S.image (rk T) ⊆ Finset.Icc a b := by
    intro r hr
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hr
    exact Finset.mem_Icc.mpr (hsub x hx)
  have heq : S.image (rk T) = Finset.Icc a b := by
    apply Finset.eq_of_subset_of_card_le himg
    rw [card_image_of_injective S (rk_injective T), Nat.card_Icc]
    omega
  by_contra h
  push_neg at h
  have hmem : rk T m ∈ Finset.Icc a b := Finset.mem_Icc.mpr h
  rw [← heq] at hmem
  obtain ⟨x, hx, hxeq⟩ := mem_image.mp hmem
  exact hm (rk_injective T hxeq ▸ hx)

private def bitsToFinset512 (s : Nat) : Finset (Fin 512) :=
  Finset.univ.filter (fun x : Fin 512 => Nat.testBit s x.val = true)

private lemma popBits_eq_card_bitsToFinset512 (s : Nat) (hs : s < 2 ^ 512) :
    popBits 64 s = (bitsToFinset512 s).card :=
  popBits_eq_card 9 64 (by norm_num) s hs

private lemma realizes_testBit_J (T : SepTuple) {k J V : Nat} (hreal : realizes T k J V)
    (x : Fin 512) : Nat.testBit J x.val = true ↔ rk T x ≤ k := by
  rw [← hreal.1, prefixBits, testBit_finset512ToBits]
  simp [prefixSet]

private lemma rk_lo_of_base (T : SepTuple) (m : Fin 512) :
    popBits 64 (pre9Fast m.val) ≤ rk T m := by
  rw [popBits_eq_card_bitsToFinset512 _ (pre9Fast_lt m)]
  have hsub : ∀ x ∈ bitsToFinset512 (pre9Fast m.val), 1 ≤ rk T x ∧ rk T x ≤ rk T m := by
    intro x hx
    have htb : Nat.testBit (pre9Fast m.val) x.val = true := (mem_filter.mp hx).2
    rw [testBit_pre9Fast m x] at htb
    exact ⟨rk_pos T x, T.rk_mono_of_domLE htb⟩
  have h := card_image_rk_le_Icc T _ 1 (rk T m) hsub
  omega

private lemma rk_hi_of_base (T : SepTuple) (m : Fin 512) :
    rk T m ≤ 513 - popBits 64 (suc9Fast m.val) := by
  rw [popBits_eq_card_bitsToFinset512 _ (suc9Fast_lt m)]
  have hsub : ∀ x ∈ bitsToFinset512 (suc9Fast m.val), rk T m ≤ rk T x ∧ rk T x ≤ 512 := by
    intro x hx
    have htb : Nat.testBit (suc9Fast m.val) x.val = true := (mem_filter.mp hx).2
    rw [testBit_suc9Fast m x] at htb
    exact ⟨T.rk_mono_of_domLE htb, rk_le_512 T x⟩
  have h := card_image_rk_le_Icc T _ (rk T m) 512 hsub
  have hm := rk_le_512 T m
  omega

private lemma rk_lo_of_prefixOut (T : SepTuple) {k J V : Nat} (hreal : realizes T k J V)
    (m : Fin 512) (hmJ : Nat.testBit J m.val = false) :
    k + popBits 64 (pre9Fast m.val &&& (ALL512 ^^^ J)) ≤ rk T m := by
  have hlt : pre9Fast m.val &&& (ALL512 ^^^ J) < 2 ^ 512 :=
    Nat.lt_of_le_of_lt Nat.and_le_left (pre9Fast_lt m)
  rw [popBits_eq_card_bitsToFinset512 _ hlt]
  have hsub : ∀ x ∈ bitsToFinset512 (pre9Fast m.val &&& (ALL512 ^^^ J)),
      k + 1 ≤ rk T x ∧ rk T x ≤ rk T m := by
    intro x hx
    have htb := (mem_filter.mp hx).2
    rw [Nat.testBit_and, Bool.and_eq_true, testBit_pre9Fast m x, Nat.testBit_xor,
        testBit_ALL512 x.val x.isLt] at htb
    have hxJ : Nat.testBit J x.val = false := by
      cases h : Nat.testBit J x.val <;> simp_all
    have hgt : k < rk T x := by
      by_contra hnot
      have hle : rk T x ≤ k := Nat.le_of_not_lt hnot
      have ht := (realizes_testBit_J T hreal x).mpr hle
      rw [hxJ] at ht; exact Bool.false_ne_true ht
    exact ⟨by omega, T.rk_mono_of_domLE htb.1⟩
  have h := card_image_rk_le_Icc T _ (k + 1) (rk T m) hsub
  have hkm : k < rk T m := by
    by_contra hnot
    have hle : rk T m ≤ k := Nat.le_of_not_lt hnot
    have ht := (realizes_testBit_J T hreal m).mpr hle
    rw [hmJ] at ht; exact Bool.false_ne_true ht
  omega

private lemma rk_hi_of_prefixIn (T : SepTuple) {k J V : Nat} (hreal : realizes T k J V)
    (m : Fin 512) (hmJ : Nat.testBit J m.val = true) :
    rk T m ≤ k + 1 - popBits 64 (suc9Fast m.val &&& J) := by
  have hlt : suc9Fast m.val &&& J < 2 ^ 512 :=
    Nat.lt_of_le_of_lt Nat.and_le_left (suc9Fast_lt m)
  rw [popBits_eq_card_bitsToFinset512 _ hlt]
  have hsub : ∀ x ∈ bitsToFinset512 (suc9Fast m.val &&& J),
      rk T m ≤ rk T x ∧ rk T x ≤ k := by
    intro x hx
    have htb := (mem_filter.mp hx).2
    rw [Nat.testBit_and, Bool.and_eq_true, testBit_suc9Fast m x] at htb
    exact ⟨T.rk_mono_of_domLE htb.1, (realizes_testBit_J T hreal x).mp htb.2⟩
  have h := card_image_rk_le_Icc T _ (rk T m) k hsub
  have hmk : rk T m ≤ k := (realizes_testBit_J T hreal m).mp hmJ
  omega

private lemma rk_hi_of_nbrIn (T : SepTuple) {k J V : Nat} (hreal : realizes T k J V)
    (m : Fin 512) (hmV : Nat.testBit V m.val = true) :
    rk T m ≤ k + 152 - popBits 64 (suc9Fast m.val &&& V) := by
  have hlt : suc9Fast m.val &&& V < 2 ^ 512 :=
    Nat.lt_of_le_of_lt Nat.and_le_left (suc9Fast_lt m)
  rw [popBits_eq_card_bitsToFinset512 _ hlt]
  have hsub : ∀ x ∈ bitsToFinset512 (suc9Fast m.val &&& V),
      rk T m ≤ rk T x ∧ rk T x ≤ k + 151 := by
    intro x hx
    have htb := (mem_filter.mp hx).2
    rw [Nat.testBit_and, Bool.and_eq_true, testBit_suc9Fast m x] at htb
    exact ⟨T.rk_mono_of_domLE htb.1, hreal.2.2 x htb.2⟩
  have h := card_image_rk_le_Icc T _ (rk T m) (k + 151) hsub
  have hmk : rk T m ≤ k + 151 := hreal.2.2 m hmV
  omega

private lemma bit_or_lt_two_pow {a b n : Nat} (ha : a < 2 ^ n) (hb : b < 2 ^ n) :
    a ||| b < 2 ^ n :=
  Nat.or_lt_two_pow ha hb

private lemma one_shiftLeft_lt_512 {x : Nat} (hx : x < 512) : (1 <<< x) < 2 ^ 512 := by
  rw [Nat.shiftLeft_eq, one_mul]
  exact Nat.pow_lt_pow_right (by omega : 1 < 2) hx

private lemma testBit_one_shiftLeft_eq (x y : Nat) :
    Nat.testBit (1 <<< x) y = true ↔ y = x := by
  rw [Nat.testBit_shiftLeft]
  by_cases h : y = x
  · subst h; simp
  · by_cases hle : x ≤ y
    · cases hk : y - x with
      | zero => omega
      | succ k => simp [hle, Nat.testBit_succ, h]
    · simp [hle, h]

private lemma zero_lt_two_pow_512 : (0 : Nat) < 2 ^ 512 := Nat.two_pow_pos 512

/- Mutual soundness theorems for `evalLo`, `evalHi`, and Hall/dominance list checkers. -/
mutual
theorem evalLo_sound (T : SepTuple) (sel : List SelEntry) (hsel : selValid T sel)
    (m v : Nat) : ∀ (p : LoProof), evalLo sel m p = some v → ∃ hm : m < 512, v ≤ rk T ⟨m, hm⟩
  | .base, h => by
    simp only [evalLo] at h
    split_ifs at h with hm
    · injection h with hv; subst hv
      exact ⟨hm, rk_lo_of_base T ⟨m, hm⟩⟩
  | .prefixOut cIdx, h => by
    simp only [evalLo] at h
    split_ifs at h with hm
    · cases hfind : findSel sel cIdx with
      | none => rw [hfind] at h; simp at h
      | some val =>
        rcases val with ⟨k, J, V⟩
        rw [hfind] at h
        dsimp only at h
        have hreal := (hsel cIdx k J V (findSel_mem hfind)).2.2
        cases hJ : Nat.testBit J m with
        | true => rw [hJ] at h; simp at h
        | false =>
          rw [hJ] at h; simp only [Bool.not_false, ↓reduceIte, Option.some.injEq] at h
          subst h
          exact ⟨hm, rk_lo_of_prefixOut T hreal ⟨m, hm⟩ hJ⟩
  | .refl p, h => by
    simp only [evalLo] at h
    split_ifs at h with hm
    · cases hev : evalHi sel (511 - m) p with
      | none => rw [hev] at h; simp at h
      | some hi =>
        rw [hev] at h
        dsimp only at h
        split_ifs at h with hle
        · injection h with hv; subst hv
          obtain ⟨hcm, hhi⟩ := evalHi_sound T sel hsel (511 - m) hi p hev
          have hcomp := rk_complMask T ⟨m, hm⟩
          have hcm_eq : complMask ⟨m, hm⟩ = ⟨511 - m, hcm⟩ := Fin.ext rfl
          rw [hcm_eq] at hcomp
          exact ⟨hm, by omega⟩
  | .edge i p, h => by
    simp only [evalLo] at h
    by_cases hcond : m < 512 ∧ i < 9 ∧ Nat.testBit m i = false
    · rcases hcond with ⟨hm, hi, hbit⟩
      have hc : (m < 512 && i < 9 && !(Nat.testBit m i)) = true := by simp [hm, hi, hbit]
      rw [if_pos hc] at h
      cases hev : evalLo sel (m + (1 <<< i)) p with
      | none => rw [hev] at h; simp at h
      | some vl =>
        rw [hev] at h; injection h with hv; subst hv
        obtain ⟨hm', hvl⟩ := evalLo_sound T sel hsel (m + (1 <<< i)) vl p hev
        have hedge := rk_add_bit_le T ⟨m, hm⟩ ⟨i, hi⟩ hbit
        have hstep_eq : (⟨m + 2 ^ i, by
            have hlt : m + (1 <<< i) < 512 := hm'
            rw [Nat.shiftLeft_eq, one_mul] at hlt; exact hlt⟩ : Fin 512) = ⟨m + (1 <<< i), hm'⟩ := by
          apply Fin.ext; simp [Nat.shiftLeft_eq]
        rw [hstep_eq] at hedge
        change rk T ⟨m + (1 <<< i), hm'⟩ ≤ rk T ⟨m, hm⟩ + 144 + i at hedge
        exact ⟨hm, by omega⟩
    · have hc : (m < 512 && i < 9 && !(Nat.testBit m i)) = false := by
        cases htb : Nat.testBit m i
        · by_cases h1 : m < 512
          · by_cases h2 : i < 9
            · exact (hcond ⟨h1, h2, htb⟩).elim
            · simp [h1, h2]
          · simp [h1]
        · simp
      rw [if_neg (by simp [hc])] at h; simp at h
  | .hallLo a b pSelf ws, h => by
    simp only [evalLo] at h
    by_cases hcond : m < 512 ∧ 1 ≤ a ∧ a ≤ b ∧ b ≤ 512
    · rcases hcond with ⟨hm, ha1, hab, hb512⟩
      have hc : (m < 512 && 1 ≤ a && a ≤ b && b ≤ 512) = true := by simp [hm, ha1, hab, hb512]
      rw [if_pos hc] at h
      cases hev : evalLo sel m pSelf with
      | none => rw [hev] at h; simp at h
      | some vSelf =>
        rw [hev] at h; dsimp only at h
        split_ifs at h with hself
        · cases hch : checkHallList sel a b 0 ws with
          | none => rw [hch] at h; simp at h
          | some seen =>
            rw [hch] at h; dsimp only at h
            by_cases hok : popBits 64 seen = b - a + 1 ∧ Nat.testBit seen m = false
            · have hc2 : (popBits 64 seen == b - a + 1 && !(Nat.testBit seen m)) = true := by
                simp [hok.1, hok.2]
              rw [if_pos hc2] at h; injection h with hv; subst hv
              obtain ⟨_, hvSelf⟩ := evalLo_sound T sel hsel m vSelf pSelf hev
              obtain ⟨hseen_lt, hseen_bnd⟩ := checkHallList_sound T sel hsel a b 0 seen ws
                zero_lt_two_pow_512 (fun x hx => by simp at hx) hch
              have hcard : (bitsToFinset512 seen).card = b - a + 1 := by
                rw [← popBits_eq_card_bitsToFinset512 seen hseen_lt]; exact hok.1
              have hnotmem : (⟨m, hm⟩ : Fin 512) ∉ bitsToFinset512 seen := by
                simp [bitsToFinset512, hok.2]
              have hhall := rk_not_mem_Icc_of_hall T (bitsToFinset512 seen) a b hab hcard
                (fun x hx => hseen_bnd x (mem_filter.mp hx).2) ⟨m, hm⟩ hnotmem
              exact ⟨hm, by omega⟩
            · have hc2 : (popBits 64 seen == b - a + 1 && !(Nat.testBit seen m)) = false := by
                cases htb : Nat.testBit seen m
                · have hne : popBits 64 seen ≠ b - a + 1 := fun heq => hok ⟨heq, htb⟩
                  simp [hne]
                · simp
              rw [if_neg (by simp [hc2])] at h; simp at h
    · have hc : (m < 512 && 1 ≤ a && a ≤ b && b ≤ 512) = false := by
        by_cases h1 : m < 512
        · by_cases h2 : 1 ≤ a
          · by_cases h3 : a ≤ b
            · by_cases h4 : b ≤ 512
              · exact (hcond ⟨h1, h2, h3, h4⟩).elim
              · simp [h1, h2, h3, h4]
            · simp [h1, h2, h3]
          · simp [h1, h2]
        · simp [h1]
      rw [if_neg (by simp [hc])] at h; simp at h
  | .domLo a ws, h => by
    simp only [evalLo] at h
    by_cases hcond : m < 512 ∧ 1 ≤ a
    · rcases hcond with ⟨hm, ha1⟩
      have hc : (m < 512 && 1 ≤ a) = true := by simp [hm, ha1]
      rw [if_pos hc] at h
      cases hch : checkDomLoList sel a (pre9Fast m) 0 ws with
      | none => rw [hch] at h; simp at h
      | some seen =>
        rw [hch] at h; dsimp only at h
        split_ifs at h with hcnt
        · injection h with hv; subst hv
          obtain ⟨hseen_lt, hseen_bnd⟩ := checkDomLoList_sound T sel hsel a m 0 seen ws
            hm zero_lt_two_pow_512 (fun x hx => by simp at hx) hch
          rw [popBits_eq_card_bitsToFinset512 seen hseen_lt] at hcnt ⊢
          have hsub : ∀ x ∈ bitsToFinset512 seen, a ≤ rk T x ∧ rk T x ≤ rk T ⟨m, hm⟩ := by
            intro x hx
            obtain ⟨hlo, hdom⟩ := hseen_bnd x (mem_filter.mp hx).2
            exact ⟨hlo, T.rk_mono_of_domLE hdom⟩
          have hle := card_image_rk_le_Icc T (bitsToFinset512 seen) a (rk T ⟨m, hm⟩) hsub
          exact ⟨hm, by omega⟩
    · have hc : (m < 512 && 1 ≤ a) = false := by
        by_cases h1 : m < 512
        · by_cases h2 : 1 ≤ a
          · exact (hcond ⟨h1, h2⟩).elim
          · simp [h1, h2]
        · simp [h1]
      rw [if_neg (by simp [hc])] at h; simp at h

theorem evalHi_sound (T : SepTuple) (sel : List SelEntry) (hsel : selValid T sel)
    (m v : Nat) : ∀ (p : HiProof), evalHi sel m p = some v → ∃ hm : m < 512, rk T ⟨m, hm⟩ ≤ v
  | .base, h => by
    simp only [evalHi] at h
    split_ifs at h with hm
    · injection h with hv; subst hv
      exact ⟨hm, rk_hi_of_base T ⟨m, hm⟩⟩
  | .prefixIn cIdx, h => by
    simp only [evalHi] at h
    split_ifs at h with hm
    · cases hfind : findSel sel cIdx with
      | none => rw [hfind] at h; simp at h
      | some val =>
        rcases val with ⟨k, J, V⟩
        rw [hfind] at h; dsimp only at h
        have hreal := (hsel cIdx k J V (findSel_mem hfind)).2.2
        cases hJ : Nat.testBit J m with
        | false => rw [hJ] at h; simp at h
        | true =>
          rw [hJ] at h; simp only [↓reduceIte, Option.some.injEq] at h
          subst h
          exact ⟨hm, rk_hi_of_prefixIn T hreal ⟨m, hm⟩ hJ⟩
  | .nbrIn cIdx, h => by
    simp only [evalHi] at h
    split_ifs at h with hm
    · cases hfind : findSel sel cIdx with
      | none => rw [hfind] at h; simp at h
      | some val =>
        rcases val with ⟨k, J, V⟩
        rw [hfind] at h; dsimp only at h
        have hreal := (hsel cIdx k J V (findSel_mem hfind)).2.2
        cases hV : Nat.testBit V m with
        | false => rw [hV] at h; simp at h
        | true =>
          rw [hV] at h; simp only [↓reduceIte, Option.some.injEq] at h
          subst h
          exact ⟨hm, rk_hi_of_nbrIn T hreal ⟨m, hm⟩ hV⟩
  | .refl p, h => by
    simp only [evalHi] at h
    split_ifs at h with hm
    · cases hev : evalLo sel (511 - m) p with
      | none => rw [hev] at h; simp at h
      | some lo =>
        rw [hev] at h; dsimp only at h
        split_ifs at h with hle
        · injection h with hv; subst hv
          obtain ⟨hcm, hlo⟩ := evalLo_sound T sel hsel (511 - m) lo p hev
          have hcomp := rk_complMask T ⟨m, hm⟩
          have hcm_eq : complMask ⟨m, hm⟩ = ⟨511 - m, hcm⟩ := Fin.ext rfl
          rw [hcm_eq] at hcomp
          exact ⟨hm, by omega⟩
  | .edge i p, h => by
    simp only [evalHi] at h
    by_cases hcond : m < 512 ∧ i < 9 ∧ Nat.testBit m i = true
    · rcases hcond with ⟨hm, hi, hbit⟩
      have hc : (m < 512 && i < 9 && Nat.testBit m i) = true := by simp [hm, hi, hbit]
      rw [if_pos hc] at h
      cases hev : evalHi sel (m - (1 <<< i)) p with
      | none => rw [hev] at h; simp at h
      | some vh =>
        rw [hev] at h; injection h with hv; subst hv
        obtain ⟨hm', hvh⟩ := evalHi_sound T sel hsel (m - (1 <<< i)) vh p hev
        have hpow : 2 ^ i ≤ m := by
          by_contra hnot
          have hlt : m < 2 ^ i := Nat.lt_of_not_ge hnot
          rw [Nat.testBit_lt_two_pow hlt] at hbit; exact Bool.false_ne_true hbit
        have hbit0 : Nat.testBit (m - (1 <<< i)) i = false := by
          have hsub : m - (1 <<< i) = m ^^^ (1 <<< i) := by
            have hadd : (m ^^^ (1 <<< i)) + 2 ^ i = m := by
              apply Nat.eq_of_testBit_eq; intro k
              have hfk : Nat.testBit (m ^^^ (1 <<< i)) i = false := by
                rw [Nat.testBit_xor, hbit, (testBit_one_shiftLeft_eq i i).mpr rfl]; rfl
              rw [testBit_add_two_pow_of_false _ i k hfk, Nat.testBit_xor]
              by_cases hki : k = i
              · subst hki; simp [hbit, (testBit_one_shiftLeft_eq k k).mpr rfl]
              · have hf : Nat.testBit (1 <<< i) k = false := by
                  rw [Bool.eq_false_iff]; intro ht; exact hki ((testBit_one_shiftLeft_eq i k).mp ht)
                simp [hki, hf]
            rw [Nat.shiftLeft_eq, one_mul] at hadd ⊢; omega
          rw [hsub, Nat.testBit_xor, hbit, (testBit_one_shiftLeft_eq i i).mpr rfl]; rfl
        have hedge := rk_add_bit_le T ⟨m - (1 <<< i), hm'⟩ ⟨i, hi⟩ hbit0
        have hmeq : (⟨m - (1 <<< i) + 2 ^ i, by rw [Nat.shiftLeft_eq, one_mul]; omega⟩ : Fin 512) = ⟨m, hm⟩ := by
          apply Fin.ext; dsimp only; rw [Nat.shiftLeft_eq, one_mul]; omega
        rw [hmeq] at hedge
        change rk T ⟨m, hm⟩ ≤ rk T ⟨m - (1 <<< i), hm'⟩ + 144 + i at hedge
        exact ⟨hm, by omega⟩
    · have hc : (m < 512 && i < 9 && Nat.testBit m i) = false := by
        cases htb : Nat.testBit m i
        · simp
        · by_cases h1 : m < 512
          · by_cases h2 : i < 9
            · exact (hcond ⟨h1, h2, htb⟩).elim
            · simp [h1, h2]
          · simp [h1]
      rw [if_neg (by simp [hc])] at h; simp at h
  | .hallHi a b pSelf ws, h => by
    simp only [evalHi] at h
    by_cases hcond : m < 512 ∧ 1 ≤ a ∧ a ≤ b ∧ b ≤ 512
    · rcases hcond with ⟨hm, ha1, hab, hb512⟩
      have hc : (m < 512 && 1 ≤ a && a ≤ b && b ≤ 512) = true := by simp [hm, ha1, hab, hb512]
      rw [if_pos hc] at h
      cases hev : evalHi sel m pSelf with
      | none => rw [hev] at h; simp at h
      | some vSelf =>
        rw [hev] at h; dsimp only at h
        split_ifs at h with hself
        · cases hch : checkHallList sel a b 0 ws with
          | none => rw [hch] at h; simp at h
          | some seen =>
            rw [hch] at h; dsimp only at h
            by_cases hok : popBits 64 seen = b - a + 1 ∧ Nat.testBit seen m = false
            · have hc2 : (popBits 64 seen == b - a + 1 && !(Nat.testBit seen m)) = true := by
                simp [hok.1, hok.2]
              rw [if_pos hc2] at h; injection h with hv; subst hv
              obtain ⟨_, hvSelf⟩ := evalHi_sound T sel hsel m vSelf pSelf hev
              obtain ⟨hseen_lt, hseen_bnd⟩ := checkHallList_sound T sel hsel a b 0 seen ws
                zero_lt_two_pow_512 (fun x hx => by simp at hx) hch
              have hcard : (bitsToFinset512 seen).card = b - a + 1 := by
                rw [← popBits_eq_card_bitsToFinset512 seen hseen_lt]; exact hok.1
              have hnotmem : (⟨m, hm⟩ : Fin 512) ∉ bitsToFinset512 seen := by
                simp [bitsToFinset512, hok.2]
              have hhall := rk_not_mem_Icc_of_hall T (bitsToFinset512 seen) a b hab hcard
                (fun x hx => hseen_bnd x (mem_filter.mp hx).2) ⟨m, hm⟩ hnotmem
              exact ⟨hm, by omega⟩
            · have hc2 : (popBits 64 seen == b - a + 1 && !(Nat.testBit seen m)) = false := by
                cases htb : Nat.testBit seen m
                · have hne : popBits 64 seen ≠ b - a + 1 := fun heq => hok ⟨heq, htb⟩
                  simp [hne]
                · simp
              rw [if_neg (by simp [hc2])] at h; simp at h
    · have hc : (m < 512 && 1 ≤ a && a ≤ b && b ≤ 512) = false := by
        by_cases h1 : m < 512
        · by_cases h2 : 1 ≤ a
          · by_cases h3 : a ≤ b
            · by_cases h4 : b ≤ 512
              · exact (hcond ⟨h1, h2, h3, h4⟩).elim
              · simp [h1, h2, h3, h4]
            · simp [h1, h2, h3]
          · simp [h1, h2]
        · simp [h1]
      rw [if_neg (by simp [hc])] at h; simp at h
  | .domHi b ws, h => by
    simp only [evalHi] at h
    by_cases hcond : m < 512 ∧ b ≤ 512
    · rcases hcond with ⟨hm, hb512⟩
      have hc : (m < 512 && b ≤ 512) = true := by simp [hm, hb512]
      rw [if_pos hc] at h
      cases hch : checkDomHiList sel b (suc9Fast m) 0 ws with
      | none => rw [hch] at h; simp at h
      | some seen =>
        rw [hch] at h; dsimp only at h
        split_ifs at h with hcnt
        · injection h with hv; subst hv
          obtain ⟨hseen_lt, hseen_bnd⟩ := checkDomHiList_sound T sel hsel b m 0 seen ws
            hm zero_lt_two_pow_512 (fun x hx => by simp at hx) hch
          rw [popBits_eq_card_bitsToFinset512 seen hseen_lt] at hcnt ⊢
          have hsub : ∀ x ∈ bitsToFinset512 seen, rk T ⟨m, hm⟩ ≤ rk T x ∧ rk T x ≤ b := by
            intro x hx
            obtain ⟨hhi, hdom⟩ := hseen_bnd x (mem_filter.mp hx).2
            exact ⟨T.rk_mono_of_domLE hdom, hhi⟩
          have hle := card_image_rk_le_Icc T (bitsToFinset512 seen) (rk T ⟨m, hm⟩) b hsub
          exact ⟨hm, by omega⟩
    · have hc : (m < 512 && b ≤ 512) = false := by
        by_cases h1 : m < 512
        · by_cases h2 : b ≤ 512
          · exact (hcond ⟨h1, h2⟩).elim
          · simp [h1, h2]
        · simp [h1]
      rw [if_neg (by simp [hc])] at h; simp at h

theorem checkHallList_sound (T : SepTuple) (sel : List SelEntry) (hsel : selValid T sel)
    (a b seen seen' : Nat) :
    ∀ (ws : List (Nat × LoProof × HiProof)),
      seen < 2 ^ 512 →
      (∀ x : Fin 512, Nat.testBit seen x.val = true → a ≤ rk T x ∧ rk T x ≤ b) →
      checkHallList sel a b seen ws = some seen' →
      seen' < 2 ^ 512 ∧
      ∀ x : Fin 512, Nat.testBit seen' x.val = true → a ≤ rk T x ∧ rk T x ≤ b
  | [], hlt, hbnd, h => by
    simp only [checkHallList, Option.some.injEq] at h; subst h; exact ⟨hlt, hbnd⟩
  | (x, pl, ph) :: rest, hlt, hbnd, h => by
    simp only [checkHallList] at h
    by_cases hcond : x < 512 ∧ Nat.testBit seen x = false
    · rcases hcond with ⟨hx512, hxnot⟩
      have hc : (x < 512 && !(Nat.testBit seen x)) = true := by simp [hx512, hxnot]
      rw [if_pos hc] at h
      cases hl : evalLo sel x pl with
      | none => rw [hl] at h; simp at h
      | some vl =>
        cases hh : evalHi sel x ph with
        | none => rw [hl, hh] at h; simp at h
        | some vh =>
          rw [hl, hh] at h; dsimp only at h
          by_cases hab : a ≤ vl ∧ vh ≤ b
          · have hc2 : (a ≤ vl && vh ≤ b) = true := by simp [hab.1, hab.2]
            rw [if_pos hc2] at h
            obtain ⟨_, hvl⟩ := evalLo_sound T sel hsel x vl pl hl
            obtain ⟨_, hvh⟩ := evalHi_sound T sel hsel x vh ph hh
            refine checkHallList_sound T sel hsel a b (seen ||| (1 <<< x)) seen' rest
              (bit_or_lt_two_pow hlt (one_shiftLeft_lt_512 hx512)) ?_ h
            intro y hy
            rw [Nat.testBit_or, Bool.or_eq_true] at hy
            rcases hy with hy1 | hy2
            · exact hbnd y hy1
            · have hyx : y = ⟨x, hx512⟩ := Fin.ext ((testBit_one_shiftLeft_eq x y.val).mp hy2)
              subst hyx; exact ⟨by omega, by omega⟩
          · have hc2 : (a ≤ vl && vh ≤ b) = false := by
              by_cases h1 : a ≤ vl
              · by_cases h2 : vh ≤ b
                · exact (hab ⟨h1, h2⟩).elim
                · simp [h1, h2]
              · simp [h1]
            rw [if_neg (by simp [hc2])] at h; simp at h
    · have hc : (x < 512 && !(Nat.testBit seen x)) = false := by
        cases htb : Nat.testBit seen x
        · by_cases h1 : x < 512
          · exact (hcond ⟨h1, htb⟩).elim
          · simp [h1]
        · simp
      rw [if_neg (by simp [hc])] at h; simp at h

theorem checkDomLoList_sound (T : SepTuple) (sel : List SelEntry) (hsel : selValid T sel)
    (a m seen seen' : Nat) :
    ∀ (ws : List (Nat × LoProof)),
      m < 512 → seen < 2 ^ 512 →
      (∀ x : Fin 512, Nat.testBit seen x.val = true → a ≤ rk T x ∧ domLE x.val m = true) →
      checkDomLoList sel a (pre9Fast m) seen ws = some seen' →
      seen' < 2 ^ 512 ∧
      ∀ x : Fin 512, Nat.testBit seen' x.val = true → a ≤ rk T x ∧ domLE x.val m = true
  | [], _, hlt, hbnd, h => by
    simp only [checkDomLoList, Option.some.injEq] at h; subst h; exact ⟨hlt, hbnd⟩
  | (x, pl) :: rest, hm, hlt, hbnd, h => by
    simp only [checkDomLoList] at h
    by_cases hcond : x < 512 ∧ Nat.testBit seen x = false ∧ Nat.testBit (pre9Fast m) x = true
    · rcases hcond with ⟨hx512, hxnot, hxpre⟩
      have hc : (x < 512 && !(Nat.testBit seen x) && Nat.testBit (pre9Fast m) x) = true := by
        simp [hx512, hxnot, hxpre]
      rw [if_pos hc] at h
      cases hl : evalLo sel x pl with
      | none => rw [hl] at h; simp at h
      | some vl =>
        rw [hl] at h; dsimp only at h
        split_ifs at h with hle
        · obtain ⟨_, hvl⟩ := evalLo_sound T sel hsel x vl pl hl
          have hdom : domLE x m = true := by
            have := testBit_pre9Fast ⟨m, hm⟩ ⟨x, hx512⟩
            simp only [Fin.val_mk] at this; rw [← this]; exact hxpre
          refine checkDomLoList_sound T sel hsel a m (seen ||| (1 <<< x)) seen' rest hm
            (bit_or_lt_two_pow hlt (one_shiftLeft_lt_512 hx512)) ?_ h
          intro y hy
          rw [Nat.testBit_or, Bool.or_eq_true] at hy
          rcases hy with hy1 | hy2
          · exact hbnd y hy1
          · have hyx : y = ⟨x, hx512⟩ := Fin.ext ((testBit_one_shiftLeft_eq x y.val).mp hy2)
            subst hyx; exact ⟨by omega, hdom⟩
    · have hc : (x < 512 && !(Nat.testBit seen x) && Nat.testBit (pre9Fast m) x) = false := by
        cases htb1 : Nat.testBit seen x
        · cases htb2 : Nat.testBit (pre9Fast m) x
          · simp
          · by_cases h1 : x < 512
            · exact (hcond ⟨h1, htb1, htb2⟩).elim
            · simp [h1]
        · simp
      rw [if_neg (by simp [hc])] at h; simp at h

theorem checkDomHiList_sound (T : SepTuple) (sel : List SelEntry) (hsel : selValid T sel)
    (b m seen seen' : Nat) :
    ∀ (ws : List (Nat × HiProof)),
      m < 512 → seen < 2 ^ 512 →
      (∀ x : Fin 512, Nat.testBit seen x.val = true → rk T x ≤ b ∧ domLE m x.val = true) →
      checkDomHiList sel b (suc9Fast m) seen ws = some seen' →
      seen' < 2 ^ 512 ∧
      ∀ x : Fin 512, Nat.testBit seen' x.val = true → rk T x ≤ b ∧ domLE m x.val = true
  | [], _, hlt, hbnd, h => by
    simp only [checkDomHiList, Option.some.injEq] at h; subst h; exact ⟨hlt, hbnd⟩
  | (x, ph) :: rest, hm, hlt, hbnd, h => by
    simp only [checkDomHiList] at h
    by_cases hcond : x < 512 ∧ Nat.testBit seen x = false ∧ Nat.testBit (suc9Fast m) x = true
    · rcases hcond with ⟨hx512, hxnot, hxsuc⟩
      have hc : (x < 512 && !(Nat.testBit seen x) && Nat.testBit (suc9Fast m) x) = true := by
        simp [hx512, hxnot, hxsuc]
      rw [if_pos hc] at h
      cases hh : evalHi sel x ph with
      | none => rw [hh] at h; simp at h
      | some vh =>
        rw [hh] at h; dsimp only at h
        split_ifs at h with hle
        · obtain ⟨_, hvh⟩ := evalHi_sound T sel hsel x vh ph hh
          have hdom : domLE m x = true := by
            have := testBit_suc9Fast ⟨m, hm⟩ ⟨x, hx512⟩
            simp only [Fin.val_mk] at this; rw [← this]; exact hxsuc
          refine checkDomHiList_sound T sel hsel b m (seen ||| (1 <<< x)) seen' rest hm
            (bit_or_lt_two_pow hlt (one_shiftLeft_lt_512 hx512)) ?_ h
          intro y hy
          rw [Nat.testBit_or, Bool.or_eq_true] at hy
          rcases hy with hy1 | hy2
          · exact hbnd y hy1
          · have hyx : y = ⟨x, hx512⟩ := Fin.ext ((testBit_one_shiftLeft_eq x y.val).mp hy2)
            subst hyx; exact ⟨by omega, hdom⟩
    · have hc : (x < 512 && !(Nat.testBit seen x) && Nat.testBit (suc9Fast m) x) = false := by
        cases htb1 : Nat.testBit seen x
        · cases htb2 : Nat.testBit (suc9Fast m) x
          · simp
          · by_cases h1 : x < 512
            · exact (hcond ⟨h1, htb1, htb2⟩).elim
            · simp [h1]
        · simp
      rw [if_neg (by simp [hc])] at h; simp at h
end

/-! ### Ternary sign vectors and `RowProof` / `Cert` verification -/

/-- Decode ternary index `z ∈ 0..19682` to a `Vec9` in `{-1, 0, 1}^9`. -/
def ternaryVec (z : Nat) : Vec9 :=
  let d0 : Int := (z % 3 : Nat) - 1
  let z1 := z / 3
  let d1 : Int := (z1 % 3 : Nat) - 1
  let z2 := z1 / 3
  let d2 : Int := (z2 % 3 : Nat) - 1
  let z3 := z2 / 3
  let d3 : Int := (z3 % 3 : Nat) - 1
  let z4 := z3 / 3
  let d4 : Int := (z4 % 3 : Nat) - 1
  let z5 := z4 / 3
  let d5 : Int := (z5 % 3 : Nat) - 1
  let z6 := z5 / 3
  let d6 : Int := (z6 % 3 : Nat) - 1
  let z7 := z6 / 3
  let d7 : Int := (z7 % 3 : Nat) - 1
  let z8 := z7 / 3
  let d8 : Int := (z8 % 3 : Nat) - 1
  ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8⟩

private def vecGet (v : Vec9) (i : Fin 9) : Int :=
  match i.val with
  | 0 => v.v0 | 1 => v.v1 | 2 => v.v2 | 3 => v.v3 | 4 => v.v4
  | 5 => v.v5 | 6 => v.v6 | 7 => v.v7 | _ => v.v8

private lemma vecDotReal_eq_sum (v : Vec9) (x : Fin 9 → ℝ) :
    v.dotReal x = ∑ i : Fin 9, (vecGet v i : ℝ) * x i := by
  unfold Vec9.dotReal
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  change (v.v0 : ℝ) * x 0 + (v.v1 : ℝ) * x 1 + (v.v2 : ℝ) * x 2 + (v.v3 : ℝ) * x 3 +
    (v.v4 : ℝ) * x 4 + (v.v5 : ℝ) * x 5 + (v.v6 : ℝ) * x 6 + (v.v7 : ℝ) * x 7 + (v.v8 : ℝ) * x 8 =
    (v.v0 : ℝ) * x 0 + ((v.v1 : ℝ) * x 1 + ((v.v2 : ℝ) * x 2 + ((v.v3 : ℝ) * x 3 +
    ((v.v4 : ℝ) * x 4 + ((v.v5 : ℝ) * x 5 + ((v.v6 : ℝ) * x 6 + ((v.v7 : ℝ) * x 7 + (v.v8 : ℝ) * x 8)))))))
  ring

lemma ternaryVec_dichotomy (T : SepTuple) (z : Nat) (hz : z < 19683) (hne : z ≠ 9841) :
    rowHolds T.x (ternaryVec z) 1 ∨ rowHolds T.x (ternaryVec (19682 - z)) 1 := by
  set v := ternaryVec z
  set S : Finset (Fin 9) := Finset.univ.filter (fun i => vecGet v i = 1)
  set U : Finset (Fin 9) := Finset.univ.filter (fun i => vecGet v i = -1)
  have hentry : ∀ i : Fin 9, vecGet v i = -1 ∨ vecGet v i = 0 ∨ vecGet v i = 1 := by
    intro i; fin_cases i <;> simp only [v, ternaryVec, vecGet, Fin.val_mk] <;> omega
  have hsum : v.dotReal T.x = (∑ i ∈ S, T.x i) - (∑ i ∈ U, T.x i) := by
    rw [vecDotReal_eq_sum]
    have h1 : ∀ i : Fin 9, (vecGet v i : ℝ) * T.x i =
        (if vecGet v i = 1 then T.x i else 0) - (if vecGet v i = -1 then T.x i else 0) := by
      intro i
      rcases hentry i with h | h | h <;> simp [h]
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.sum_filter]
    rfl
  have hSU : S ≠ U := by
    intro heq
    have hall0 : ∀ i : Fin 9, vecGet v i = 0 := by
      intro i
      rcases hentry i with h | h | h
      · have hiU : i ∈ U := mem_filter.mpr ⟨mem_univ _, h⟩
        rw [← heq] at hiU
        have := (mem_filter.mp hiU).2; omega
      · exact h
      · have hiS : i ∈ S := mem_filter.mpr ⟨mem_univ _, h⟩
        rw [heq] at hiS
        have := (mem_filter.mp hiS).2; omega
    have h0 := hall0 0; have h1 := hall0 1; have h2 := hall0 2
    have h3 := hall0 3; have h4 := hall0 4; have h5 := hall0 5
    have h6 := hall0 6; have h7 := hall0 7; have h8 := hall0 8
    simp only [v, ternaryVec, vecGet, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk] at h0 h1 h2 h3 h4 h5 h6 h7 h8
    omega
  have hneg : ∀ i : Fin 9, vecGet (ternaryVec (19682 - z)) i = -vecGet v i := by
    intro i
    fin_cases i <;> simp only [v, ternaryVec, vecGet, Fin.val_mk] <;> omega
  have hdot_neg : (ternaryVec (19682 - z)).dotReal T.x = -v.dotReal T.x := by
    rw [vecDotReal_eq_sum, vecDotReal_eq_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro i _
    rw [hneg i]; push_cast; ring
  have hsep := T.hsep S U hSU
  rw [← hsum] at hsep
  unfold rowHolds
  rcases le_or_gt 0 (v.dotReal T.x) with hpos | hneg'
  · left; rw [abs_of_nonneg hpos] at hsep; simpa using hsep
  · right; rw [abs_of_neg hneg'] at hsep; rw [hdot_neg]; simpa using hsep

/-- Step vector `e_{i+1} - e_i` for `i < 8`. -/
def stepVec (i : Nat) : Vec9 :=
  match i with
  | 0 => ⟨-1, 1, 0, 0, 0, 0, 0, 0, 0⟩
  | 1 => ⟨0, -1, 1, 0, 0, 0, 0, 0, 0⟩
  | 2 => ⟨0, 0, -1, 1, 0, 0, 0, 0, 0⟩
  | 3 => ⟨0, 0, 0, -1, 1, 0, 0, 0, 0⟩
  | 4 => ⟨0, 0, 0, 0, -1, 1, 0, 0, 0⟩
  | 5 => ⟨0, 0, 0, 0, 0, -1, 1, 0, 0⟩
  | 6 => ⟨0, 0, 0, 0, 0, 0, -1, 1, 0⟩
  | _ => ⟨0, 0, 0, 0, 0, 0, 0, -1, 1⟩

lemma rowHolds_stepVec (T : SepTuple) (i : Nat) (hi : i < 8) :
    rowHolds T.x (stepVec i) 1 := by
  unfold rowHolds Vec9.dotReal
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h := T.x_step_ge_one 0; change 1 ≤ T.x 1 - T.x 0 at h; simp [stepVec]; linarith
  · have h := T.x_step_ge_one 1; change 1 ≤ T.x 2 - T.x 1 at h; simp [stepVec]; linarith
  · have h := T.x_step_ge_one 2; change 1 ≤ T.x 3 - T.x 2 at h; simp [stepVec]; linarith
  · have h := T.x_step_ge_one 3; change 1 ≤ T.x 4 - T.x 3 at h; simp [stepVec]; linarith
  · have h := T.x_step_ge_one 4; change 1 ≤ T.x 5 - T.x 4 at h; simp [stepVec]; linarith
  · have h := T.x_step_ge_one 5; change 1 ≤ T.x 6 - T.x 5 at h; simp [stepVec]; linarith
  · have h := T.x_step_ge_one 6; change 1 ≤ T.x 7 - T.x 6 at h; simp [stepVec]; linarith
  · have h := T.x_step_ge_one 7; change 1 ≤ T.x 8 - T.x 7 at h; simp [stepVec]; linarith

/-- Proof term for a single linear inequality `v · x ≥ rhs`. -/
inductive RowProof where
  | floor8
  | ceil8
  | step (i : Nat)
  | dom (a b : Nat)
  | sign (idx : Nat)
  | rankDiff (e b : Nat) (pe : LoProof) (pb : HiProof)
  | upperHarper (e b k : Nat) (isRefl : Bool) (pe : LoProof) (pb : HiProof)
  | upperState (e b cIdx : Nat) (isRefl : Bool) (pe : LoProof) (pb : HiProof)
  | domainDisj (cIdx : Nat) (cases : List (Nat × RowProof))

/- Pure-`Nat` checker for a `RowProof` against `(sel, dom, signCtx, v, rhs)`. -/
mutual
def checkRowProof (sel : List SelEntry) (dom : List (Nat × Nat)) (signCtx : List Nat)
    (v : Vec9) (rhs : Int) : RowProof → Bool
  | .floor8 => v == ⟨0, 0, 0, 0, 0, 0, 0, 0, 1⟩ && decide (rhs ≤ 152)
  | .ceil8 => v == ⟨0, 0, 0, 0, 0, 0, 0, 0, -1⟩ && decide (rhs ≤ -153)
  | .step i => decide (i < 8) && v == stepVec i && decide (rhs ≤ 1)
  | .dom a b =>
    if a < 512 && b < 512 && Nat.testBit (suc9Fast a) b then
      let cnt := popBits 64 (pre9Fast b &&& suc9Fast a)
      v == maskDiffVec a b false && decide (cnt ≥ 1) && decide (rhs ≤ (cnt - 1 : Nat))
    else false
  | .sign idx =>
    match signCtx[idx]? with
    | some z => v == ternaryVec z && decide (rhs ≤ 1)
    | none => false
  | .rankDiff e b pe pb =>
    if e < 512 && b < 512 && v == maskDiffVec b e false then
      match evalLo sel e pe, evalHi sel b pb with
      | some loE, some hiB => decide (hiB < loE) && decide (rhs ≤ (loE - hiB : Nat))
      | _, _ => false
    else false
  | .upperHarper e b k isRefl pe pb =>
    if e < 512 && b < 512 && 1 ≤ k && k ≤ 512 && v == maskDiffVec b e true then
      let hk := harper9Fast k
      if k < hk then
        let q := hk - k
        let s := if isRefl then 513 - k - q else k
        match evalLo sel e pe, evalHi sel b pb with
        | some loE, some hiB =>
          decide (s ≤ loE) && decide (hiB ≤ s + q) &&
          decide (rhs ≤ (q : Int) + (loE : Int) - (hiB : Int))
        | _, _ => false
      else false
    else false
  | .upperState e b cIdx isRefl pe pb =>
    if e < 512 && b < 512 && v == maskDiffVec b e true then
      match findSel sel cIdx with
      | some (k, _, V) =>
        let vCard := popBits 64 V
        if k < vCard && vCard ≤ 512 then
          let q := vCard - k
          let s := if isRefl then 513 - k - q else k
          match evalLo sel e pe, evalHi sel b pb with
          | some loE, some hiB =>
            decide (s ≤ loE) && decide (hiB ≤ s + q) &&
            decide (rhs ≤ (q : Int) + (loE : Int) - (hiB : Int))
          | _, _ => false
        else false
      | none => false
    else false
  | .domainDisj cIdx cases =>
    match findDom dom cIdx with
    | some mask =>
      if cIdx < 16 then
        checkDomCases sel signCtx v rhs cIdx Kcuts[cIdx]! rootStates[cIdx]! mask cases 0
      else false
    | none => false

def checkDomCases (sel : List SelEntry) (signCtx : List Nat) (v : Vec9) (rhs : Int)
    (cIdx k : Nat) (stArr : Array (Nat × Nat)) (mask : Nat) :
    List (Nat × RowProof) → Nat → Bool
  | [], covered => (mask &&& covered) == mask
  | (idx, rp) :: rest, covered =>
    if idx < stArr.size then
      let stPair := stArr[idx]!
      if checkRowProof ((cIdx, k, stPair.1, stPair.2) :: sel) [] signCtx v rhs rp then
        checkDomCases sel signCtx v rhs cIdx k stArr mask rest (covered ||| (1 <<< idx))
      else false
    else false
end

private lemma harper9_card_le (T : SepTuple) (k : Nat) (hk : k ≤ 512) :
    harper9Fast k ≤ (Finset.univ.filter (fun u : Fin 512 => ∃ m ∈ prefixSet T k, u ∈ nbr9 m)).card := by
  rw [harper9Fast_eq k hk, harper9Table_eq k hk]
  have hcard_pk : (prefixSet T k).card = k := card_prefixSet T k hk
  have hcard_img : ((prefixSet T k).image (maskToSet 9)).card = k := by
    rw [card_image_of_injective _ (maskToSet_injective 9), hcard_pk]
  have hh := harper 9 ((prefixSet T k).image (maskToSet 9))
  rw [hcard_img] at hh
  have heq_nbr : (closedNbr ((prefixSet T k).image (maskToSet 9))).card =
      (Finset.univ.filter (fun u : Fin 512 => ∃ m ∈ prefixSet T k, u ∈ nbr9 m)).card := by
    refine Finset.card_bij (fun S _ => Classical.choose (maskToSet_surjective 9 S)) ?_ ?_ ?_
    · intro S hS
      have hspec : maskToSet 9 (Classical.choose (maskToSet_surjective 9 S)) = S :=
        Classical.choose_spec (maskToSet_surjective 9 S)
      rw [mem_closedNbr_iff] at hS
      simp only [mem_filter, mem_univ, true_and, nbr9]
      rcases hS with hSin | ⟨U, hUin, hdist⟩
      · obtain ⟨m, hmP, hmeq⟩ := mem_image.mp hSin
        have heqm : Classical.choose (maskToSet_surjective 9 S) = m :=
          maskToSet_injective 9 (hspec.trans hmeq.symm)
        exact ⟨m, hmP, Or.inl heqm⟩
      · obtain ⟨m, hmP, hmeq⟩ := mem_image.mp hUin
        refine ⟨m, hmP, Or.inr ?_⟩
        change (symmDiff (maskToSet 9 m) (maskToSet 9 (Classical.choose (maskToSet_surjective 9 S)))).card = 1
        rw [hmeq, hspec]; exact hdist
    · intro S₁ _ S₂ _ heq
      dsimp only at heq
      rw [← Classical.choose_spec (maskToSet_surjective 9 S₁),
          ← Classical.choose_spec (maskToSet_surjective 9 S₂), heq]
    · intro u hu
      simp only [mem_filter, mem_univ, true_and, nbr9] at hu
      obtain ⟨m, hmP, hum⟩ := hu
      refine ⟨maskToSet 9 u, ?_, maskToSet_injective 9 (Classical.choose_spec (maskToSet_surjective 9 _))⟩
      rw [mem_closedNbr_iff]
      rcases hum with rfl | hdist
      · exact Or.inl (mem_image_of_mem _ hmP)
      · exact Or.inr ⟨maskToSet 9 m, mem_image_of_mem _ hmP, hdist⟩
  rw [← heq_nbr]; exact hh

/- Soundness of `checkRowProof` and `checkDomCases`. -/
mutual
theorem checkRowProof_sound (T : SepTuple) (sel : List SelEntry) (dom : List (Nat × Nat))
    (signCtx : List Nat) (hsel : selValid T sel) (hdom : domValid T dom)
    (hsign : ∀ z ∈ signCtx, rowHolds T.x (ternaryVec z) 1)
    (v : Vec9) (rhs : Int) :
    ∀ (rp : RowProof), checkRowProof sel dom signCtx v rhs rp = true → rowHolds T.x v rhs
  | .floor8, h => by
    simp only [checkRowProof, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with ⟨rfl, hrhs⟩
    unfold rowHolds Vec9.dotReal
    simp only [Int.cast_zero, Int.cast_one, zero_mul, one_mul, zero_add]
    have hlo : (152 : ℝ) ≤ T.x 8 := T.hlo
    have hle : (rhs : ℝ) ≤ 152 := by exact_mod_cast hrhs
    linarith
  | .ceil8, h => by
    simp only [checkRowProof, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with ⟨rfl, hrhs⟩
    unfold rowHolds Vec9.dotReal
    simp only [Int.cast_zero, Int.cast_neg, Int.cast_one, zero_mul, neg_mul, one_mul, zero_add]
    have hhi : T.x 8 < 153 := T.hhi
    have hle : (rhs : ℝ) ≤ -153 := by exact_mod_cast hrhs
    linarith
  | .step i, h => by
    simp only [checkRowProof, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with ⟨⟨hi, rfl⟩, hrhs⟩
    have h1 := rowHolds_stepVec T i hi
    unfold rowHolds at h1 ⊢
    push_cast at h1
    have hle : (rhs : ℝ) ≤ 1 := by exact_mod_cast hrhs
    linarith
  | .dom a b, h => by
    simp only [checkRowProof] at h
    by_cases hcond : a < 512 ∧ b < 512 ∧ Nat.testBit (suc9Fast a) b = true
    · rcases hcond with ⟨ha, hb, hsuc⟩
      have hc : (a < 512 && b < 512 && Nat.testBit (suc9Fast a) b) = true := by simp [ha, hb, hsuc]
      rw [if_pos hc] at h
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      rcases h with ⟨⟨rfl, hcnt⟩, hrhs⟩
      have hlt : pre9Fast b &&& suc9Fast a < 2 ^ 512 :=
        Nat.lt_of_le_of_lt Nat.and_le_left (pre9Fast_lt ⟨b, hb⟩)
      have hcard : popBits 64 (pre9Fast b &&& suc9Fast a) =
          (bitsToFinset512 (pre9Fast b &&& suc9Fast a)).card :=
        popBits_eq_card_bitsToFinset512 _ hlt
      have hsub : ∀ x ∈ bitsToFinset512 (pre9Fast b &&& suc9Fast a),
          rk T ⟨a, ha⟩ ≤ rk T x ∧ rk T x ≤ rk T ⟨b, hb⟩ := by
        intro x hx
        have htb := (mem_filter.mp hx).2
        rw [Nat.testBit_and, Bool.and_eq_true, testBit_pre9Fast ⟨b, hb⟩ x, testBit_suc9Fast ⟨a, ha⟩ x] at htb
        exact ⟨T.rk_mono_of_domLE htb.2, T.rk_mono_of_domLE htb.1⟩
      have hle := card_image_rk_le_Icc T _ (rk T ⟨a, ha⟩) (rk T ⟨b, hb⟩) hsub
      have hab : domLE a b = true := by
        have := testBit_suc9Fast ⟨a, ha⟩ ⟨b, hb⟩
        simp only [Fin.val_mk] at this; rw [← this]; exact hsuc
      have hrkle : rk T ⟨a, ha⟩ ≤ rk T ⟨b, hb⟩ := T.rk_mono_of_domLE hab
      have hdiff := weight_diff_ge_rk_diff T ⟨a, ha⟩ ⟨b, hb⟩ hrkle
      unfold rowHolds
      rw [maskDiffVec_dotReal T.x ⟨a, ha⟩ ⟨b, hb⟩ false]
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      have hnat : (popBits 64 (pre9Fast b &&& suc9Fast a) - 1 : Nat) ≤ rk T ⟨b, hb⟩ - rk T ⟨a, ha⟩ := by
        rw [hcard]; omega
      have hreal1 : (rhs : ℝ) ≤ ((popBits 64 (pre9Fast b &&& suc9Fast a) - 1 : Nat) : ℝ) := by
        exact_mod_cast hrhs
      have hreal2 : ((popBits 64 (pre9Fast b &&& suc9Fast a) - 1 : Nat) : ℝ) ≤
          ((rk T ⟨b, hb⟩ - rk T ⟨a, ha⟩ : Nat) : ℝ) := by exact_mod_cast hnat
      linarith
    · have hc : (a < 512 && b < 512 && Nat.testBit (suc9Fast a) b) = false := by
        cases htb : Nat.testBit (suc9Fast a) b
        · simp
        · by_cases h1 : a < 512
          · by_cases h2 : b < 512
            · exact (hcond ⟨h1, h2, htb⟩).elim
            · simp [h1, h2]
          · simp [h1]
      rw [if_neg (by simp [hc])] at h; simp at h
  | .sign idx, h => by
    simp only [checkRowProof] at h
    cases hget : signCtx[idx]? with
    | none => rw [hget] at h; simp at h
    | some z =>
      rw [hget] at h
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      rcases h with ⟨rfl, hrhs⟩
      have hmem : z ∈ signCtx := List.mem_of_getElem? hget
      have h1 := hsign z hmem
      unfold rowHolds at h1 ⊢
      push_cast at h1
      have hle : (rhs : ℝ) ≤ 1 := by exact_mod_cast hrhs
      linarith
  | .rankDiff e b pe pb, h => by
    simp only [checkRowProof] at h
    by_cases hcond : e < 512 ∧ b < 512 ∧ v = maskDiffVec b e false
    · rcases hcond with ⟨he, hb, rfl⟩
      have hc : (e < 512 && b < 512 && (maskDiffVec b e false == maskDiffVec b e false)) = true := by
        simp [he, hb]
      rw [if_pos hc] at h
      cases hlo : evalLo sel e pe with
      | none => rw [hlo] at h; simp at h
      | some loE =>
        cases hhi : evalHi sel b pb with
        | none => rw [hlo, hhi] at h; simp at h
        | some hiB =>
          rw [hlo, hhi] at h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          rcases h with ⟨hlt, hrhs⟩
          obtain ⟨_, hloE⟩ := evalLo_sound T sel hsel e loE pe hlo
          obtain ⟨_, hhiB⟩ := evalHi_sound T sel hsel b hiB pb hhi
          have hrkle : rk T ⟨b, hb⟩ ≤ rk T ⟨e, he⟩ := by omega
          have hdiff := weight_diff_ge_rk_diff T ⟨b, hb⟩ ⟨e, he⟩ hrkle
          unfold rowHolds
          rw [maskDiffVec_dotReal T.x ⟨b, hb⟩ ⟨e, he⟩ false]
          simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
          have hnat : loE - hiB ≤ rk T ⟨e, he⟩ - rk T ⟨b, hb⟩ := by omega
          have hreal1 : (rhs : ℝ) ≤ ((loE - hiB : Nat) : ℝ) := by exact_mod_cast hrhs
          have hreal2 : ((loE - hiB : Nat) : ℝ) ≤ ((rk T ⟨e, he⟩ - rk T ⟨b, hb⟩ : Nat) : ℝ) := by
            exact_mod_cast hnat
          linarith
    · have hc : (e < 512 && b < 512 && (v == maskDiffVec b e false)) = false := by
        by_cases h1 : e < 512
        · by_cases h2 : b < 512
          · by_cases h3 : v = maskDiffVec b e false
            · exact (hcond ⟨h1, h2, h3⟩).elim
            · simp [h1, h2, h3]
          · simp [h1, h2]
        · simp [h1]
      rw [if_neg (by simp [hc])] at h; simp at h
  | .upperHarper e b k isRefl pe pb, h => by
    simp only [checkRowProof] at h
    by_cases hcond : e < 512 ∧ b < 512 ∧ 1 ≤ k ∧ k ≤ 512 ∧ v = maskDiffVec b e true
    · rcases hcond with ⟨he, hb, hk1, hk512, rfl⟩
      have hc : (e < 512 && b < 512 && 1 ≤ k && k ≤ 512 && (maskDiffVec b e true == maskDiffVec b e true)) = true := by
        simp [he, hb, hk1, hk512]
      rw [if_pos hc] at h
      by_cases hkq : k < harper9Fast k
      · rw [if_pos hkq] at h
        cases hlo : evalLo sel e pe with
        | none => rw [hlo] at h; simp at h
        | some loE =>
          cases hhi : evalHi sel b pb with
          | none => rw [hlo, hhi] at h; simp at h
          | some hiB =>
            rw [hlo, hhi] at h
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h
            rcases h with ⟨⟨hslo, hhis⟩, hrhs⟩
            obtain ⟨_, hloE⟩ := evalLo_sound T sel hsel e loE pe hlo
            obtain ⟨_, hhiB⟩ := evalHi_sound T sel hsel b hiB pb hhi
            have hharper_card := harper9_card_le T k hk512
            have hhk512 : harper9Fast k ≤ 512 := by
              calc harper9Fast k ≤ (Finset.univ.filter (fun u : Fin 512 => ∃ m ∈ prefixSet T k, u ∈ nbr9 m)).card := hharper_card
              _ ≤ (Finset.univ : Finset (Fin 512)).card := card_le_card (subset_univ _)
              _ = 512 := by simp
            set q := harper9Fast k - k
            have hspan : rkVal T (k + q) (by omega) (by omega) ≤ rkVal T k hk1 (by omega) + T.x 8 :=
              rkVal_span_le_M_of_subset T hk1 (by omega)
                (Finset.univ.filter (fun u : Fin 512 => ∃ m ∈ prefixSet T k, u ∈ nbr9 m))
                (fun u hu => (mem_filter.mp hu).2) (by omega)
            have hup : ((q : Int) + (rk T ⟨e, he⟩ : Int) - (rk T ⟨b, hb⟩ : Int) : ℝ) ≤
                weight T.x ⟨e, he⟩ - weight T.x ⟨b, hb⟩ + T.x 8 := by
              cases isRefl
              · simp only [Bool.false_eq_true, ↓reduceIte] at hslo hhis
                exact upper_row_of_span T hk1 (by omega) hspan ⟨b, hb⟩ ⟨e, he⟩ (by omega) (by omega)
              · simp only [↓reduceIte] at hslo hhis
                have href := rkVal_span_refl T hk1 (by omega) hspan
                have hspan_r : rkVal T ((513 - k - q) + q) (by omega) (by omega) ≤
                    rkVal T (513 - k - q) (by omega) (by omega) + T.x 8 := by
                  have hsub : (513 - k - q) + q = 513 - k := by omega
                  have heq : rkVal T ((513 - k - q) + q) (by omega) (by omega) =
                      rkVal T (513 - k) (by omega) (by omega) :=
                    congrArg (weight T.x) (rk_injective T (by rw [rk_rkInv, rk_rkInv, hsub]))
                  rw [heq]; exact href
                exact upper_row_of_span T (by omega) (by omega) hspan_r ⟨b, hb⟩ ⟨e, he⟩ (by omega) (by omega)
            unfold rowHolds
            rw [maskDiffVec_dotReal T.x ⟨b, hb⟩ ⟨e, he⟩ true]
            simp only [↓reduceIte]
            have hreal1 : (rhs : ℝ) ≤ ((q : Int) + (loE : Int) - (hiB : Int) : ℝ) := by
              exact_mod_cast hrhs
            have hreal2 : (loE : ℝ) ≤ (rk T ⟨e, he⟩ : ℝ) := by exact_mod_cast hloE
            have hreal3 : (rk T ⟨b, hb⟩ : ℝ) ≤ (hiB : ℝ) := by exact_mod_cast hhiB
            push_cast at hreal1 hup
            linarith
      · rw [if_neg hkq] at h; simp at h
    · have hc : (e < 512 && b < 512 && 1 ≤ k && k ≤ 512 && (v == maskDiffVec b e true)) = false := by
        by_cases h1 : e < 512
        · by_cases h2 : b < 512
          · by_cases h3 : 1 ≤ k
            · by_cases h4 : k ≤ 512
              · by_cases h5 : v = maskDiffVec b e true
                · exact (hcond ⟨h1, h2, h3, h4, h5⟩).elim
                · simp [h1, h2, h3, h4, h5]
              · simp [h1, h2, h3, h4]
            · simp [h1, h2, h3]
          · simp [h1, h2]
        · simp [h1]
      rw [if_neg (by simp [hc])] at h; simp at h
  | .upperState e b cIdx isRefl pe pb, h => by
    simp only [checkRowProof] at h
    by_cases hcond : e < 512 ∧ b < 512 ∧ v = maskDiffVec b e true
    · rcases hcond with ⟨he, hb, rfl⟩
      have hc : (e < 512 && b < 512 && (maskDiffVec b e true == maskDiffVec b e true)) = true := by
        simp [he, hb]
      rw [if_pos hc] at h
      cases hfind : findSel sel cIdx with
      | none => rw [hfind] at h; simp at h
      | some val =>
        rcases val with ⟨k, J, V⟩
        rw [hfind] at h; dsimp only at h
        obtain ⟨hk1, hk512, hreal⟩ := hsel cIdx k J V (findSel_mem hfind)
        by_cases hqcond : k < popBits 64 V ∧ popBits 64 V ≤ 512
        · rcases hqcond with ⟨hkv, hv512⟩
          have hc2 : (k < popBits 64 V && popBits 64 V ≤ 512) = true := by simp [hkv, hv512]
          rw [if_pos hc2] at h
          cases hlo : evalLo sel e pe with
          | none => rw [hlo] at h; simp at h
          | some loE =>
            cases hhi : evalHi sel b pb with
            | none => rw [hlo, hhi] at h; simp at h
            | some hiB =>
              rw [hlo, hhi] at h
              simp only [Bool.and_eq_true, decide_eq_true_eq] at h
              rcases h with ⟨⟨hslo, hhis⟩, hrhs⟩
              obtain ⟨_, hloE⟩ := evalLo_sound T sel hsel e loE pe hlo
              obtain ⟨_, hhiB⟩ := evalHi_sound T sel hsel b hiB pb hhi
              have hV_lt : V < 2 ^ 512 := hreal.2.1 ▸ finset512ToBits_lt _
              have hV_card : (bitsToFinset512 V).card = popBits 64 V :=
                (popBits_eq_card_bitsToFinset512 V hV_lt).symm
              have hV_sub : ∀ u ∈ bitsToFinset512 V, ∃ m ∈ prefixSet T k, u ∈ nbr9 m := by
                intro u hu
                have htb : Nat.testBit V u.val = true := (mem_filter.mp hu).2
                rw [← hreal.2.1, prefixNbrBits, testBit_finset512ToBits] at htb
                simpa using htb
              set q := popBits 64 V - k
              have hspan : rkVal T (k + q) (by omega) (by omega) ≤ rkVal T k hk1 (by omega) + T.x 8 :=
                rkVal_span_le_M_of_subset T hk1 (by omega) (bitsToFinset512 V) hV_sub (by omega)
              have hup : ((q : Int) + (rk T ⟨e, he⟩ : Int) - (rk T ⟨b, hb⟩ : Int) : ℝ) ≤
                  weight T.x ⟨e, he⟩ - weight T.x ⟨b, hb⟩ + T.x 8 := by
                cases isRefl
                · simp only [Bool.false_eq_true, ↓reduceIte] at hslo hhis
                  exact upper_row_of_span T hk1 (by omega) hspan ⟨b, hb⟩ ⟨e, he⟩ (by omega) (by omega)
                · simp only [↓reduceIte] at hslo hhis
                  have href := rkVal_span_refl T hk1 (by omega) hspan
                  have hspan_r : rkVal T ((513 - k - q) + q) (by omega) (by omega) ≤
                      rkVal T (513 - k - q) (by omega) (by omega) + T.x 8 := by
                    have hsub : (513 - k - q) + q = 513 - k := by omega
                    have heq : rkVal T ((513 - k - q) + q) (by omega) (by omega) =
                        rkVal T (513 - k) (by omega) (by omega) :=
                      congrArg (weight T.x) (rk_injective T (by rw [rk_rkInv, rk_rkInv, hsub]))
                    rw [heq]; exact href
                  exact upper_row_of_span T (by omega) (by omega) hspan_r ⟨b, hb⟩ ⟨e, he⟩ (by omega) (by omega)
              unfold rowHolds
              rw [maskDiffVec_dotReal T.x ⟨b, hb⟩ ⟨e, he⟩ true]
              simp only [↓reduceIte]
              have hreal1 : (rhs : ℝ) ≤ ((q : Int) + (loE : Int) - (hiB : Int) : ℝ) := by
                exact_mod_cast hrhs
              have hreal2 : (loE : ℝ) ≤ (rk T ⟨e, he⟩ : ℝ) := by exact_mod_cast hloE
              have hreal3 : (rk T ⟨b, hb⟩ : ℝ) ≤ (hiB : ℝ) := by exact_mod_cast hhiB
              push_cast at hreal1 hup
              linarith
        · have hc2 : (k < popBits 64 V && popBits 64 V ≤ 512) = false := by
            by_cases h1 : k < popBits 64 V
            · by_cases h2 : popBits 64 V ≤ 512
              · exact (hqcond ⟨h1, h2⟩).elim
              · simp [h1, h2]
            · simp [h1]
          rw [if_neg (by simp [hc2])] at h; simp at h
    · have hc : (e < 512 && b < 512 && (v == maskDiffVec b e true)) = false := by
        by_cases h1 : e < 512
        · by_cases h2 : b < 512
          · by_cases h3 : v = maskDiffVec b e true
            · exact (hcond ⟨h1, h2, h3⟩).elim
            · simp [h1, h2, h3]
          · simp [h1, h2]
        · simp [h1]
      rw [if_neg (by simp [hc])] at h; simp at h
  | .domainDisj cIdx cases, h => by
    simp only [checkRowProof] at h
    cases hfind : findDom dom cIdx with
    | none => rw [hfind] at h; simp at h
    | some mask =>
      rw [hfind] at h; dsimp only at h
      split_ifs at h with hc16
      · obtain ⟨_, hk1, hk512, idx, hidx_lt, hbit, hreal_idx⟩ := hdom cIdx mask (findDom_mem hfind)
        exact checkDomCases_sound T sel signCtx v rhs hsel hsign cIdx Kcuts[cIdx]! hk1 hk512
          rootStates[cIdx]! mask cases 0 (fun _ _ hb _ => by simp at hb) h idx hidx_lt hbit hreal_idx

theorem checkDomCases_sound (T : SepTuple) (sel : List SelEntry) (signCtx : List Nat)
    (v : Vec9) (rhs : Int) (hsel : selValid T sel)
    (hsign : ∀ z ∈ signCtx, rowHolds T.x (ternaryVec z) 1)
    (cIdx k : Nat) (hk1 : 1 ≤ k) (hk512 : k ≤ 512)
    (stArr : Array (Nat × Nat)) (mask : Nat) :
    ∀ (cases : List (Nat × RowProof)) (covered : Nat),
      (∀ idx, idx < stArr.size → Nat.testBit covered idx = true →
        realizes T k (stArr[idx]!).1 (stArr[idx]!).2 → rowHolds T.x v rhs) →
      checkDomCases sel signCtx v rhs cIdx k stArr mask cases covered = true →
      ∀ idx, idx < stArr.size → Nat.testBit mask idx = true →
        realizes T k (stArr[idx]!).1 (stArr[idx]!).2 → rowHolds T.x v rhs
  | [], covered, hcov, hchk, idx, hlt, hbit, hreal => by
    simp only [checkDomCases, beq_iff_eq] at hchk
    have htb : Nat.testBit (mask &&& covered) idx = true := by rw [hchk]; exact hbit
    rw [Nat.testBit_and, Bool.and_eq_true] at htb
    exact hcov idx hlt htb.2 hreal
  | (i, rp) :: rest, covered, hcov, hchk, idx, hlt, hbit, hreal => by
    simp only [checkDomCases] at hchk
    split_ifs at hchk with hi h1
    · refine checkDomCases_sound T sel signCtx v rhs hsel hsign cIdx k hk1 hk512 stArr mask rest
        (covered ||| (1 <<< i)) ?_ hchk idx hlt hbit hreal
      intro j hj htb hrealj
      rw [Nat.testBit_or, Bool.or_eq_true] at htb
      rcases htb with hold | hnew
      · exact hcov j hj hold hrealj
      · have hji : j = i := (testBit_one_shiftLeft_eq i j).mp hnew
        subst hji
        refine checkRowProof_sound T ((cIdx, k, (stArr[j]!).1, (stArr[j]!).2) :: sel) [] signCtx
          ?_ (fun _ _ hm => by simp at hm) hsign v rhs rp h1
        intro c k' J' V' hmem
        rcases List.mem_cons.mp hmem with heq | htail
        · rcases heq with ⟨rfl, rfl, rfl, rfl⟩; exact ⟨hk1, hk512, hrealj⟩
        · exact hsel c k' J' V' htail
end

/-! ### LP Certificate & Sign Proof Tree -/

/-- A single row in a Farkas certificate: `(vec, rhs, multiplier, proof)`. -/
abbrev CertRow := Vec9 × Int × Nat × RowProof

def checkRows (sel : List SelEntry) (dom : List (Nat × Nat)) (signCtx : List Nat) :
    List CertRow → Bool
  | [] => true
  | r :: rs => checkRowProof sel dom signCtx r.1 r.2.1 r.2.2.2 && checkRows sel dom signCtx rs

def stripCertRow (r : CertRow) : Vec9 × Int × Nat := (r.1, r.2.1, r.2.2.1)

/-- Check a Farkas certificate against `(sel, dom, signCtx)`. -/
def checkCert (sel : List SelEntry) (dom : List (Nat × Nat)) (signCtx : List Nat)
    (rows : List CertRow) : Bool :=
  checkRows sel dom signCtx rows &&
  checkFarkas (rows.map stripCertRow)

private lemma checkRows_sound (T : SepTuple) (sel : List SelEntry) (dom : List (Nat × Nat))
    (signCtx : List Nat) (hsel : selValid T sel) (hdom : domValid T dom)
    (hsign : ∀ z ∈ signCtx, rowHolds T.x (ternaryVec z) 1) :
    ∀ (rows : List CertRow), checkRows sel dom signCtx rows = true →
      ∀ r ∈ rows.map stripCertRow, rowHolds T.x r.1 r.2.1
  | [], _, _, hr => by simp at hr
  | orig :: rest, hchk, r, hr => by
    simp only [checkRows, Bool.and_eq_true] at hchk
    simp only [List.map_cons, List.mem_cons] at hr
    rcases hr with rfl | htail
    · exact checkRowProof_sound T sel dom signCtx hsel hdom hsign orig.1 orig.2.1 orig.2.2.2 hchk.1
    · exact checkRows_sound T sel dom signCtx hsel hdom hsign rest hchk.2 r htail

theorem checkCert_sound (T : SepTuple) (sel : List SelEntry) (dom : List (Nat × Nat))
    (signCtx : List Nat) (hsel : selValid T sel) (hdom : domValid T dom)
    (hsign : ∀ z ∈ signCtx, rowHolds T.x (ternaryVec z) 1)
    (rows : List CertRow) (hchk : checkCert sel dom signCtx rows = true) : False := by
  unfold checkCert at hchk
  cases h1 : checkRows sel dom signCtx rows with
  | false => rw [h1] at hchk; simp at hchk
  | true =>
    rw [h1, Bool.true_and] at hchk
    exact checkFarkas_sound T (rows.map stripCertRow) hchk
      (checkRows_sound T sel dom signCtx hsel hdom hsign rows h1)

/-- Binary sign-branching proof tree (refuting a full 16-cut profile). -/
inductive SignTree where
  | leaf (rows : List CertRow)
  | split (z : Nat) (tPos tNeg : SignTree)

def checkSignTree (sel : List SelEntry) (signCtx : List Nat) : SignTree → Bool
  | .leaf rows => checkCert sel [] signCtx rows
  | .split z tPos tNeg =>
    decide (z < 19683) && decide (z ≠ 9841) &&
    checkSignTree sel (z :: signCtx) tPos &&
    checkSignTree sel ((19682 - z) :: signCtx) tNeg

theorem checkSignTree_sound (T : SepTuple) (sel : List SelEntry) (hsel : selValid T sel) :
    ∀ (t : SignTree) (signCtx : List Nat),
      (∀ z ∈ signCtx, rowHolds T.x (ternaryVec z) 1) →
      checkSignTree sel signCtx t = true → False
  | .leaf rows, signCtx, hsign, hchk =>
    checkCert_sound T sel [] signCtx hsel (fun _ _ hm => by simp at hm) hsign rows hchk
  | .split z tPos tNeg, signCtx, hsign, hchk => by
    simp only [checkSignTree, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨hz, hne⟩, hpos⟩, hneg⟩
    rcases ternaryVec_dichotomy T z hz hne with h1 | h2
    · refine checkSignTree_sound T sel hsel tPos (z :: signCtx) ?_ hpos
      intro w hw; rcases List.mem_cons.mp hw with rfl | ht; exact h1; exact hsign w ht
    · refine checkSignTree_sound T sel hsel tNeg ((19682 - z) :: signCtx) ?_ hneg
      intro w hw; rcases List.mem_cons.mp hw with rfl | ht; exact h2; exact hsign w ht

end SubsetSums153
