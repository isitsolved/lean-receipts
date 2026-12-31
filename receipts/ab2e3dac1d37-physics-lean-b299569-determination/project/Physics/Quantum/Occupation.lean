import Mathlib.Algebra.Order.Module.PositiveLinearMap
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.PositiveLinearFunctional
import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Matrix.Block
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

section
/-! The signed state: uniqueness on every finite word, using null vectors and
the scalar exchange rule. This part does not require finite matrix units. -/

namespace FieldTheory.Vacuum

open ComplexOrder

variable {A I : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  [PartialOrder A] [StarOrderedRing A] [SelfAdjointDecompose A] [DecidableEq I]

abbrev State (A : Type*) [Ring A] [Algebra ℂ A] [PartialOrder A] := A →ₚ[ℂ] ℂ

/-- The signed choice interchanges particle and hole in the negative modes. -/
def signedAnnihilator (positive : I → Bool) (ψ : I → A) (i : I) : A :=
  if positive i then ψ i else star (ψ i)

omit [StarModule ℂ A] [StarOrderedRing A] [SelfAdjointDecompose A] [DecidableEq I] in
theorem signed_null (positive : I → Bool) (ψ : I → A) (φ : State A)
    (unit : φ 1 = 1) (mix : ∀ i, ψ i * star (ψ i) + star (ψ i) * ψ i = 1)
    (read : ∀ i, φ (ψ i * star (ψ i)) = if positive i then 1 else 0) (i : I) :
    φ (star (signedAnnihilator positive ψ i) * signedAnnihilator positive ψ i) = 0 := by
  cases h : positive i
  · simpa [signedAnnihilator,h] using read i
  · have hm := congrArg φ (mix i)
    simp [map_add,unit,read,h] at hm
    simpa [signedAnnihilator,h] using hm

theorem null_right (φ : State A) (a : A) (h : φ (star a * a) = 0) (x : A) :
    φ (x * a) = 0 := by
  have hh := PositiveLinearMap.norm_map_star_mul_le φ (star x) a
  simpa [h] using hh

theorem null_left (φ : State A) (a : A) (h : φ (star a * a) = 0) (x : A) :
    φ (star a * x) = 0 := by
  have hh := PositiveLinearMap.norm_map_star_mul_le φ a x
  simpa [h] using hh

/-- A letter tagged true is creation; a letter tagged false is annihilation. -/
def letter (a : I → A) (l : Bool × I) : A :=
  if l.1 then star (a l.2) else a l.2

def word (a : I → A) : List (Bool × I) → A
  | [] => 1
  | l :: ls => letter a l * word a ls

omit [Algebra ℂ A] [StarModule ℂ A] [PartialOrder A]
  [StarOrderedRing A] [SelfAdjointDecompose A] [DecidableEq I] in
theorem word_append (a : I → A) (p q : List (Bool × I)) :
    word a (p ++ q) = word a p * word a q := by
  induction p with
  | nil => simp [word]
  | cons l p hp => simp [word,hp,mul_assoc]

def delta (i : I) (l : Bool × I) : A :=
  if l.1 && decide (i = l.2) then 1 else 0

/-- The scalar exchange rule for moving one annihilator to the right. -/
def Exchange (a : I → A) : Prop :=
  ∀ i l, a i * letter a l = -(letter a l * a i) + delta i l

/-- Contract the incoming annihilator against a word, recording the signs. -/
def contract (a : I → A) (i : I) : List (Bool × I) → A
  | [] => 0
  | l :: ls => delta i l * word a ls - letter a l * contract a i ls

omit [StarModule ℂ A] [PartialOrder A] [StarOrderedRing A] [SelfAdjointDecompose A] in
theorem move_to_right (a : I → A) (hex : Exchange a) (i : I)
    (ls : List (Bool × I)) :
    a i * word a ls = contract a i ls + (-1 : ℂ)^ls.length • (word a ls * a i) := by
  induction ls with
  | nil => simp [word,contract]
  | cons l ls ih =>
    simp only [word,contract,List.length_cons,pow_succ]
    rw [← mul_assoc, hex, add_mul, neg_mul, mul_assoc (letter a l), ih]
    simp only [mul_add, mul_smul_comm, mul_assoc, mul_smul, neg_one_smul, smul_neg]
    abel

omit [StarModule ℂ A] [StarOrderedRing A] [SelfAdjointDecompose A] in
/-- The contractions are linear combinations of strictly shorter words,
even when they occur after an arbitrary prefix. -/
theorem contract_congr (a : I → A) (i : I) (φ χ : State A)
    (ls ps : List (Bool × I)) (n : Nat) (hlen : (ps ++ ls).length ≤ n)
    (heq : ∀ us : List (Bool × I), us.length < n → φ (word a us) = χ (word a us)) :
    φ (word a ps * contract a i ls) = χ (word a ps * contract a i ls) := by
  induction ls generalizing ps with
  | nil => simp [contract]
  | cons l ls ih =>
    rw [contract,mul_sub,map_sub,map_sub]
    congr 1
    · have h : (ps ++ ls).length < n := by simp only [List.length_append,List.length_cons] at *; omega
      by_cases hd : l.1 && decide (i = l.2)
      · simpa [delta,hd,word_append] using heq (ps ++ ls) h
      · simp [delta,hd]
    · rw [←mul_assoc,←show word a (ps ++ [l]) = word a ps * letter a l by
          simp [word_append,word]]
      apply ih
      simpa [List.length_append,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hlen

/-- All word expectations are fixed by the readings. An initial creator gives
zero; an initial annihilator is moved right, leaving only shorter words. -/
theorem word_unique (a : I → A) (hex : Exchange a) (φ χ : State A)
    (hφ1 : φ 1 = 1) (hχ1 : χ 1 = 1)
    (hφ : ∀ i, φ (star (a i) * a i) = 0) (hχ : ∀ i, χ (star (a i) * a i) = 0)
    (ls : List (Bool × I)) : φ (word a ls) = χ (word a ls) := by
  induction hn : ls.length using Nat.strong_induction_on generalizing ls with
  | h n ih =>
    cases ls with
    | nil => simp [word,hφ1,hχ1]
    | cons l ls =>
      obtain ⟨b,i⟩ := l
      cases b
      · have h := move_to_right a hex i ls
        have hshort : ∀ us : List (Bool × I), us.length < ls.length + 1 →
            φ (word a us) = χ (word a us) := by
          intro us hlt
          exact ih us.length (by simpa [← hn] using hlt) us rfl
        have hc := contract_congr a i φ χ ls [] (ls.length + 1) (by simp) hshort
        simp only [word,one_mul] at hc
        simp only [word,letter,Bool.false_eq_true,ite_false]
        rw [h,map_add,map_add,hc]
        congr 1
        rw [← smul_mul_assoc, null_right φ _ (hφ i), null_right χ _ (hχ i)]
      · simp only [word,letter,ite_true]
        rw [null_left φ _ (hφ i), null_left χ _ (hχ i)]

/-- The scalar all-pairs form of fermion exchange, prior to the sign change. -/
def FermionExchange (ψ : I → A) : Prop :=
  ∀ (l m : Bool × I), letter ψ l * letter ψ m + letter ψ m * letter ψ l =
    if (l.1 != m.1) && decide (l.2 = m.2) then 1 else 0

def relabel (positive : I → Bool) (l : Bool × I) : Bool × I :=
  (if positive l.2 then l.1 else !l.1, l.2)

omit [Algebra ℂ A] [StarModule ℂ A] [PartialOrder A]
  [StarOrderedRing A] [SelfAdjointDecompose A] [DecidableEq I] in
theorem relabel_letter (positive : I → Bool) (ψ : I → A) (l : Bool × I) :
    letter (signedAnnihilator positive ψ) l = letter ψ (relabel positive l) := by
  obtain ⟨b,i⟩ := l
  cases b <;> cases h : positive i <;> simp [letter,signedAnnihilator,relabel,h]

omit [Algebra ℂ A] [StarModule ℂ A] [PartialOrder A]
  [StarOrderedRing A] [SelfAdjointDecompose A] in
theorem relabel_exchange (positive : I → Bool) (ψ : I → A) (h : FermionExchange ψ) :
    Exchange (signedAnnihilator positive ψ) := by
  intro i l
  change letter (signedAnnihilator positive ψ) (false,i) *
      letter (signedAnnihilator positive ψ) l =
      -(letter (signedAnnihilator positive ψ) l *
        letter (signedAnnihilator positive ψ) (false,i)) + delta i l
  simp only [relabel_letter]
  have hh := h (relabel positive (false,i)) (relabel positive l)
  have he : (if (((relabel positive (false,i)).1 != (relabel positive l).1) &&
      decide ((relabel positive (false,i)).2 = (relabel positive l).2)) then (1:A) else 0) =
      delta i l := by
    obtain ⟨b,k⟩ := l
    by_cases ik : i = k
    · subst k
      cases b <;> cases hpos : positive i <;> simp [relabel,delta,hpos]
    · simp [relabel,delta,ik]
  rw [he] at hh
  rw [←hh]
  abel

/-- Any two positive normalised states giving the signed readings agree on
each word in the original generators. -/
theorem signed_word_unique (positive : I → Bool) (ψ : I → A)
    (hex : FermionExchange ψ) (φ χ : State A) (hφ1 : φ 1 = 1) (hχ1 : χ 1 = 1)
    (hφ : ∀ i, φ (ψ i * star (ψ i)) = if positive i then 1 else 0)
    (hχ : ∀ i, χ (ψ i * star (ψ i)) = if positive i then 1 else 0)
    (ls : List (Bool × I)) : φ (word ψ ls) = χ (word ψ ls) := by
  have mix (i : I) : ψ i * star (ψ i) + star (ψ i) * ψ i = 1 := by
    simpa [letter] using hex (false,i) (true,i)
  have hw : word (signedAnnihilator positive ψ) (ls.map (relabel positive)) = word ψ ls := by
    induction ls with
    | nil => rfl
    | cons l ls ih =>
      simp only [List.map_cons,word,ih,relabel_letter]
      have hr : relabel positive (relabel positive l) = l := by
        obtain ⟨b,i⟩ := l
        cases hpos : positive i <;> simp [relabel,hpos]
      rw [hr]
  have h := word_unique _ (relabel_exchange positive ψ hex) φ χ hφ1 hχ1
    (signed_null positive ψ φ hφ1 mix hφ) (signed_null positive ψ χ hχ1 mix hχ)
    (ls.map (relabel positive))
  simpa [hw] using h

/-- The readings determine the functional on the linear span of the words. -/
theorem signed_span_unique (positive : I → Bool) (ψ : I → A)
    (hex : FermionExchange ψ) (φ χ : State A) (hφ1 : φ 1 = 1) (hχ1 : χ 1 = 1)
    (hφ : ∀ i, φ (ψ i * star (ψ i)) = if positive i then 1 else 0)
    (hχ : ∀ i, χ (ψ i * star (ψ i)) = if positive i then 1 else 0)
    {x : A} (hx : x ∈ Submodule.span ℂ (Set.range (word ψ))) : φ x = χ x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨ls,rfl⟩ := hx
    exact signed_word_unique positive ψ hex φ χ hφ1 hχ1 hφ hχ ls
  | zero => simp
  | add _ _ _ _ hi hj => simp [hi,hj]
  | smul _ _ _ hi => simp [hi]

/-- Continuous states agree on the completed algebra once the words have
dense span. This result does not assume a spectral realization of the modes. -/
theorem signed_completed_unique [TopologicalSpace A] (positive : I → Bool) (ψ : I → A)
    (hex : FermionExchange ψ) (φ χ : State A) (hφ1 : φ 1 = 1) (hχ1 : χ 1 = 1)
    (hφ : ∀ i, φ (ψ i * star (ψ i)) = if positive i then 1 else 0)
    (hχ : ∀ i, χ (ψ i * star (ψ i)) = if positive i then 1 else 0)
    (cφ : Continuous φ) (cχ : Continuous χ)
    (dense : Dense (↑(Submodule.span ℂ (Set.range (word ψ))) : Set A)) :
    ∀ x, φ x = χ x := by
  intro x
  apply (closure_minimal (s := (↑(Submodule.span ℂ (Set.range (word ψ))) : Set A))
    (fun _ hy => signed_span_unique positive ψ hex φ χ hφ1 hχ1 hφ hχ hy)
    (isClosed_eq cφ cχ))
  exact dense x

/-- For a C*-algebra the state is already continuous by positivity. -/
theorem signed_CStar_unique {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (positive : I → Bool) (ψ : I → B) (hex : FermionExchange ψ)
    (φ χ : State B) (hφ1 : φ 1 = 1) (hχ1 : χ 1 = 1)
    (hφ : ∀ i, φ (ψ i * star (ψ i)) = if positive i then 1 else 0)
    (hχ : ∀ i, χ (ψ i * star (ψ i)) = if positive i then 1 else 0)
    (dense : Dense (↑(Submodule.span ℂ (Set.range (word ψ))) : Set B)) : φ = χ := by
  ext x
  exact signed_completed_unique positive ψ hex φ χ hφ1 hχ1 hφ hχ
    (map_continuous φ) (map_continuous χ) dense x

end FieldTheory.Vacuum
end

section
/-! Finite occupation spaces and the recursive block realization of exchange. -/

namespace FieldTheory.Vacuum.Finite

open Matrix
open scoped MatrixOrder ComplexOrder

abbrev Bits : Nat → Type
  | 0 => Unit
  | n+1 => Bits n ⊕ Bits n

instance bitsFinite : (n : Nat) → Fintype (Bits n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 => let _ := bitsFinite n; inferInstanceAs (Fintype (Bits n ⊕ Bits n))

instance bitsEq : (n : Nat) → DecidableEq (Bits n)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | n+1 => let _ := bitsEq n; inferInstanceAs (DecidableEq (Bits n ⊕ Bits n))

abbrev Mat (n : Nat) := Matrix (Bits n) (Bits n) ℂ

def head {n : Nat} : Bool → Mat (n+1)
  | false => fromBlocks 0 1 0 0
  | true => fromBlocks 0 0 1 0

def tail {n : Nat} (m : Mat n) : Mat (n+1) := fromBlocks m 0 0 (-m)

def mode : (n : Nat) → Fin n → Bool → Mat n
  | 0 => Fin.elim0
  | n+1 => Fin.cases head (fun i b => tail (mode n i b))

@[simp] theorem mode_zero (n : Nat) (b : Bool) :
    mode (n+1) 0 b = head b := rfl

@[simp] theorem mode_succ (n : Nat) (i : Fin n) (b : Bool) :
    mode (n+1) i.succ b = tail (mode n i b) := rfl

theorem star_mode (n : Nat) (i : Fin n) (b : Bool) :
    (mode n i b)ᴴ = mode n i (!b) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun i => ?_) i
    · cases b <;> simp [head,fromBlocks_conjTranspose]
    · simp [tail,fromBlocks_conjTranspose,ih]

private theorem head_exchange (n : Nat) (b c : Bool) :
    head (n:=n) b * head c + head c * head b = if b != c then 1 else 0 := by
  cases b <;> cases c <;>
    simp [head,fromBlocks_multiply,fromBlocks_add]

private theorem head_tail_exchange (n : Nat) (b : Bool) (m : Mat n) :
    head b * tail m + tail m * head b = 0 := by
  cases b <;> simp [head,tail,fromBlocks_multiply,fromBlocks_add]

private theorem tail_exchange {n : Nat} (m k : Mat n) :
    tail m * tail k + tail k * tail m = fromBlocks (m*k+k*m) 0 0 (m*k+k*m) := by
  simp [tail,fromBlocks_multiply,fromBlocks_add]

/-- All signed operators, not just their quadratic readings, satisfy CAR. -/
theorem exchange (n : Nat) (i j : Fin n) (b c : Bool) :
    mode n i b * mode n j c + mode n j c * mode n i b =
      if (b != c) && decide (i = j) then 1 else 0 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun i => ?_) i
    · refine Fin.cases ?_ (fun j => ?_) j
      · simpa using head_exchange n b c
      · simpa [Ne.symm (Fin.succ_ne_zero j)] using head_tail_exchange n b (mode n j c)
    · refine Fin.cases ?_ (fun j => ?_) j
      · rw [mode_succ, mode_zero, add_comm (tail (mode n i b) * head c)]
        simpa using head_tail_exchange n c (mode n i b)
      · rw [mode_succ, mode_succ, tail_exchange, ih]
        simp only [Fin.succ_inj]
        split <;> simp

/-- The bit corresponding to a positive mode is unoccupied. -/
def occupation : (n : Nat) → (Fin n → Bool) → Bits n
  | 0, _ => ()
  | n+1, p =>
    let v := occupation n (fun i => p i.succ)
    if p 0 then Sum.inl v else Sum.inr v

def expectation (n : Nat) (p : Fin n → Bool) (M : Mat n) : ℂ :=
  M (occupation n p) (occupation n p)

@[simp] theorem expectation_one (n : Nat) (p : Fin n → Bool) :
    expectation n p 1 = 1 := by simp [expectation]

theorem expectation_reading (n : Nat) (p : Fin n → Bool) (i : Fin n) :
    expectation n p (mode n i false * (mode n i false)ᴴ) = if p i then 1 else 0 := by
  rw [star_mode]
  change expectation n p (mode n i false * mode n i true) = _
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun i => ?_) i
    · cases h : p 0 <;> simp [expectation,occupation,h,head,
        fromBlocks_multiply]
    · have hw := ih (fun i : Fin n => p i.succ) i
      rw [mode_succ, mode_succ]
      cases h : p 0 <;> simpa [expectation,occupation,h,tail,
        fromBlocks_multiply] using hw

/-- The vector state of the selected occupation basis vector. -/
noncomputable def occupationState (n : Nat) (p : Fin n → Bool) :
    Mat n →ₚ[ℂ] ℂ where
  toFun := expectation n p
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  monotone' := by
    intro M N h
    exact sub_nonneg.mp (show 0 ≤ (N - M) (occupation n p) (occupation n p) from
      (Matrix.le_iff.mp h).diag_nonneg)

theorem occupationState_one (n : Nat) (p : Fin n → Bool) :
    occupationState n p 1 = 1 := expectation_one n p

theorem occupationState_reading (n : Nat) (p : Fin n → Bool) (i : Fin n) :
    occupationState n p (mode n i false * (mode n i false)ᴴ) =
      if p i then 1 else 0 := expectation_reading n p i

/-- Occupation parity: each generator changes parity. -/
def parity : (n : Nat) → Bits n → ℂ
  | 0, _ => 1
  | n+1, Sum.inl v => parity n v
  | n+1, Sum.inr v => -parity n v

theorem parity_squared (n : Nat) (v : Bits n) : parity n v * parity n v = 1 := by
  induction n with
  | zero => simp [parity]
  | succ n ih => cases v <;> simp [parity, ih]

def grading (n : Nat) : Mat n := diagonal (parity n)

theorem grading_succ (n : Nat) : grading (n+1) = tail (grading n) := by
  ext (i|i) (j|j) <;> simp [grading,tail,parity,diagonal_apply]

theorem grading_sq (n : Nat) : grading n * grading n = 1 := by
  rw [grading,diagonal_mul_diagonal]
  ext v w
  simp [diagonal_apply, parity_squared, Matrix.one_apply]

theorem grading_anticomm (n : Nat) (i : Fin n) (b : Bool) :
    grading n * mode n i b + mode n i b * grading n = 0 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [grading_succ,mode_zero,add_comm (tail (grading n) * head b)]
      exact head_tail_exchange n b (grading n)
    · rw [grading_succ,mode_succ,tail_exchange,ih]
      exact fromBlocks_zero

/-- The first-mode inclusion. The lower block implements the parity sign
that each existing creation or annihilation operator acquires. -/
def liftMatrix (n : Nat) (M : Mat n) : Mat (n+1) :=
  fromBlocks M 0 0 (grading n * M * grading n)

theorem include_one (n : Nat) : liftMatrix n 1 = 1 := by
  simp only [liftMatrix,mul_one,grading_sq,fromBlocks_one]

theorem include_mul (n : Nat) (M N : Mat n) :
    liftMatrix n (M*N) = liftMatrix n M * liftMatrix n N := by
  unfold liftMatrix
  rw [fromBlocks_multiply]
  simp only [mul_zero,zero_mul,add_zero,zero_add]
  have h : grading n * M * grading n * (grading n * N * grading n) =
      grading n * (M * N) * grading n := by
    simp only [← mul_assoc]
    rw [mul_assoc (grading n * M), grading_sq, mul_one]
  rw [h,←mul_assoc]

theorem include_add (n : Nat) (M N : Mat n) :
    liftMatrix n (M+N) = liftMatrix n M + liftMatrix n N := by
  simp [liftMatrix,fromBlocks_add,mul_add,add_mul]

theorem include_smul (n : Nat) (z : ℂ) (M : Mat n) :
    liftMatrix n (z • M) = z • liftMatrix n M := by
  simp [liftMatrix,fromBlocks_smul]

theorem include_mode (n : Nat) (i : Fin n) (b : Bool) :
    liftMatrix n (mode n i b) = mode (n+1) i.succ b := by
  rw [mode_succ,liftMatrix,tail]
  have h : grading n * mode n i b = -(mode n i b * grading n) :=
    eq_neg_of_add_eq_zero_left (grading_anticomm n i b)
  rw [h,neg_mul,mul_assoc,grading_sq,mul_one]

def inclusion (n : Nat) : Mat n →ₐ[ℂ] Mat (n+1) where
  toFun := liftMatrix n
  map_one' := include_one n
  map_zero' := by simp [liftMatrix]
  map_add' := include_add n
  map_mul' := include_mul n
  commutes' z := by
    simp only [Algebra.algebraMap_eq_smul_one,include_smul,include_one]

/-- The finite matrices have no inaccessible part: all four blocks are
obtained by products of modes and lifted lower-stage matrices. -/
theorem gen_full (n : Nat) (S : Subalgebra ℂ (Mat n))
    (hS : ∀ i b, mode n i b ∈ S) (M : Mat n) : M ∈ S := by
  induction n with
  | zero =>
    have h : M = (M () ()) • (1 : Mat 0) := by
      ext ⟨⟩ ⟨⟩
      simp
    exact h.symm ▸ S.smul_mem (S.one_mem) _
  | succ n ih =>
    have lift (M : Mat n) : liftMatrix n M ∈ S :=
      ih (S.comap (inclusion n))
        (fun i b => show liftMatrix n (mode n i b) ∈ S from
          include_mode n i b ▸ hS i.succ b) M
    have hu : head (n:=n) false ∈ S := hS 0 false
    have hd : head (n:=n) true ∈ S := hS 0 true
    have top (M : Mat n) : (fromBlocks M 0 0 0 : Mat (n+1)) ∈ S := by
      have h := S.mul_mem (S.mul_mem hu hd) (lift M)
      simpa [head,liftMatrix,fromBlocks_multiply] using h
    have upper (M : Mat n) : (fromBlocks 0 M 0 0 : Mat (n+1)) ∈ S := by
      have h := S.mul_mem (top M) hu
      simpa [head,fromBlocks_multiply] using h
    have lower (M : Mat n) : (fromBlocks 0 0 M 0 : Mat (n+1)) ∈ S := by
      have h := S.mul_mem hd (top M)
      simpa [head,fromBlocks_multiply] using h
    have bot (M : Mat n) : (fromBlocks 0 0 0 M : Mat (n+1)) ∈ S := by
      have h := S.mul_mem (lower M) hu
      simpa [head,fromBlocks_multiply] using h
    have h := S.add_mem (S.add_mem (top (toBlocks₁₁ M)) (upper (toBlocks₁₂ M)))
      (S.add_mem (lower (toBlocks₂₁ M)) (bot (toBlocks₂₂ M)))
    have hr : fromBlocks (toBlocks₁₁ M) (toBlocks₁₂ M) (toBlocks₂₁ M) (toBlocks₂₂ M) = M := by
      ext (i|i) (j|j) <;> rfl
    simpa [fromBlocks_add,hr] using h

/-- The concrete finite model has exactly one state with the given readings. -/
theorem occupationState_unique (n : Nat) (p : Fin n → Bool)
    (φ : Mat n →ₚ[ℂ] ℂ) (h1 : φ 1 = 1)
    (hr : ∀ i, φ (mode n i false * (mode n i false)ᴴ) = if p i then 1 else 0) :
    φ = occupationState n p := by
  let ψ := fun i : Fin n => mode n i false
  have hl (l : Bool × Fin n) : letter ψ l = mode n l.2 l.1 := by
    obtain ⟨b,i⟩ := l
    cases b
    · rfl
    · exact star_mode n i false
  have hex : FermionExchange ψ := by
    intro l m
    simp only [hl]
    rw [exchange]
  let modes : Set (Mat n) := Set.range (fun l : Bool × Fin n => mode n l.2 l.1)
  have hwords : ↑(Submonoid.closure modes) ⊆ Set.range (word ψ) := by
    intro x hx
    induction hx using Submonoid.closure_induction with
    | mem x hx =>
      obtain ⟨l, rfl⟩ := hx
      exact ⟨[l], by simp [word,hl]⟩
    | one => exact ⟨[],rfl⟩
    | mul x y _ _ hx hy =>
      obtain ⟨ls,rfl⟩ := hx
      obtain ⟨ms,rfl⟩ := hy
      exact ⟨ls ++ ms, word_append ψ ls ms⟩
  ext X
  have hg : X ∈ Algebra.adjoin ℂ modes := gen_full n _ (fun i b =>
    Algebra.subset_adjoin (show mode n i b ∈ modes from ⟨(b,i),rfl⟩)) X
  change X ∈ (Algebra.adjoin ℂ modes).toSubmodule at hg
  rw [Algebra.adjoin_eq_span] at hg
  exact signed_span_unique p ψ hex φ _ h1 (occupationState_one n p) hr
    (occupationState_reading n p) (Submodule.span_mono hwords hg)

theorem finite_determination (n : Nat) (p : Fin n → Bool) :
    ∃! φ : Mat n →ₚ[ℂ] ℂ, φ 1 = 1 ∧ ∀ i,
      φ (mode n i false * (mode n i false)ᴴ) = if p i then 1 else 0 := by
  exact ⟨occupationState n p,
    ⟨occupationState_one n p, occupationState_reading n p⟩,
    fun φ h => occupationState_unique n p φ h.1 h.2⟩

end FieldTheory.Vacuum.Finite
end

section
/-! The forward implication uses universality only to obtain a representation.
The reverse implication (uniqueness) needs no faithfulness of that representation. -/

namespace FieldTheory.Vacuum.Universal

open scoped ComplexOrder MatrixOrder

section Pullback

variable {A B I : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [DecidableEq I]

/-- Positivity of a representation follows by testing squares and their
finite sums. Injectivity, surjectivity, and any norm estimate are irrelevant. -/
theorem monotone_rep (π : A →⋆ₐ[ℂ] B) : Monotone π := by
  have pos (x : A) (hx : 0 ≤ x) : 0 ≤ π x := by
    have hx' := StarOrderedRing.nonneg_iff.mp hx
    clear hx
    induction hx' using AddSubmonoid.closure_induction with
    | mem x hx =>
      obtain ⟨y,rfl⟩ := hx
      rw [map_mul,map_star]
      exact star_mul_self_nonneg _
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_nonneg hx hy
  intro x y h
  exact sub_nonneg.mp (by simpa only [map_sub] using pos (y-x) (sub_nonneg.mpr h))

/-- Pull back a state along a representation. -/
def pullback (π : A →⋆ₐ[ℂ] B) (ω : State B) : State A where
  toLinearMap := ω.toLinearMap.comp π.toAlgHom.toLinearMap
  monotone' := ω.monotone'.comp (monotone_rep π)

@[simp] theorem pullback_apply (π : A →⋆ₐ[ℂ] B) (ω : State B) (x : A) :
    pullback π ω x = ω (π x) := rfl

/-- A single signed occupation representation supplies existence. All
agreement and completion on the source follow independently from word uniqueness. -/
theorem signed_determination_of_representation (p : I → Bool) (ψ : I → A)
    (hex : FermionExchange ψ)
    (dense : Dense (↑(Submodule.span ℂ (Set.range (word ψ))) : Set A))
    (π : A →⋆ₐ[ℂ] B) (ω : State B) (h1 : ω 1 = 1)
    (read : ∀ i, ω (π (ψ i) * star (π (ψ i))) = if p i then 1 else 0) :
    ∃! φ : State A, φ 1 = 1 ∧ ∀ i,
      φ (ψ i * star (ψ i)) = if p i then 1 else 0 := by
  let φ := pullback π ω
  have φ1 : φ 1 = 1 := by simp [φ,h1]
  have φr i : φ (ψ i * star (ψ i)) = if p i then 1 else 0 := by
    simpa only [φ,pullback_apply,map_mul,map_star] using read i
  refine ⟨φ,⟨φ1,φr⟩,?_⟩
  intro φ' hφ'
  exact signed_CStar_unique p ψ hex φ' φ hφ'.1 φ1 hφ'.2 φr dense

end Pullback

end FieldTheory.Vacuum.Universal
end

section
/-! The global occupation representation on the Hilbert space of finite
sets of modes. The bounded maps are constructed directly on ℓ². -/

namespace FieldTheory.Vacuum.GlobalOccupation

open scoped lp
open Finset

noncomputable section

abbrev Occupation := ℓ²(Finset ℕ, ℂ)
abbrev Operators := Occupation →L[ℂ] Occupation

def toggle (i : ℕ) (s : Finset ℕ) : Finset ℕ :=
  if i ∈ s then s.erase i else insert i s

@[simp] theorem mem_toggle_self (i : ℕ) (s : Finset ℕ) :
    i ∈ toggle i s ↔ i ∉ s := by by_cases h : i ∈ s <;> simp [toggle,h]

theorem mem_toggle_other {i j : ℕ} (hij : i ≠ j) (s : Finset ℕ) :
    i ∈ toggle j s ↔ i ∈ s := by by_cases h : j ∈ s <;> simp [toggle,h,hij]

@[simp] theorem toggle_toggle (i : ℕ) (s : Finset ℕ) : toggle i (toggle i s) = s := by
  by_cases h : i ∈ s
  · simp [toggle, h, Finset.insert_erase h]
  · simp [toggle, h]

theorem toggle_commute {i j : ℕ} (h : i ≠ j) (s : Finset ℕ) :
    toggle i (toggle j s) = toggle j (toggle i s) := by
  ext k
  by_cases ki : k = i
  · subst k
    rw [mem_toggle_self, mem_toggle_other h, mem_toggle_other h, mem_toggle_self]
  by_cases kj : k = j
  · subst k
    rw [mem_toggle_other ki, mem_toggle_self, mem_toggle_self, mem_toggle_other ki]
  · simp only [mem_toggle_other ki, mem_toggle_other kj]

def toggleEquiv (i : ℕ) : Finset ℕ ≃ Finset ℕ where
  toFun := toggle i
  invFun := toggle i
  left_inv := toggle_toggle i
  right_inv := toggle_toggle i

/-- Reindex a square-summable vector along a bijection. -/
noncomputable def permute (e : Finset ℕ ≃ Finset ℕ) (f : Occupation) : Occupation :=
  ⟨fun s => f (e s), by
    apply memℓp_gen
    exact (e.summable_iff).mpr ((lp.memℓp f).summable (by norm_num))⟩

theorem permute_norm (e : Finset ℕ ≃ Finset ℕ) (f : Occupation) :
    ‖permute e f‖ = ‖f‖ := by
  have hq : (2 : ENNReal).toReal = (2 : ℝ) := by norm_num
  have hh (x : Occupation) : ‖x‖ ^ (2 : ℝ) = ∑' s, ‖x s‖ ^ (2 : ℝ) := by
    simpa only [hq] using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) x
  have he : ‖permute e f‖ ^ (2 : ℝ) = ‖f‖ ^ (2 : ℝ) := by
    rw [hh, hh]
    exact e.tsum_eq (fun s : Finset ℕ => ‖f s‖ ^ (2 : ℝ))
  simp only [Real.rpow_two] at he
  nlinarith [norm_nonneg (permute e f), norm_nonneg f]

/-- A pointwise weight of magnitude at most one, followed by reindexing. -/
noncomputable def weightedToggle (i : ℕ) (w : Finset ℕ → ℂ)
    (hw : ∀ s, ‖w s‖ ≤ 1) : Operators := by
  let h (f : Occupation) := permute (toggleEquiv i) f
  let act (f : Occupation) : Occupation :=
    ⟨fun s => w s * h f s, (lp.memℓp (h f)).mono' (by
      intro s
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hw s))⟩
  let A : Occupation →ₗ[ℂ] Occupation :=
    { toFun := act
      map_add' := fun f g => lp.ext (funext fun _ => mul_add _ _ _)
      map_smul' := fun z f => lp.ext (funext fun _ => mul_left_comm _ _ _) }
  exact A.mkContinuous 1 (fun f => by
    rw [one_mul, ← permute_norm (toggleEquiv i) f]
    apply lp.norm_mono (by norm_num)
    intro s
    change ‖w s * h f s‖ ≤ ‖h f s‖
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hw s))

/-- The Koszul sign counts precisely the occupied labels below the slot. -/
def sign (i : ℕ) (s : Finset ℕ) : ℂ := (-1) ^ (s.filter (· < i)).card

@[simp] theorem sign_sq (i : ℕ) (s : Finset ℕ) : sign i s * sign i s = 1 := by
  simp [sign, ← mul_pow]

@[simp] theorem norm_sign (i : ℕ) (s : Finset ℕ) : ‖sign i s‖ = 1 := by simp [sign]
@[simp] theorem star_sign (i : ℕ) (s : Finset ℕ) : star (sign i s) = sign i s := by simp [sign]

theorem sign_toggle_above {i j : ℕ} (h : j ≤ i) (s : Finset ℕ) :
    sign j (toggle i s) = sign j s := by
  have hn : ¬ i < j := not_lt_of_ge h
  by_cases hi : i ∈ s
  · rw [sign, toggle, ite_eq_left hi, Finset.filter_erase]
    have ha : i ∉ s.filter (· < j) := fun hm => hn (Finset.mem_filter.mp hm).2
    rw [Finset.erase_eq_of_notMem ha]
    rfl
  · simp [sign, toggle,hi,Finset.filter_insert,hn]

theorem sign_toggle_below {i j : ℕ} (h : i < j) (s : Finset ℕ) :
    sign j (toggle i s) = -sign j s := by
  by_cases hi : i ∈ s
  · have hf : i ∈ s.filter (· < j) := Finset.mem_filter.mpr ⟨hi,h⟩
    have hc : ((s.filter (· < j)).erase i).card + 1 = (s.filter (· < j)).card := by
      have := Finset.card_erase_of_mem hf
      have hp := Finset.card_pos.mpr ⟨i,hf⟩
      omega
    rw [sign, toggle, ite_eq_left hi, Finset.filter_erase, sign, ← hc, pow_succ]
    ring
  · have hf : i ∉ s.filter (· < j) := fun hm => hi (Finset.mem_filter.mp hm).1
    rw [sign, toggle, ite_eq_right hi, Finset.filter_insert, ite_eq_left h, Finset.card_insert_of_notMem hf,
      pow_succ, sign]
    ring

/-- False removes a particle, true inserts one. The output-set coordinate
determines which of the two complementary cases is enabled. -/
def weight (i : ℕ) (b : Bool) (s : Finset ℕ) : ℂ :=
  if decide (i ∈ s) = b then sign i s else 0

@[simp] theorem star_weight (i : ℕ) (b : Bool) (s : Finset ℕ) :
    star (weight i b s) = weight i b s := by unfold weight; split <;> simp

theorem weight_norm (i : ℕ) (b : Bool) (s : Finset ℕ) : ‖weight i b s‖ ≤ 1 := by
  unfold weight
  split <;> simp

def ladder (i : ℕ) (b : Bool) : Operators := weightedToggle i (weight i b) (weight_norm i b)

@[simp] theorem ladder_apply (i : ℕ) (b : Bool) (f : Occupation) (s : Finset ℕ) :
    ladder i b f s = weight i b s * f (toggle i s) := rfl

theorem weight_toggle_self (i : ℕ) (b : Bool) (s : Finset ℕ) :
    weight i b (toggle i s) = weight i (!b) s := by
  cases b <;> by_cases hi : i ∈ s <;>
    simp [weight, hi, sign_toggle_above (le_refl i)]

theorem weight_toggle_above {i j : ℕ} (h : j < i) (b : Bool) (s : Finset ℕ) :
    weight j b (toggle i s) = weight j b s := by
  simp [weight, mem_toggle_other h.ne, sign_toggle_above h.le]

theorem weight_toggle_below {i j : ℕ} (h : i < j) (b : Bool) (s : Finset ℕ) :
    weight j b (toggle i s) = -weight j b s := by
  cases b <;> by_cases hj : j ∈ s <;> simp [weight, hj, mem_toggle_other h.ne', sign_toggle_below h]

theorem ladder_adjoint (i : ℕ) (b : Bool) : star (ladder i b) = ladder i (!b) := by
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_right ℂ
  intro g
  change inner ℂ ((ContinuousLinearMap.adjoint (ladder i b)) f) g = _
  rw [ContinuousLinearMap.adjoint_inner_left, lp.inner_eq_tsum, lp.inner_eq_tsum]
  calc
    (∑' s : Finset ℕ, inner ℂ (f s) (ladder i b g s)) =
        ∑' s : Finset ℕ, inner ℂ (f (toggle i s)) (ladder i b g (toggle i s)) :=
      ((toggleEquiv i).tsum_eq (fun s : Finset ℕ => inner ℂ (f s) (ladder i b g s))).symm
    _ = _ := by
      congr 1
      funext s
      simp only [ladder_apply, toggle_toggle, weight_toggle_self]
      simp only [← smul_eq_mul, inner_smul_left, inner_smul_right]
      change weight i (!b) s * _ = star (weight i (!b) s) * _
      rw [star_weight]

theorem ladder_exchange (i j : ℕ) (b c : Bool) :
    ladder i b * ladder j c + ladder j c * ladder i b =
      if i = j ∧ b ≠ c then 1 else 0 := by
  apply ContinuousLinearMap.ext
  intro f
  apply lp.ext
  funext s
  by_cases he : i = j
  · subst j
    change weight i b s * (weight i c (toggle i s) * f (toggle i (toggle i s))) +
      weight i c s * (weight i b (toggle i s) * f (toggle i (toggle i s))) = _
    simp only [toggle_toggle, weight_toggle_self]
    cases b <;> cases c <;> by_cases hs : i ∈ s <;>
      simp [weight, hs, ← mul_assoc]
  · rw [ite_eq_right (fun h => he h.1)]
    change weight i b s * (weight j c (toggle i s) * f (toggle j (toggle i s))) +
      weight j c s * (weight i b (toggle j s) * f (toggle i (toggle j s))) = 0
    rw [toggle_commute he s]
    rcases lt_or_gt_of_ne he with h | h
    · rw [weight_toggle_below h, weight_toggle_above h]
      ring
    · rw [weight_toggle_above h, weight_toggle_below h]
      ring

/-- The state vector before the particle/hole sign change. It has exactly
one nonzero coefficient, at the empty occupation. -/
def vacuum : Occupation := lp.single 2 ∅ 1

theorem annihilator_kills_empty (i : ℕ) : ladder i false vacuum = 0 := by
  apply lp.ext
  funext s
  rw [ladder_apply]
  by_cases hi : i ∈ s
  · simp [weight,hi]
  · have hs : toggle i s ≠ ∅ := by
      intro h
      have hm := (mem_toggle_self i s).mpr hi
      simp [h] at hm
    simp [vacuum,lp.single_apply,Pi.single_eq_of_ne hs,weight,hi]

open scoped ComplexOrder in
/-- The empty-set vector defines a positive continuous functional on the
full bounded-operator C*-algebra. -/
def vacuumState : Operators →ₚ[ℂ] ℂ where
  toLinearMap :=
    { toFun := fun A => inner ℂ vacuum (A vacuum)
      map_add' := fun A B => by change inner ℂ _ (A vacuum + B vacuum) = _; rw [inner_add_right]
      map_smul' := fun a A => by
        change inner ℂ _ (a • A vacuum) = a * _
        rw [inner_smul_right] }
  monotone' := by
    intro A B h
    apply sub_nonneg.mp
    have hp := (ContinuousLinearMap.le_def.mp h).inner_nonneg_right vacuum
    change 0 ≤ inner ℂ vacuum (B vacuum - A vacuum) at hp
    rw [inner_sub_right] at hp
    exact hp

@[simp] theorem vacuumState_apply (A : Operators) : vacuumState A = inner ℂ vacuum (A vacuum) := rfl

@[simp] theorem vacuumState_one : vacuumState 1 = 1 := by
  change inner ℂ vacuum vacuum = 1
  unfold vacuum
  rw [lp.inner_single_left, lp.single_apply_self, inner_self_eq_norm_sq_to_K, norm_one]
  norm_num

theorem vacuumState_number (i : ℕ) :
    vacuumState (ladder i true * ladder i false) = 0 := by
  rw [vacuumState_apply]
  change inner ℂ vacuum (ladder i true (ladder i false vacuum)) = 0
  rw [annihilator_kills_empty, map_zero, inner_zero_right]

theorem vacuumState_complement (i : ℕ) :
    vacuumState (ladder i false * ladder i true) = 1 := by
  have h := congrArg vacuumState (ladder_exchange i i false true)
  rw [map_add, vacuumState_number, add_zero] at h
  have he : (if i = i ∧ false ≠ true then (1 : Operators) else 0) = 1 := by simp
  rw [he, vacuumState_one] at h
  exact h

/-- Undo the particle-hole exchange on negative-frequency modes. The
Hilbert space and empty vacuum themselves are independent of the signs. -/
def signedMode (p : ℕ → Bool) (i : ℕ) : Operators := ladder i (!p i)

theorem signed_reading (p : ℕ → Bool) (i : ℕ) :
    vacuumState (signedMode p i * star (signedMode p i)) = if p i then 1 else 0 := by
  cases h : p i
  · simpa [signedMode,h,ladder_adjoint] using vacuumState_number i
  · simpa [signedMode,h,ladder_adjoint] using vacuumState_complement i

theorem signedMode_exchange (p : ℕ → Bool) : FermionExchange (signedMode p) := by
  rintro ⟨b,i⟩ ⟨c,j⟩
  by_cases hij : i = j
  · subst j
    cases h : p i <;> cases b <;> cases c <;>
      simp [signedMode,letter,h,ladder_adjoint,ladder_exchange]
  · cases hi : p i <;> cases hj : p j <;> cases b <;> cases c <;>
      simp [signedMode,letter,hi,hj,ladder_adjoint,ladder_exchange,hij]

/-- The CAR imply the orthogonal-mode norm bound without choosing a
simultaneous eigenbasis of the occupation operators. -/
theorem finite_field_bound (p : ℕ → Bool) (s : Finset ℕ) (z : ℕ → ℂ) :
    ‖∑ i ∈ s, z i • signedMode p i‖ ≤ Real.sqrt (∑ i ∈ s, ‖z i‖ ^ 2) := by
  let A : Operators := ∑ i ∈ s, z i • signedMode p i
  let q : ℝ := ∑ i ∈ s, ‖z i‖ ^ 2
  have hq : 0 ≤ q := by dsimp [q]; positivity
  let b (i : ℕ) : Operators := z i • signedMode p i
  have hpair (i j : ℕ) : b i * star (b j) + star (b j) * b i =
      if i = j then ((‖z i‖ ^ 2 : ℝ) : ℂ) • (1 : Operators) else 0 := by
    have hx : signedMode p i * star (signedMode p j) +
        star (signedMode p j) * signedMode p i = if i = j then 1 else 0 := by
      simpa [letter] using signedMode_exchange p (false,i) (true,j)
    unfold b
    rw [star_smul, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm]
    rw [smul_comm (star (z j)) (z i)]
    have hfact : z i • (star (z j) • (signedMode p i * star (signedMode p j))) +
        z i • (star (z j) • (star (signedMode p j) * signedMode p i)) =
        z i • (star (z j) • (if i = j then (1 : Operators) else 0)) := by
      rw [← hx]
      simp only [smul_add]
    rw [hfact]
    by_cases hij : i = j
    · subst j
      have hs : z i * star (z i) = ((‖z i‖ ^ 2 : ℝ) : ℂ) := by
        simpa using Complex.mul_conj' (z i)
      simp only [ite_true, smul_smul]
      rw [hs]
    · simp only [ite_eq_right hij]
      ext f
      change z i • (star (z j) • (0 : ℂ)) = 0
      simp
  have hex : A * star A + star A * A = (q : ℂ) • (1 : Operators) := by
    change (∑ i ∈ s, b i) * star (∑ i ∈ s, b i) +
      star (∑ i ∈ s, b i) * (∑ i ∈ s, b i) = _
    have hsStar : star (∑ i ∈ s, b i) = ∑ i ∈ s, star (b i) := star_sum s b
    rw [hsStar]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm (s := s) (t := s) (f := fun j i => star (b j) * b i)]
    simp only [← Finset.sum_add_distrib, hpair]
    calc
      _ = ∑ i ∈ s, ((‖z i‖ ^ 2 : ℝ) : ℂ) • (1 : Operators) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.sum_eq_single_of_mem i hi]
        · simp
        · intro j hj hij
          simp [Ne.symm hij]
      _ = _ := by rw [← Finset.sum_smul]; simp [q]
  apply A.opNorm_le_bound (Real.sqrt_nonneg q)
  intro f
  have h := congrArg (fun T : Operators => (inner ℂ f (T f)).re) hex
  have h₁ : inner ℂ f ((A * star A) f) = inner ℂ ((star A) f) ((star A) f) := by
    change inner ℂ f (A ((star A) f)) = _
    simpa only [← ContinuousLinearMap.star_eq_adjoint, star_star] using
      ContinuousLinearMap.adjoint_inner_right (star A) f ((star A) f)
  have h₂ : inner ℂ f ((star A * A) f) = inner ℂ (A f) (A f) :=
    ContinuousLinearMap.adjoint_inner_right A f (A f)
  change (inner ℂ f ((A * star A) f + (star A * A) f)).re =
      (inner ℂ f ((q : ℂ) • f)).re at h
  rw [inner_add_right, h₁, h₂, inner_smul_right] at h
  simp only [inner_self_eq_norm_sq_to_K] at h
  change (((‖(star A) f‖ : ℝ) : ℂ) ^ 2 + ((‖A f‖ : ℝ) : ℂ) ^ 2).re =
    ((q : ℂ) * ((‖f‖ : ℝ) : ℂ) ^ 2).re at h
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_add,
    Complex.ofReal_re] at h
  have hh : ‖A f‖ ^ 2 ≤ (Real.sqrt q * ‖f‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hq]
    nlinarith [sq_nonneg ‖(star A) f‖]
  nlinarith [norm_nonneg (A f), mul_nonneg (Real.sqrt_nonneg q) (norm_nonneg f)]

abbrev ModeSpace := ℓ²(ℕ, ℂ)

def coefficients : (ℕ →₀ ℂ) →ₗ[ℂ] ModeSpace :=
  Finsupp.lsum ℂ (lp.lsingle 2)

theorem coefficients_dense : DenseRange coefficients := by
  intro f
  apply mem_closure_of_tendsto ((lp.hasSum_single (p := 2) (by norm_num) f).tendsto_sum_nat)
  apply Filter.Eventually.of_forall
  intro n
  refine ⟨∑ i ∈ Finset.range n, Finsupp.single i (f i), ?_⟩
  simp [coefficients, Finsupp.lsum_single, lp.lsingle_apply]

def finiteField (p : ℕ → Bool) : (ℕ →₀ ℂ) →ₗ[ℂ] Operators :=
  Finsupp.lsum ℂ fun i => LinearMap.toSpanSingleton ℂ Operators (signedMode p i)

theorem finiteField_bound (p : ℕ → Bool) (z : ℕ →₀ ℂ) :
    ‖finiteField p z‖ ≤ ‖coefficients z‖ := by
  have hnorm : ‖coefficients z‖ ^ 2 = ∑ i ∈ z.support, ‖z i‖ ^ 2 := by
    unfold coefficients
    rw [Finsupp.lsum_apply]
    simpa [Finsupp.sum, lp.lsingle_apply, Real.rpow_two] using
      lp.norm_sum_single (p := 2) (by norm_num) (fun i : ℕ => z i) z.support
  unfold finiteField
  rw [Finsupp.lsum_apply]
  simp only [Finsupp.sum, LinearMap.toSpanSingleton_apply]
  simpa only [← hnorm, Real.sqrt_sq (norm_nonneg _)] using finite_field_bound p z.support z

/-- The concrete field map on all square-summable mode coefficients. -/
def completedField (p : ℕ → Bool) : ModeSpace →L[ℂ] Operators :=
  (finiteField p).extendOfNorm coefficients

theorem completedField_single (p : ℕ → Bool) (i : ℕ) (c : ℂ) :
    completedField p (lp.single 2 i c) = c • signedMode p i := by
  have he := (finiteField p).extendOfNorm_eq (e := coefficients) coefficients_dense
    ⟨1, fun z => by simpa only [one_mul] using finiteField_bound p z⟩ (Finsupp.single i c)
  simpa [completedField, coefficients, finiteField, Finsupp.lsum_single, lp.lsingle_apply] using he

end
end FieldTheory.Vacuum.GlobalOccupation
end
