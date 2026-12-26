/-!
Pure Lean 4 (v4.33.1) formalization of the finite-probability core for:
  "SZK = PZK Under Expected-Time Simulation via Causal Tree-Domination
   and Factored XOR Commitments" (IIS-O-0007).

Zero external dependencies, zero axioms beyond Lean's standard core,
zero `sorry`, zero `native_decide`, zero elaboration-time execution.
-/

namespace SzkPzk

/-! ## 1. Integer absolute value, finite sums, and finite maxima -/

def iabs (x : Int) : Int := if 0 ≤ x then x else -x

theorem iabs_nonneg (x : Int) : 0 ≤ iabs x := by
  unfold iabs; split <;> omega

theorem le_iabs (x : Int) : x ≤ iabs x := by
  unfold iabs; split <;> omega

theorem neg_le_iabs (x : Int) : -x ≤ iabs x := by
  unfold iabs; split <;> omega

theorem iabs_le_iff (x b : Int) : iabs x ≤ b ↔ -b ≤ x ∧ x ≤ b := by
  unfold iabs; split <;> omega

theorem iabs_zero : iabs 0 = 0 := by
  unfold iabs; omega

theorem iabs_neg (x : Int) : iabs (-x) = iabs x := by
  unfold iabs; split <;> split <;> omega

theorem iabs_mul (x y : Int) : iabs (x * y) = iabs x * iabs y := by
  unfold iabs
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
  · have hxy : 0 ≤ x * y := Int.mul_nonneg hx hy
    simp [hx, hy, hxy]
  · have hny : 0 ≤ -y := by omega
    have hxy : 0 ≤ -(x * y) := by
      rw [← Int.mul_neg]
      exact Int.mul_nonneg hx hny
    by_cases h0 : x * y = 0
    · simp [hx, hy, h0, Int.mul_neg]
    · have hnot : ¬ 0 ≤ x * y := by omega
      simp [hx, hy, hnot, Int.mul_neg]
  · have hnx : 0 ≤ -x := by omega
    have hxy : 0 ≤ -(x * y) := by
      rw [← Int.neg_mul]
      exact Int.mul_nonneg hnx hy
    by_cases h0 : x * y = 0
    · simp [hx, hy, h0, Int.neg_mul]
    · have hnot : ¬ 0 ≤ x * y := by omega
      simp [hx, hy, hnot, Int.neg_mul]
  · have hnx : 0 ≤ -x := by omega
    have hny : 0 ≤ -y := by omega
    have hxy : 0 ≤ x * y := by
      have h := Int.mul_nonneg hnx hny
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at h
      exact h
    simp [hx, hy, hxy, Int.neg_mul, Int.mul_neg, Int.neg_neg]

theorem iabs_mul_le (x y A B : Int) (hx : iabs x ≤ A) (hy : iabs y ≤ B) :
    iabs (x * y) ≤ A * B := by
  rw [iabs_mul]
  exact Int.mul_le_mul hx hy (iabs_nonneg y) (Int.le_trans (iabs_nonneg x) hx)

def finSum : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => f ⟨0, Nat.zero_lt_succ n⟩ + finSum n (fun i => f i.succ)

theorem finSum_const_zero (n : Nat) : finSum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [finSum, ih]

theorem finSum_add (n : Nat) (f g : Fin n → Int) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum]
    rw [ih]
    omega

theorem finSum_sub (n : Nat) (f g : Fin n → Int) :
    finSum n (fun i => f i - g i) = finSum n f - finSum n g := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum]
    rw [ih]
    omega

theorem finSum_nonneg (n : Nat) (f : Fin n → Int) (hf : ∀ i, 0 ≤ f i) :
    0 ≤ finSum n f := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum]
    have h0 := hf ⟨0, Nat.zero_lt_succ n⟩
    have hr := ih (fun i => f i.succ) (fun i => hf i.succ)
    omega

theorem finSum_le (n : Nat) (f g : Fin n → Int) (h : ∀ i, f i ≤ g i) :
    finSum n f ≤ finSum n g := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum]
    have h0 := h ⟨0, Nat.zero_lt_succ n⟩
    have hr := ih (fun i => f i.succ) (fun i => g i.succ) (fun i => h i.succ)
    omega

theorem finSum_congr (n : Nat) (f g : Fin n → Int) (h : ∀ i, f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum, h ⟨0, Nat.zero_lt_succ n⟩]
    rw [ih (fun i => f i.succ) (fun i => g i.succ) (fun i => h i.succ)]

theorem finSum_add_point0 (n : Nat) (f : Fin (n + 1) → Int) (rem : Int) :
    finSum (n + 1) (fun i => if i.val = 0 then f i + rem else f i) =
      finSum (n + 1) f + rem := by
  simp only [finSum, ↓reduceIte]
  have hrest :
      finSum n (fun i => if i.succ.val = 0 then f i.succ + rem else f i.succ) =
        finSum n (fun i => f i.succ) := by
    apply finSum_congr
    intro i
    have hne : i.succ.val ≠ 0 := Nat.succ_ne_zero i.val
    exact if_neg hne
  rw [hrest]
  omega

def finMax : (n : Nat) → (Fin (n + 1) → Int) → Int
  | 0, f => f ⟨0, Nat.zero_lt_succ 0⟩
  | n + 1, f =>
    let m := finMax n (fun i => f i.succ)
    if f ⟨0, Nat.zero_lt_succ (n + 1)⟩ ≥ m then f ⟨0, Nat.zero_lt_succ (n + 1)⟩ else m

theorem le_finMax (n : Nat) (f : Fin (n + 1) → Int) (i : Fin (n + 1)) :
    f i ≤ finMax n f := by
  induction n with
  | zero =>
    have hi : i = ⟨0, Nat.zero_lt_succ 0⟩ := by
      apply Fin.ext; omega
    subst hi
    simp [finMax]
  | succ n ih =>
    simp only [finMax]
    by_cases h0 : i.val = 0
    · have hi : i = ⟨0, Nat.zero_lt_succ (n + 1)⟩ := Fin.ext h0
      subst hi
      split <;> omega
    · have hpos : 0 < i.val := Nat.pos_of_ne_zero h0
      let j : Fin (n + 1) := ⟨i.val - 1, by omega⟩
      have hj : j.succ = i := by
        apply Fin.ext
        show i.val - 1 + 1 = i.val
        omega
      have hrec : f i ≤ finMax n (fun k => f k.succ) := by
        simpa [hj] using ih (fun k => f k.succ) j
      split <;> omega

def finArgMax : (n : Nat) → (Fin (n + 1) → Int) → Fin (n + 1)
  | 0, _ => ⟨0, Nat.zero_lt_succ 0⟩
  | n + 1, f =>
    let m := finMax n (fun i => f i.succ)
    if f ⟨0, Nat.zero_lt_succ (n + 1)⟩ ≥ m then ⟨0, Nat.zero_lt_succ (n + 1)⟩
    else (finArgMax n (fun i => f i.succ)).succ

theorem finArgMax_eq (n : Nat) (f : Fin (n + 1) → Int) :
    f (finArgMax n f) = finMax n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finArgMax, finMax]
    split
    · rfl
    · exact ih (fun i => f i.succ)

/-! ## 2. Multi-round interactive protocol trees and causal senders -/

abbrev RoundDims := List (Nat × Nat)

def Transcript : RoundDims → Type
  | [] => Unit
  | (C, A) :: rest => Fin (C + 1) × Fin (A + 1) × Transcript rest

def RecvStrategy : RoundDims → Type
  | [] => Unit
  | (C, A) :: rest => Fin (C + 1) × (Fin (A + 1) → RecvStrategy rest)

def IsLinearCausal : (dims : RoundDims) → Int → (Transcript dims → Int) → Prop
  | [], M, w => w () = M
  | (C, A) :: rest, M, w =>
    ∃ marg : Fin (C + 1) → Fin (A + 1) → Int,
      (∀ c, finSum (A + 1) (marg c) = M) ∧
      (∀ c a, IsLinearCausal rest (marg c a) (fun t => w (c, a, t)))

def IsCausal : (dims : RoundDims) → Int → (Transcript dims → Int) → Prop
  | [], M, w => 0 ≤ w () ∧ w () = M
  | (C, A) :: rest, M, w =>
    ∃ marg : Fin (C + 1) → Fin (A + 1) → Int,
      (∀ c, finSum (A + 1) (marg c) = M) ∧
      (∀ c a, IsCausal rest (marg c a) (fun t => w (c, a, t)))

theorem isCausal_to_linear (dims : RoundDims) (M : Int) (w : Transcript dims → Int)
    (h : IsCausal dims M w) : IsLinearCausal dims M w := by
  induction dims generalizing M with
  | nil => exact h.2
  | cons p rest ih =>
    rcases p with ⟨C, A⟩
    rcases h with ⟨marg, hsum, hsub⟩
    exact ⟨marg, hsum, fun c a => ih (marg c a) (fun t => w (c, a, t)) (hsub c a)⟩

theorem isCausal_of_linearCausal_nonneg (dims : RoundDims) (M : Int) (w : Transcript dims → Int)
    (hl : IsLinearCausal dims M w) (hn : ∀ t, 0 ≤ w t) : IsCausal dims M w := by
  induction dims generalizing M with
  | nil => exact ⟨hn (), hl⟩
  | cons p rest ih =>
    rcases p with ⟨C, A⟩
    rcases hl with ⟨marg, hsum, hsub⟩
    exact ⟨marg, hsum, fun c a =>
      ih (marg c a) (fun t => w (c, a, t)) (hsub c a) (fun t => hn (c, a, t))⟩

theorem isCausal_nonneg_mass (dims : RoundDims) (M : Int) (w : Transcript dims → Int)
    (h : IsCausal dims M w) : 0 ≤ M := by
  induction dims generalizing M with
  | nil => exact h.2 ▸ h.1
  | cons p rest ih =>
    rcases p with ⟨C, A⟩
    rcases h with ⟨marg, hsum, hsub⟩
    have hc := hsum ⟨0, Nat.zero_lt_succ C⟩
    rw [← hc]
    exact finSum_nonneg (A + 1) (marg ⟨0, Nat.zero_lt_succ C⟩) (fun a =>
      ih (marg ⟨0, Nat.zero_lt_succ C⟩ a) _ (hsub ⟨0, Nat.zero_lt_succ C⟩ a))

theorem isLinearCausal_sub (dims : RoundDims) (M1 M2 : Int) (w1 w2 : Transcript dims → Int)
    (h1 : IsLinearCausal dims M1 w1) (h2 : IsLinearCausal dims M2 w2) :
    IsLinearCausal dims (M1 - M2) (fun t => w1 t - w2 t) := by
  induction dims generalizing M1 M2 with
  | nil => simp [IsLinearCausal] at h1 h2 ⊢; rw [h1, h2]
  | cons p rest ih =>
    rcases p with ⟨C, A⟩
    rcases h1 with ⟨m1, hs1, hsub1⟩
    rcases h2 with ⟨m2, hs2, hsub2⟩
    refine ⟨fun c a => m1 c a - m2 c a, ?_, ?_⟩
    · intro c
      rw [finSum_sub, hs1 c, hs2 c]
    · intro c a
      exact ih (m1 c a) (m2 c a) _ _ (hsub1 c a) (hsub2 c a)

theorem isLinearCausal_add (dims : RoundDims) (M1 M2 : Int) (w1 w2 : Transcript dims → Int)
    (h1 : IsLinearCausal dims M1 w1) (h2 : IsLinearCausal dims M2 w2) :
    IsLinearCausal dims (M1 + M2) (fun t => w1 t + w2 t) := by
  induction dims generalizing M1 M2 with
  | nil => simp [IsLinearCausal] at h1 h2 ⊢; rw [h1, h2]
  | cons p rest ih =>
    rcases p with ⟨C, A⟩
    rcases h1 with ⟨m1, hs1, hsub1⟩
    rcases h2 with ⟨m2, hs2, hsub2⟩
    refine ⟨fun c a => m1 c a + m2 c a, ?_, ?_⟩
    · intro c
      rw [finSum_add, hs1 c, hs2 c]
    · intro c a
      exact ih (m1 c a) (m2 c a) _ _ (hsub1 c a) (hsub2 c a)

/-! ## 3. Exact minimax adaptive hiding advantage and causal padded envelope -/

def recvL1 : (dims : RoundDims) → RecvStrategy dims → (Transcript dims → Int) → Int
  | [], (), d => iabs (d ())
  | (_, A) :: rest, (c, sub), d =>
    finSum (A + 1) (fun a => recvL1 rest (sub a) (fun t => d (c, a, t)))

def bellmanDiff : (dims : RoundDims) → (Transcript dims → Int) → Int
  | [], d => iabs (d ())
  | (C, A) :: rest, d =>
    finMax C (fun c =>
      finSum (A + 1) (fun a => bellmanDiff rest (fun t => d (c, a, t))))

def optRecv : (dims : RoundDims) → (Transcript dims → Int) → RecvStrategy dims
  | [], _ => ()
  | (C, A) :: rest, d =>
    let c := finArgMax C (fun c' =>
      finSum (A + 1) (fun a => bellmanDiff rest (fun t => d (c', a, t))))
    (c, fun a => optRecv rest (fun t => d (c, a, t)))

theorem bellmanDiff_nonneg (dims : RoundDims) (d : Transcript dims → Int) :
    0 ≤ bellmanDiff dims d := by
  induction dims with
  | nil => exact iabs_nonneg (d ())
  | cons p rest ih =>
    rcases p with ⟨C, A⟩
    have h0 := finSum_nonneg (A + 1)
      (fun a => bellmanDiff rest (fun t => d (⟨0, Nat.zero_lt_succ C⟩, a, t)))
      (fun a => ih _)
    have hm := le_finMax C
      (fun c => finSum (A + 1) (fun a => bellmanDiff rest (fun t => d (c, a, t))))
      ⟨0, Nat.zero_lt_succ C⟩
    exact Int.le_trans h0 hm

/-- Upper bound: no adaptive deterministic receiver can exceed `bellmanDiff`. -/
theorem recvL1_le_bellmanDiff (dims : RoundDims) (R : RecvStrategy dims) (d : Transcript dims → Int) :
    recvL1 dims R d ≤ bellmanDiff dims d := by
  induction dims with
  | nil => exact Int.le_refl _
  | cons p rest ih =>
    rcases p with ⟨C, A⟩
    rcases R with ⟨c, sub⟩
    simp only [recvL1, bellmanDiff]
    have hs :
        finSum (A + 1) (fun a => recvL1 rest (sub a) (fun t => d (c, a, t))) ≤
        finSum (A + 1) (fun a => bellmanDiff rest (fun t => d (c, a, t))) :=
      finSum_le (A + 1) _ _ (fun a => ih (sub a) (fun t => d (c, a, t)))
    exact Int.le_trans hs (le_finMax C _ c)

theorem optRecv_eq_bellmanDiff (dims : RoundDims) (d : Transcript dims → Int) :
    recvL1 dims (optRecv dims d) d = bellmanDiff dims d := by
  induction dims with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨C, A⟩
    simp only [optRecv, recvL1, bellmanDiff]
    rw [finSum_congr (A + 1) _ _ (fun a => ih (fun t => d (_, a, t)))]
    exact finArgMax_eq C (fun c' =>
      finSum (A + 1) (fun a => bellmanDiff rest (fun t => d (c', a, t))))

/-- Exact minimax characterization: some adaptive receiver attains `bellmanDiff`. -/
theorem exists_recv_eq_bellmanDiff (dims : RoundDims) (d : Transcript dims → Int) :
    ∃ R : RecvStrategy dims, recvL1 dims R d = bellmanDiff dims d :=
  ⟨optRecv dims d, optRecv_eq_bellmanDiff dims d⟩

/-- Top-down slack-padded causal envelope of root mass `B`. -/
def padEnvelope : (dims : RoundDims) → Int → (Transcript dims → Int) → Transcript dims → Int
  | [], B, _, () => B
  | (_, A) :: rest, B, d, (c, a, t) =>
    let b := bellmanDiff rest (fun t' => d (c, a, t'))
    let rem := B - finSum (A + 1) (fun a' => bellmanDiff rest (fun t' => d (c, a', t')))
    let m := if a.val = 0 then b + rem else b
    padEnvelope rest m (fun t' => d (c, a, t')) t

theorem padEnvelope_isCausal (dims : RoundDims) (B : Int) (d : Transcript dims → Int)
    (hB : bellmanDiff dims d ≤ B) :
    IsCausal dims B (padEnvelope dims B d) := by
  induction dims generalizing B with
  | nil =>
    simp only [bellmanDiff] at hB
    exact ⟨Int.le_trans (iabs_nonneg (d ())) hB, rfl⟩
  | cons p rest ih =>
    rcases p with ⟨C, A⟩
    simp only [bellmanDiff] at hB
    let b : Fin (C + 1) → Fin (A + 1) → Int :=
      fun c a => bellmanDiff rest (fun t' => d (c, a, t'))
    let rem : Fin (C + 1) → Int :=
      fun c => B - finSum (A + 1) (b c)
    let marg : Fin (C + 1) → Fin (A + 1) → Int :=
      fun c a => if a.val = 0 then b c a + rem c else b c a
    refine ⟨marg, ?_, ?_⟩
    · intro c
      have h := finSum_add_point0 A (b c) (rem c)
      show finSum (A + 1) (fun i => if i.val = 0 then b c i + rem c else b c i) = B
      rw [h]
      dsimp only [rem]
      omega
    · intro c a
      have hrem_nn : 0 ≤ rem c := by
        have hle := Int.le_trans (le_finMax C (fun c' => finSum (A + 1) (b c')) c) hB
        dsimp only [rem]
        omega
      have hmarg_ge : b c a ≤ marg c a := by
        dsimp only [marg]
        split <;> omega
      exact ih (marg c a) (fun t' => d (c, a, t')) hmarg_ge

theorem padEnvelope_dominates (dims : RoundDims) (B : Int) (d : Transcript dims → Int)
    (hB : bellmanDiff dims d ≤ B) (t : Transcript dims) :
    iabs (d t) ≤ padEnvelope dims B d t := by
  induction dims generalizing B with
  | nil =>
    cases t
    simp only [bellmanDiff] at hB
    exact hB
  | cons p rest ih =>
    rcases p with ⟨C, A⟩
    rcases t with ⟨c, a, t'⟩
    simp only [bellmanDiff] at hB
    let b : Fin (A + 1) → Int :=
      fun a' => bellmanDiff rest (fun tr => d (c, a', tr))
    let rem : Int := B - finSum (A + 1) b
    have hrem_nn : 0 ≤ rem := by
      have hle := Int.le_trans (le_finMax C (fun c' =>
        finSum (A + 1) (fun a' => bellmanDiff rest (fun tr => d (c', a', tr)))) c) hB
      dsimp only [rem, b]
      omega
    have hm_ge : bellmanDiff rest (fun tr => d (c, a, tr)) ≤
        (if a.val = 0 then b a + rem else b a) := by
      dsimp only [b]
      split <;> omega
    exact ih (if a.val = 0 then b a + rem else b a) (fun tr => d (c, a, tr)) hm_ge t'

/-! ## 4. Exact rare-tape correction strategies and view identity -/

def corr0 (dims : RoundDims) (B : Int) (w0 w1 : Transcript dims → Int) : Transcript dims → Int :=
  fun t => padEnvelope dims B (fun t' => w0 t' - w1 t') t - (w0 t - w1 t)

def corr1 (dims : RoundDims) (B : Int) (w0 w1 : Transcript dims → Int) : Transcript dims → Int :=
  fun t => padEnvelope dims B (fun t' => w0 t' - w1 t') t + (w0 t - w1 t)

theorem corr0_isCausal (dims : RoundDims) (S B : Int) (w0 w1 : Transcript dims → Int)
    (h0 : IsCausal dims S w0) (h1 : IsCausal dims S w1)
    (hB : bellmanDiff dims (fun t => w0 t - w1 t) ≤ B) :
    IsCausal dims B (corr0 dims B w0 w1) := by
  have hE := isCausal_to_linear dims B _ (padEnvelope_isCausal dims B _ hB)
  have hd := isLinearCausal_sub dims S S w0 w1
    (isCausal_to_linear dims S w0 h0) (isCausal_to_linear dims S w1 h1)
  have hl : IsLinearCausal dims B (corr0 dims B w0 w1) := by
    have hsub := isLinearCausal_sub dims B (S - S) _ _ hE hd
    have heq : B - (S - S) = B := by omega
    rw [heq] at hsub
    exact hsub
  refine isCausal_of_linearCausal_nonneg dims B _ hl (fun t => ?_)
  have hdom := (iabs_le_iff _ _).mp (padEnvelope_dominates dims B (fun t' => w0 t' - w1 t') hB t)
  unfold corr0
  omega

theorem corr1_isCausal (dims : RoundDims) (S B : Int) (w0 w1 : Transcript dims → Int)
    (h0 : IsCausal dims S w0) (h1 : IsCausal dims S w1)
    (hB : bellmanDiff dims (fun t => w0 t - w1 t) ≤ B) :
    IsCausal dims B (corr1 dims B w0 w1) := by
  have hE := isCausal_to_linear dims B _ (padEnvelope_isCausal dims B _ hB)
  have hd := isLinearCausal_sub dims S S w0 w1
    (isCausal_to_linear dims S w0 h0) (isCausal_to_linear dims S w1 h1)
  have hl : IsLinearCausal dims B (corr1 dims B w0 w1) := by
    have hadd := isLinearCausal_add dims B (S - S) _ _ hE hd
    have heq : B + (S - S) = B := by omega
    rw [heq] at hadd
    exact hadd
  refine isCausal_of_linearCausal_nonneg dims B _ hl (fun t => ?_)
  have hdom := (iabs_le_iff _ _).mp (padEnvelope_dominates dims B (fun t' => w0 t' - w1 t') hB t)
  unfold corr1
  omega

theorem perfectHiding_mixture_eq (dims : RoundDims) (B : Int) (w0 w1 : Transcript dims → Int)
    (t : Transcript dims) :
    2 * w0 t + corr0 dims B w0 w1 t = 2 * w1 t + corr1 dims B w0 w1 t := by
  unfold corr0 corr1
  omega

def evalView : (dims : RoundDims) → RecvStrategy dims →
    (Transcript dims → Int) → (Transcript dims → Int) → Int
  | [], (), w, phi => w () * phi ()
  | (_, A) :: rest, (c, sub), w, phi =>
    finSum (A + 1) (fun a => evalView rest (sub a) (fun t => w (c, a, t)) (fun t => phi (c, a, t)))

theorem evalView_congr_weights (dims : RoundDims) (R : RecvStrategy dims)
    (wA wB phi : Transcript dims → Int) (h : ∀ t, wA t = wB t) :
    evalView dims R wA phi = evalView dims R wB phi := by
  induction dims with
  | nil =>
    cases R
    simp only [evalView, h ()]
  | cons p rest ih =>
    rcases p with ⟨C, A⟩
    rcases R with ⟨c, sub⟩
    simp only [evalView]
    exact finSum_congr (A + 1) _ _ (fun a =>
      ih (sub a) (fun t => wA (c, a, t)) (fun t => wB (c, a, t))
        (fun t => phi (c, a, t)) (fun t => h (c, a, t)))

/-- Against every adaptive deterministic receiver and arbitrary payoff `phi`,
    the rare-tape corrected commitments for bit 0 and bit 1 have identical expectation. -/
theorem perfectHiding_view_eq_all_receivers (dims : RoundDims) (B : Int)
    (w0 w1 : Transcript dims → Int) (R : RecvStrategy dims) (phi : Transcript dims → Int) :
    evalView dims R (fun t => 2 * w0 t + corr0 dims B w0 w1 t) phi =
    evalView dims R (fun t => 2 * w1 t + corr1 dims B w0 w1 t) phi :=
  evalView_congr_weights dims R _ _ phi (perfectHiding_mixture_eq dims B w0 w1)

/-! ## 5. Decoupled t-slot XOR secret-sharing and all-moment domination -/

def xorEven : List (Int × Int) → Int
  | [] => 1
  | (a, b) :: rest => a * xorEven rest + b * xorOdd rest
where
  xorOdd : List (Int × Int) → Int
    | [] => 0
    | (a, b) :: rest => a * xorOdd rest + b * xorEven rest

abbrev xorOdd := xorEven.xorOdd

def prodSum : List (Int × Int) → Int
  | [] => 1
  | (a, b) :: rest => (a + b) * prodSum rest

def prodDiff : List (Int × Int) → Int
  | [] => 1
  | (a, b) :: rest => (a - b) * prodDiff rest

theorem xorSharing_sum_diff_identity (slots : List (Int × Int)) :
    xorEven slots + xorOdd slots = prodSum slots ∧
    xorEven slots - xorOdd slots = prodDiff slots := by
  induction slots with
  | nil =>
    exact ⟨rfl, rfl⟩
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    rcases ih with ⟨hsum, hdiff⟩
    constructor
    · change (a * xorEven rest + b * xorOdd rest) + (a * xorOdd rest + b * xorEven rest) =
        (a + b) * prodSum rest
      rw [← hsum, Int.add_mul, Int.mul_add, Int.mul_add]
      omega
    · change (a * xorEven rest + b * xorOdd rest) - (a * xorOdd rest + b * xorEven rest) =
        (a - b) * prodDiff rest
      rw [← hdiff, Int.sub_mul, Int.mul_sub, Int.mul_sub]
      omega

def prodEnv : List Int → Int
  | [] => 1
  | e :: rest => e * prodEnv rest

theorem xorFactored_envelope_dominates (pairs : List ((Int × Int) × Int))
    (hdom : ∀ p ∈ pairs, iabs (p.1.1 - p.1.2) ≤ p.2) :
    iabs (xorEven (pairs.map Prod.fst) - xorOdd (pairs.map Prod.fst)) ≤
      prodEnv (pairs.map Prod.snd) := by
  rw [(xorSharing_sum_diff_identity (pairs.map Prod.fst)).2]
  induction pairs with
  | nil =>
    simp only [List.map_nil, prodDiff, prodEnv, iabs]
    split <;> omega
  | cons head tail ih =>
    simp only [List.map_cons, prodDiff, prodEnv]
    have hhead : iabs (head.1.1 - head.1.2) ≤ head.2 :=
      hdom head (List.mem_cons_self ..)
    have htail : iabs (prodDiff (tail.map Prod.fst)) ≤ prodEnv (tail.map Prod.snd) :=
      ih (fun p hp => hdom p (List.mem_cons_of_mem head hp))
    exact iabs_mul_le _ _ _ _ hhead htail

theorem pow_two_le_four_pow (k : Nat) : 2 ^ k ≤ 4 ^ k :=
  Nat.pow_le_pow_left (by omega : 2 ≤ 4) k

/-- For any fixed moment `d` and base-tree exponent `c`, setting `t = N0 * L`
    with `d * c ≤ L` yields `(2^(c * N0))^d ≤ 4^(N0 * L)`, so rare-branch probability
    `≤ 4^(-t)` dominates the `d`-th moment of the rare-branch work. -/
theorem moment_exponent_domination (N0 c d L : Nat) (h : d * c ≤ L) :
    (2 ^ (c * N0)) ^ d ≤ 4 ^ (N0 * L) := by
  have h1 : (2 ^ (c * N0)) ^ d = 2 ^ (N0 * (d * c)) := by
    rw [← Nat.pow_mul]
    congr 1
    rw [Nat.mul_comm c N0, Nat.mul_assoc, Nat.mul_comm c d]
  have h2 : 2 ^ (N0 * (d * c)) ≤ 2 ^ (N0 * L) :=
    Nat.pow_le_pow_right (by omega : 0 < 2) (Nat.mul_le_mul_left N0 h)
  rw [h1]
  exact Nat.le_trans h2 (pow_two_le_four_pow (N0 * L))

/-! ## 6. Black-box simulation trial acceptance and Bayesian posterior identity -/

/-- When the commit transcript weight `H tau` is bit-independent, summing `H tau`
    over `(b, tau) ∈ {false, true} × Fin (M + 1)` with `b = e_eff tau` equals `∑ H tau`,
    i.e., exactly half of total mass `2 * ∑ H tau`, for every verifier strategy `e_eff`. -/
theorem blackBoxSim_trialAccept_exactHalf (M : Nat) (H : Fin (M + 1) → Int)
    (e_eff : Fin (M + 1) → Bool) :
    finSum (M + 1) (fun tau => if false == e_eff tau then H tau else 0) +
    finSum (M + 1) (fun tau => if true == e_eff tau then H tau else 0) =
      finSum (M + 1) H := by
  rw [← finSum_add]
  apply finSum_congr
  intro tau
  cases e_eff tau <;> simp

/-- Integer cross-multiplied identity proving that the Bayesian-posterior honest prover
    (opening consistent tape `r` with weight `2 * tapeW b r` and failing with weight `corr_b`,
    given common commit weight `H = 2 * w_b + corr_b`) induces the exact same joint
    `(tau, e, decommit)` weight as a successful black-box simulator trial. -/
theorem bayesianPosterior_sim_eq_real (H w0 w1 c0 c1 tape0 tape1 vW : Int)
    (e_eff : Bool) (e : Bool)
    (h0 : H = 2 * w0 + c0) (h1 : H = 2 * w1 + c1) :
    let openW : Bool → Int := fun b => if b then 2 * tape1 else 2 * tape0
    let failW : Bool → Int := fun b => if b then c1 else c0
    let realOpen := if e == e_eff then vW * H * openW e else 0
    let realFail := if e == e_eff then vW * H * failW e else 0
    let simOpen  := if e == e_eff then H * (vW * openW e) else 0
    let simFail  := if e == e_eff then H * (vW * failW e) else 0
    realOpen = simOpen ∧ realFail = simFail ∧ 2 * w0 + c0 = 2 * w1 + c1 := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only
    split
    · rw [Int.mul_assoc vW H, Int.mul_comm H, ← Int.mul_assoc vW, Int.mul_comm vW, Int.mul_comm]
    · rfl
  · dsimp only
    split
    · rw [Int.mul_assoc vW H, Int.mul_comm H, ← Int.mul_assoc vW, Int.mul_comm vW, Int.mul_comm]
    · rfl
  · omega

/-! ## 7. Strict-time truncation distortion barrier -/

/-- If a zero-error rare-branch mixture satisfies `fastScale * P0 + rareScale * R0 =
    fastScale * P1 + rareScale * R1` with `fastScale > 0`, `P0 ≠ P1`, and minimal
    disjoint-support correction (`R0 = 0 ∨ R1 = 0`), then:
    (1) Dropping the rare branch leaves nonzero discrepancy `fastScale * (P0 - P1) ≠ 0`.
    (2) Keeping the rare branch with any strict-time survival factor `0 ≤ η < rareScale`
        still leaves strictly nonzero discrepancy. -/
theorem strictTruncation_restores_bias (fastScale rareScale η P0 P1 R0 R1 : Int)
    (hfast : 0 < fastScale)
    (_hη_lo : 0 ≤ η) (hη_hi : η < rareScale)
    (hmix : fastScale * P0 + rareScale * R0 = fastScale * P1 + rareScale * R1)
    (hdiff : P0 ≠ P1)
    (hdisj : R0 = 0 ∨ R1 = 0) :
    fastScale * P0 ≠ fastScale * P1 ∧
    fastScale * P0 + η * R0 ≠ fastScale * P1 + η * R1 := by
  have h1 : fastScale * P0 ≠ fastScale * P1 := by
    intro heq
    have hmul : fastScale * (P0 - P1) = 0 := by rw [Int.mul_sub, heq]; omega
    rcases Int.mul_eq_zero.mp hmul with hf | hp
    · omega
    · omega
  refine ⟨h1, ?_⟩
  intro heq
  have hsub : rareScale * (R0 - R1) = η * (R0 - R1) := by
    have ha : rareScale * R0 - rareScale * R1 = fastScale * P1 - fastScale * P0 := by omega
    have hb : η * R0 - η * R1 = fastScale * P1 - fastScale * P0 := by omega
    rw [Int.mul_sub, Int.mul_sub, ha, hb]
  have hz : (rareScale - η) * (R0 - R1) = 0 := by
    rw [Int.sub_mul]
    omega
  have hr_eq : R0 = R1 := by
    rcases Int.mul_eq_zero.mp hz with hgap | hrr
    · omega
    · omega
  rcases hdisj with hr0 | hr1
  · have : R1 = 0 := by omega
    rw [hr0, this] at hmix
    omega
  · have : R0 = 0 := by omega
    rw [this, hr1] at hmix
    omega

end SzkPzk
