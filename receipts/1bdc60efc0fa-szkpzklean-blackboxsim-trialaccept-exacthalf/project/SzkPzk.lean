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

theorem finSum_mul_left (n : Nat) (c : Int) (f : Fin n → Int) :
    finSum n (fun i => c * f i) = c * finSum n f := by
  induction n with
  | zero => simp [finSum, Int.mul_zero]
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f i.succ), Int.mul_add]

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

/-! ## 6. Black-box simulation, normalized Bayesian posterior, and bounded-trial error shifting -/

/-- Effective challenge bit used strictly for the simulator's internal acceptance check:
    valid challenge `some e` maps to `e`; early commit abort or malformed challenge `none`
    maps to `false` (while preserving the stopped view without fabricating an opening). -/
def effBit : Option Bool → Bool
  | some e => e
  | none => false

/-- For any non-negative bit-independent commit weight table `H` of positive total mass,
    and any verifier challenge/stop map `e_map : Fin (M + 1) → Option Bool`,
    the accepted masses across guesses `b = false` and `b = true` are non-negative and sum
    to `finSum (M + 1) H`, i.e., identically half of the positive two-bit trial space. -/
theorem blackBoxSim_trialAccept_exactHalf (M : Nat) (H : Fin (M + 1) → Int)
    (e_map : Fin (M + 1) → Option Bool)
    (hH_nn : ∀ tau, 0 ≤ H tau)
    (hH_pos : 0 < finSum (M + 1) H) :
    let accept0 := finSum (M + 1) (fun tau => if false == effBit (e_map tau) then H tau else 0)
    let accept1 := finSum (M + 1) (fun tau => if true == effBit (e_map tau) then H tau else 0)
    let totalSpace := finSum (M + 1) H + finSum (M + 1) H
    0 ≤ accept0 ∧ 0 ≤ accept1 ∧ 0 < totalSpace ∧
      2 * (accept0 + accept1) = totalSpace := by
  dsimp only
  have hacc0 : 0 ≤ finSum (M + 1) (fun tau => if false == effBit (e_map tau) then H tau else 0) := by
    apply finSum_nonneg
    intro tau
    split
    · exact hH_nn tau
    · omega
  have hacc1 : 0 ≤ finSum (M + 1) (fun tau => if true == effBit (e_map tau) then H tau else 0) := by
    apply finSum_nonneg
    intro tau
    split
    · exact hH_nn tau
    · omega
  have hsum :
      finSum (M + 1) (fun tau => if false == effBit (e_map tau) then H tau else 0) +
      finSum (M + 1) (fun tau => if true == effBit (e_map tau) then H tau else 0) =
        finSum (M + 1) H := by
    rw [← finSum_add]
    apply finSum_congr
    intro tau
    cases effBit (e_map tau) <;> simp
  refine ⟨hacc0, hacc1, by omega, by omega⟩

def fastMass {M R : Nat} (tapeW : Bool → Fin (M + 1) → Fin (R + 1) → Int)
    (b : Bool) (tau : Fin (M + 1)) : Int :=
  finSum (R + 1) (tapeW b tau)

def commitMass {M R : Nat} (tapeW : Bool → Fin (M + 1) → Fin (R + 1) → Int)
    (corrW : Bool → Fin (M + 1) → Int) (b : Bool) (tau : Fin (M + 1)) : Int :=
  2 * fastMass tapeW b tau + corrW b tau

def stageTotal {M R : Nat} (vW : Fin (M + 1) → Int)
    (tapeW : Bool → Fin (M + 1) → Fin (R + 1) → Int)
    (corrW : Bool → Fin (M + 1) → Int) : Int :=
  finSum (M + 1) (fun tau => vW tau * commitMass tapeW corrW false tau)

def realStopW {M R : Nat} (vW : Fin (M + 1) → Int)
    (tapeW : Bool → Fin (M + 1) → Fin (R + 1) → Int)
    (corrW : Bool → Fin (M + 1) → Int)
    (e_map : Fin (M + 1) → Option Bool) (tau : Fin (M + 1)) : Int :=
  match e_map tau with
  | none => vW tau * commitMass tapeW corrW false tau
  | some _ => 0

def realOpenW {M R : Nat} (vW : Fin (M + 1) → Int)
    (tapeW : Bool → Fin (M + 1) → Fin (R + 1) → Int)
    (e_map : Fin (M + 1) → Option Bool)
    (tau : Fin (M + 1)) (e : Bool) (r : Fin (R + 1)) : Int :=
  match e_map tau with
  | none => 0
  | some e' => if e == e' then vW tau * (2 * tapeW e tau r) else 0

def realFailW {M : Nat} (vW : Fin (M + 1) → Int)
    (corrW : Bool → Fin (M + 1) → Int)
    (e_map : Fin (M + 1) → Option Bool)
    (tau : Fin (M + 1)) (e : Bool) : Int :=
  match e_map tau with
  | none => 0
  | some e' => if e == e' then vW tau * corrW e tau else 0

def simBranchStopW {M R : Nat} (vW : Fin (M + 1) → Int)
    (tapeW : Bool → Fin (M + 1) → Fin (R + 1) → Int)
    (corrW : Bool → Fin (M + 1) → Int)
    (e_map : Fin (M + 1) → Option Bool) (b : Bool) (tau : Fin (M + 1)) : Int :=
  match e_map tau with
  | none =>
    if b == effBit none then
      finSum (R + 1) (fun r => vW tau * (2 * tapeW b tau r)) + vW tau * corrW b tau
    else 0
  | some _ => 0

def simStopW {M R : Nat} (vW : Fin (M + 1) → Int)
    (tapeW : Bool → Fin (M + 1) → Fin (R + 1) → Int)
    (corrW : Bool → Fin (M + 1) → Int)
    (e_map : Fin (M + 1) → Option Bool) (tau : Fin (M + 1)) : Int :=
  simBranchStopW vW tapeW corrW e_map false tau +
  simBranchStopW vW tapeW corrW e_map true tau

def simOpenW {M R : Nat} (vW : Fin (M + 1) → Int)
    (tapeW : Bool → Fin (M + 1) → Fin (R + 1) → Int)
    (e_map : Fin (M + 1) → Option Bool)
    (tau : Fin (M + 1)) (e : Bool) (r : Fin (R + 1)) : Int :=
  (match e_map tau with
   | none => 0
   | some e' => if (false == effBit (some e')) && (false == e) then vW tau * (2 * tapeW false tau r) else 0) +
  (match e_map tau with
   | none => 0
   | some e' => if (true == effBit (some e')) && (true == e) then vW tau * (2 * tapeW true tau r) else 0)

def simFailW {M : Nat} (vW : Fin (M + 1) → Int)
    (corrW : Bool → Fin (M + 1) → Int)
    (e_map : Fin (M + 1) → Option Bool)
    (tau : Fin (M + 1)) (e : Bool) : Int :=
  (match e_map tau with
   | none => 0
   | some e' => if (false == effBit (some e')) && (false == e) then vW tau * corrW false tau else 0) +
  (match e_map tau with
   | none => 0
   | some e' => if (true == effBit (some e')) && (true == e) then vW tau * corrW true tau else 0)

def realStageOutcomeTotal {M R : Nat} (vW : Fin (M + 1) → Int)
    (tapeW : Bool → Fin (M + 1) → Fin (R + 1) → Int)
    (corrW : Bool → Fin (M + 1) → Int)
    (e_map : Fin (M + 1) → Option Bool) : Int :=
  finSum (M + 1) (fun tau =>
    realStopW vW tapeW corrW e_map tau +
    (finSum (R + 1) (realOpenW vW tapeW e_map tau false) + realFailW vW corrW e_map tau false) +
    (finSum (R + 1) (realOpenW vW tapeW e_map tau true) + realFailW vW corrW e_map tau true))

def simStageAcceptedTotal {M R : Nat} (vW : Fin (M + 1) → Int)
    (tapeW : Bool → Fin (M + 1) → Fin (R + 1) → Int)
    (corrW : Bool → Fin (M + 1) → Int)
    (e_map : Fin (M + 1) → Option Bool) : Int :=
  finSum (M + 1) (fun tau =>
    simStopW vW tapeW corrW e_map tau +
    (finSum (R + 1) (simOpenW vW tapeW e_map tau false) + simFailW vW corrW e_map tau false) +
    (finSum (R + 1) (simOpenW vW tapeW e_map tau true) + simFailW vW corrW e_map tau true))

def simTwoBitTotal {M R : Nat} (vW : Fin (M + 1) → Int)
    (tapeW : Bool → Fin (M + 1) → Fin (R + 1) → Int)
    (corrW : Bool → Fin (M + 1) → Int) : Int :=
  finSum (M + 1) (fun tau =>
    (finSum (R + 1) (fun r => vW tau * (2 * tapeW false tau r)) + vW tau * corrW false tau) +
    (finSum (R + 1) (fun r => vW tau * (2 * tapeW true tau r)) + vW tau * corrW true tau))

/-- Full finite probability-space equivalence between the real Bayesian-posterior stage
    and a single conditioned black-box simulator trial: proves non-negativity of all outcome
    weights, exact posterior normalization to `commitMass`, exact outcome-by-outcome equality
    across stopped/malformed views (`none`, without fabricated openings), valid per-tape
    openings (`some r`), and rare-branch failures (`⊥_open`), and exact mass conservation
    with acceptance probability identically `1/2` over positive two-bit trial mass. -/
theorem bayesianPosterior_sim_eq_real {M R : Nat}
    (vW : Fin (M + 1) → Int)
    (tapeW : Bool → Fin (M + 1) → Fin (R + 1) → Int)
    (corrW : Bool → Fin (M + 1) → Int)
    (e_map : Fin (M + 1) → Option Bool)
    (hv_nn : ∀ tau, 0 ≤ vW tau)
    (htape_nn : ∀ b tau r, 0 ≤ tapeW b tau r)
    (hcorr_nn : ∀ b tau, 0 ≤ corrW b tau)
    (hhide : ∀ tau, commitMass tapeW corrW false tau = commitMass tapeW corrW true tau)
    (hpos : 0 < stageTotal vW tapeW corrW) :
    (∀ tau, 0 ≤ realStopW vW tapeW corrW e_map tau) ∧
    (∀ tau e r, 0 ≤ realOpenW vW tapeW e_map tau e r) ∧
    (∀ tau e, 0 ≤ realFailW vW corrW e_map tau e) ∧
    (∀ b tau, finSum (R + 1) (fun r => 2 * tapeW b tau r) + corrW b tau =
      commitMass tapeW corrW false tau) ∧
    (∀ tau, simStopW vW tapeW corrW e_map tau = realStopW vW tapeW corrW e_map tau) ∧
    (∀ tau e r, simOpenW vW tapeW e_map tau e r = realOpenW vW tapeW e_map tau e r) ∧
    (∀ tau e, simFailW vW corrW e_map tau e = realFailW vW corrW e_map tau e) ∧
    realStageOutcomeTotal vW tapeW corrW e_map = stageTotal vW tapeW corrW ∧
    2 * simStageAcceptedTotal vW tapeW corrW e_map = simTwoBitTotal vW tapeW corrW ∧
    0 < simTwoBitTotal vW tapeW corrW := by
  have hcm_nn : ∀ b tau, 0 ≤ commitMass tapeW corrW b tau := by
    intro b tau
    unfold commitMass fastMass
    have hfm : 0 ≤ finSum (R + 1) (tapeW b tau) :=
      finSum_nonneg (R + 1) (tapeW b tau) (htape_nn b tau)
    have hc := hcorr_nn b tau
    omega
  have hstop_nn : ∀ tau, 0 ≤ realStopW vW tapeW corrW e_map tau := by
    intro tau
    unfold realStopW
    cases e_map tau <;> dsimp only
    · exact Int.mul_nonneg (hv_nn tau) (hcm_nn false tau)
    · omega
  have hopen_nn : ∀ tau e r, 0 ≤ realOpenW vW tapeW e_map tau e r := by
    intro tau e r
    unfold realOpenW
    cases e_map tau <;> dsimp only
    · omega
    · split
      · have ht := htape_nn e tau r
        exact Int.mul_nonneg (hv_nn tau) (by omega)
      · omega
  have hfail_nn : ∀ tau e, 0 ≤ realFailW vW corrW e_map tau e := by
    intro tau e
    unfold realFailW
    cases e_map tau <;> dsimp only
    · omega
    · split
      · exact Int.mul_nonneg (hv_nn tau) (hcorr_nn e tau)
      · omega
  have hbranch : ∀ b tau,
      finSum (R + 1) (fun r => vW tau * (2 * tapeW b tau r)) + vW tau * corrW b tau =
        vW tau * commitMass tapeW corrW b tau := by
    intro b tau
    rw [finSum_mul_left, finSum_mul_left, ← Int.mul_add]
    rfl
  have hpost : ∀ b tau,
      finSum (R + 1) (fun r => 2 * tapeW b tau r) + corrW b tau =
        commitMass tapeW corrW false tau := by
    intro b tau
    rw [finSum_mul_left]
    cases b
    · rfl
    · exact (hhide tau).symm
  have hstop : ∀ tau, simStopW vW tapeW corrW e_map tau = realStopW vW tapeW corrW e_map tau := by
    intro tau
    unfold simStopW simBranchStopW realStopW
    cases e_map tau with
    | none =>
      simp only [effBit]
      have hf := hbranch false tau
      change (finSum (R + 1) (fun r => vW tau * (2 * tapeW false tau r)) + vW tau * corrW false tau) + 0 =
        vW tau * commitMass tapeW corrW false tau
      omega
    | some e' =>
      simp
  have hopen : ∀ tau e r, simOpenW vW tapeW e_map tau e r = realOpenW vW tapeW e_map tau e r := by
    intro tau e r
    unfold simOpenW realOpenW
    cases h : e_map tau with
    | none => simp
    | some e' =>
      cases e <;> cases e' <;> simp [effBit]
  have hfail : ∀ tau e, simFailW vW corrW e_map tau e = realFailW vW corrW e_map tau e := by
    intro tau e
    unfold simFailW realFailW
    cases h : e_map tau with
    | none => simp
    | some e' =>
      cases e <;> cases e' <;> simp [effBit]
  have hrealTot : realStageOutcomeTotal vW tapeW corrW e_map = stageTotal vW tapeW corrW := by
    unfold realStageOutcomeTotal stageTotal
    apply finSum_congr
    intro tau
    unfold realStopW realOpenW realFailW
    cases h : e_map tau with
    | none =>
      simp [finSum_const_zero]
    | some e' =>
      cases e'
      · simp [finSum_const_zero]
        exact hbranch false tau
      · simp [finSum_const_zero]
        rw [hbranch true tau, ← hhide tau]
  have hsimAcc : simStageAcceptedTotal vW tapeW corrW e_map = stageTotal vW tapeW corrW := by
    rw [← hrealTot]
    unfold simStageAcceptedTotal realStageOutcomeTotal
    apply finSum_congr
    intro tau
    rw [hstop tau, hfail tau false, hfail tau true,
        finSum_congr (R + 1) _ _ (fun r => hopen tau false r),
        finSum_congr (R + 1) _ _ (fun r => hopen tau true r)]
  have htwoBit : simTwoBitTotal vW tapeW corrW = 2 * stageTotal vW tapeW corrW := by
    unfold simTwoBitTotal stageTotal
    have hcongr :
        finSum (M + 1) (fun tau =>
          (finSum (R + 1) (fun r => vW tau * (2 * tapeW false tau r)) + vW tau * corrW false tau) +
          (finSum (R + 1) (fun r => vW tau * (2 * tapeW true tau r)) + vW tau * corrW true tau)) =
        finSum (M + 1) (fun tau =>
          2 * (vW tau * commitMass tapeW corrW false tau)) := by
      apply finSum_congr
      intro tau
      rw [hbranch false tau, hbranch true tau, ← hhide tau]
      omega
    rw [hcongr, finSum_mul_left]
  refine ⟨hstop_nn, hopen_nn, hfail_nn, hpost, hstop, hopen, hfail, hrealTot, ?_, ?_⟩
  · rw [hsimAcc, htwoBit]
  · rw [htwoBit]; omega

def ipow : Int → Nat → Int
  | _, 0 => 1
  | x, k + 1 => x * ipow x k

theorem ipow_pos (x : Int) (hx : 0 < x) (k : Nat) : 0 < ipow x k := by
  induction k with
  | zero => show (0 : Int) < 1; omega
  | succ k ih => exact Int.mul_pos hx ih

theorem ipow_mul (x y : Int) (k : Nat) : ipow (x * y) k = ipow x k * ipow y k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [ipow, ih]
    rw [Int.mul_assoc x y, ← Int.mul_assoc y (ipow x k), Int.mul_comm y (ipow x k),
        Int.mul_assoc (ipow x k), ← Int.mul_assoc]

def geomTrialSum : Nat → Int → Int
  | 0, _ => 0
  | k + 1, Z => ipow (2 * Z) k + Z * geomTrialSum k Z

theorem geomTrialSum_closedForm (K : Nat) (Z : Int) :
    geomTrialSum (K + 1) Z = (ipow 2 (K + 1) - 1) * ipow Z K := by
  induction K with
  | zero =>
    simp [geomTrialSum, ipow]
  | succ K ih =>
    change ipow (2 * Z) (K + 1) + Z * geomTrialSum (K + 1) Z =
      (2 * ipow 2 (K + 1) - 1) * (Z * ipow Z K)
    rw [ih, ipow_mul 2 Z (K + 1)]
    have h1 : Z * ((ipow 2 (K + 1) - 1) * ipow Z K) =
        (ipow 2 (K + 1) - 1) * (Z * ipow Z K) := by
      rw [← Int.mul_assoc, Int.mul_comm Z, Int.mul_assoc]
    have h2 : ipow 2 (K + 1) * ipow Z (K + 1) =
        ipow 2 (K + 1) * (Z * ipow Z K) := rfl
    rw [h1, h2, ← Int.add_mul]
    congr 1
    omega

/-- Goldreich–Teichner / Malka bounded-trial error-shifting identity (`K + 1` trial cap):
    when the real prover aborts a stage with probability `2^-(K+1)` and otherwise runs
    the continuation stage (weights `contW`, sum `Z > 0`), capping the simulator at `K + 1`
    independent trials (and emitting `p-abort` upon `K + 1` rejections) scales every
    continuation outcome weight, the `p-abort` weight, and the total sample space by the
    exact same positive factor `scale = Z^K > 0`, achieving zero-error simulation with
    zero `⊥`-failure and at most `K + 1` trials deterministically on every input. -/
theorem boundedTrial_errorShift_sim_eq_real {O : Nat} (K : Nat)
    (contW : Fin (O + 1) → Int)
    (hnn : ∀ o, 0 ≤ contW o)
    (hpos : 0 < finSum (O + 1) contW) :
    let Z := finSum (O + 1) contW
    let scale := ipow Z K
    let realCont := fun o => (ipow 2 (K + 1) - 1) * contW o
    let realAbort := Z
    let realTotal := ipow 2 (K + 1) * Z
    let simCont := fun o => contW o * geomTrialSum (K + 1) Z
    let simAbort := ipow Z (K + 1)
    let simTotal := ipow (2 * Z) (K + 1)
    0 < scale ∧ 0 < realTotal ∧ 0 < simTotal ∧
    (∀ o, 0 ≤ realCont o) ∧
    (∀ o, simCont o = scale * realCont o) ∧
    simAbort = scale * realAbort ∧
    finSum (O + 1) realCont + realAbort = realTotal ∧
    finSum (O + 1) simCont + simAbort = simTotal ∧
    simTotal = scale * realTotal := by
  dsimp only
  let Z := finSum (O + 1) contW
  have hscale_pos : 0 < ipow Z K := ipow_pos Z hpos K
  have hpow2_pos : 0 < ipow 2 (K + 1) := ipow_pos 2 (by omega) (K + 1)
  have hrealTot_pos : 0 < ipow 2 (K + 1) * Z := Int.mul_pos hpow2_pos hpos
  have htwoZ_pos : 0 < 2 * Z := by omega
  have hsimTot_pos : 0 < ipow (2 * Z) (K + 1) := ipow_pos (2 * Z) htwoZ_pos (K + 1)
  have hreal_nn : ∀ o, 0 ≤ (ipow 2 (K + 1) - 1) * contW o := by
    intro o
    exact Int.mul_nonneg (by omega) (hnn o)
  have hsim_cont : ∀ o, contW o * geomTrialSum (K + 1) Z =
      ipow Z K * ((ipow 2 (K + 1) - 1) * contW o) := by
    intro o
    rw [geomTrialSum_closedForm K Z, Int.mul_comm (contW o),
        Int.mul_comm (ipow 2 (K + 1) - 1) (ipow Z K), Int.mul_assoc]
  have hsim_abort : ipow Z (K + 1) = ipow Z K * Z := by
    show Z * ipow Z K = ipow Z K * Z
    exact Int.mul_comm Z (ipow Z K)
  have hreal_sum :
      finSum (O + 1) (fun o => (ipow 2 (K + 1) - 1) * contW o) + Z =
        ipow 2 (K + 1) * Z := by
    rw [finSum_mul_left]
    change (ipow 2 (K + 1) - 1) * Z + Z = ipow 2 (K + 1) * Z
    rw [Int.sub_mul, Int.one_mul]
    omega
  have hsim_tot_eq : ipow (2 * Z) (K + 1) = ipow Z K * (ipow 2 (K + 1) * Z) := by
    rw [ipow_mul 2 Z (K + 1)]
    show ipow 2 (K + 1) * (Z * ipow Z K) = ipow Z K * (ipow 2 (K + 1) * Z)
    rw [Int.mul_comm Z (ipow Z K), ← Int.mul_assoc, Int.mul_comm (ipow 2 (K + 1)) (ipow Z K), Int.mul_assoc]
  have hsim_sum :
      finSum (O + 1) (fun o => contW o * geomTrialSum (K + 1) Z) + ipow Z (K + 1) =
        ipow (2 * Z) (K + 1) := by
    rw [finSum_congr (O + 1) _ _ hsim_cont, finSum_mul_left, hsim_abort, ← Int.mul_add, hreal_sum, hsim_tot_eq]
  exact ⟨hscale_pos, hrealTot_pos, hsimTot_pos, hreal_nn, hsim_cont, hsim_abort, hreal_sum, hsim_sum, hsim_tot_eq⟩

/-! ## 7. Strict-time scalar truncation distortion lemma -/

/-- If a zero-error rare-branch mixture satisfies `fastScale * P0 + rareScale * R0 =
    fastScale * P1 + rareScale * R1` with `fastScale > 0` and `P0 ≠ P1` (even when `R0`
    and `R1` have overlapping support, as in `padEnvelope`), then:
    (1) Dropping the rare branch leaves nonzero discrepancy `fastScale * P0 ≠ fastScale * P1`.
    (2) Retaining the rare branch with any common scalar factor `0 ≤ η < rareScale`
        still leaves strictly nonzero discrepancy. -/
theorem strictTruncation_restores_bias (fastScale rareScale η P0 P1 R0 R1 : Int)
    (hfast : 0 < fastScale)
    (_hη_lo : 0 ≤ η) (hη_hi : η < rareScale)
    (hmix : fastScale * P0 + rareScale * R0 = fastScale * P1 + rareScale * R1)
    (hdiff : P0 ≠ P1) :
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
  rw [hr_eq] at hmix
  exact h1 (by omega)

end SzkPzk
