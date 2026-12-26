module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 6d984c3f7539; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   SzkPzk.RoundDims
--   SzkPzk.RecvStrategy
--   SzkPzk.Transcript
--   SzkPzk.recvL1
--   SzkPzk.bellmanDiff
--   SzkPzk.IsCausal
--   SzkPzk.padEnvelope
--   SzkPzk.iabs
--   SzkPzk.corr0
--   SzkPzk.corr1
--   SzkPzk.evalView
--   SzkPzk.xorEven
--   SzkPzk.xorOdd
--   SzkPzk.prodSum
--   SzkPzk.prodDiff
--   SzkPzk.prodEnv
--   SzkPzk.finSum

theorem SzkPzk.recvL1_le_bellmanDiff :
    ∀ (dims : SzkPzk.RoundDims) (R : SzkPzk.RecvStrategy dims)
      (d : SzkPzk.Transcript dims → Int), SzkPzk.recvL1 dims R d ≤ SzkPzk.bellmanDiff dims d := by
  sorry

theorem SzkPzk.exists_recv_eq_bellmanDiff :
    ∀ (dims : SzkPzk.RoundDims) (d : SzkPzk.Transcript dims → Int),
      ∃ R, SzkPzk.recvL1 dims R d = SzkPzk.bellmanDiff dims d := by
  sorry

theorem SzkPzk.padEnvelope_isCausal :
    ∀ (dims : SzkPzk.RoundDims) (B : Int) (d : SzkPzk.Transcript dims → Int),
      SzkPzk.bellmanDiff dims d ≤ B → SzkPzk.IsCausal dims B (SzkPzk.padEnvelope dims B d) := by
  sorry

theorem SzkPzk.padEnvelope_dominates :
    ∀ (dims : SzkPzk.RoundDims) (B : Int) (d : SzkPzk.Transcript dims → Int),
      SzkPzk.bellmanDiff dims d ≤ B → ∀ (t : SzkPzk.Transcript dims), SzkPzk.iabs (d t) ≤ SzkPzk.padEnvelope dims B d t := by
  sorry

theorem SzkPzk.corr0_isCausal :
    ∀ (dims : SzkPzk.RoundDims) (S B : Int) (w0 w1 : SzkPzk.Transcript dims → Int),
      SzkPzk.IsCausal dims S w0 →
        SzkPzk.IsCausal dims S w1 →
          (SzkPzk.bellmanDiff dims fun t => w0 t - w1 t) ≤ B → SzkPzk.IsCausal dims B (SzkPzk.corr0 dims B w0 w1) := by
  sorry

theorem SzkPzk.corr1_isCausal :
    ∀ (dims : SzkPzk.RoundDims) (S B : Int) (w0 w1 : SzkPzk.Transcript dims → Int),
      SzkPzk.IsCausal dims S w0 →
        SzkPzk.IsCausal dims S w1 →
          (SzkPzk.bellmanDiff dims fun t => w0 t - w1 t) ≤ B → SzkPzk.IsCausal dims B (SzkPzk.corr1 dims B w0 w1) := by
  sorry

theorem SzkPzk.perfectHiding_mixture_eq :
    ∀ (dims : SzkPzk.RoundDims) (B : Int) (w0 w1 : SzkPzk.Transcript dims → Int)
      (t : SzkPzk.Transcript dims), 2 * w0 t + SzkPzk.corr0 dims B w0 w1 t = 2 * w1 t + SzkPzk.corr1 dims B w0 w1 t := by
  sorry

theorem SzkPzk.perfectHiding_view_eq_all_receivers :
    ∀ (dims : SzkPzk.RoundDims) (B : Int)
      (w0 w1 : SzkPzk.Transcript dims → Int) (R : SzkPzk.RecvStrategy dims) (phi : SzkPzk.Transcript dims → Int),
      SzkPzk.evalView dims R (fun t => 2 * w0 t + SzkPzk.corr0 dims B w0 w1 t) phi =
        SzkPzk.evalView dims R (fun t => 2 * w1 t + SzkPzk.corr1 dims B w0 w1 t) phi := by
  sorry

theorem SzkPzk.xorSharing_sum_diff_identity :
    ∀ (slots : List (Int × Int)),
      SzkPzk.xorEven slots + SzkPzk.xorOdd slots = SzkPzk.prodSum slots ∧
        SzkPzk.xorEven slots - SzkPzk.xorOdd slots = SzkPzk.prodDiff slots := by
  sorry

theorem SzkPzk.xorFactored_envelope_dominates :
    ∀ (pairs : List ((Int × Int) × Int)),
      (∀ (p : (Int × Int) × Int), p ∈ pairs → SzkPzk.iabs (p.fst.fst - p.fst.snd) ≤ p.snd) →
        SzkPzk.iabs (SzkPzk.xorEven (List.map Prod.fst pairs) - SzkPzk.xorOdd (List.map Prod.fst pairs)) ≤
          SzkPzk.prodEnv (List.map Prod.snd pairs) := by
  sorry

theorem SzkPzk.moment_exponent_domination :
    ∀ (N0 c d L : Nat), d * c ≤ L → (2 ^ (c * N0)) ^ d ≤ 4 ^ (N0 * L) := by
  sorry

theorem SzkPzk.blackBoxSim_trialAccept_exactHalf :
    ∀ (M : Nat) (H : Fin (M + 1) → Int) (e_eff : Fin (M + 1) → Bool),
      ((SzkPzk.finSum (M + 1) fun tau => if (false == e_eff tau) = true then H tau else 0) +
          SzkPzk.finSum (M + 1) fun tau => if (true == e_eff tau) = true then H tau else 0) =
        SzkPzk.finSum (M + 1) H := by
  sorry

theorem SzkPzk.bayesianPosterior_sim_eq_real :
    ∀ (H w0 w1 c0 c1 tape0 tape1 vW : Int) (e_eff e : Bool),
      H = 2 * w0 + c0 →
        H = 2 * w1 + c1 →
          have openW := fun b => if b = true then 2 * tape1 else 2 * tape0;
          have failW := fun b => if b = true then c1 else c0;
          have realOpen := if (e == e_eff) = true then vW * H * openW e else 0;
          have realFail := if (e == e_eff) = true then vW * H * failW e else 0;
          have simOpen := if (e == e_eff) = true then H * (vW * openW e) else 0;
          have simFail := if (e == e_eff) = true then H * (vW * failW e) else 0;
          realOpen = simOpen ∧ realFail = simFail ∧ 2 * w0 + c0 = 2 * w1 + c1 := by
  sorry

theorem SzkPzk.strictTruncation_restores_bias :
    ∀ (fastScale rareScale η P0 P1 R0 R1 : Int),
      0 < fastScale →
        0 ≤ η →
          η < rareScale →
            fastScale * P0 + rareScale * R0 = fastScale * P1 + rareScale * R1 →
              P0 ≠ P1 →
                R0 = 0 ∨ R1 = 0 → fastScale * P0 ≠ fastScale * P1 ∧ fastScale * P0 + η * R0 ≠ fastScale * P1 + η * R1 := by
  sorry

end