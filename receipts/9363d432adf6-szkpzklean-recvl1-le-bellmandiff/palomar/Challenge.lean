module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 9363d432adf6; check that it elaborates and says exactly what you mean. -/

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
--   SzkPzk.effBit
--   SzkPzk.commitMass
--   SzkPzk.stageTotal
--   SzkPzk.realStopW
--   SzkPzk.realOpenW
--   SzkPzk.realFailW
--   SzkPzk.simStopW
--   SzkPzk.simOpenW
--   SzkPzk.simFailW
--   SzkPzk.realStageOutcomeTotal
--   SzkPzk.simStageAcceptedTotal
--   SzkPzk.simTwoBitTotal
--   SzkPzk.ipow
--   SzkPzk.geomTrialSum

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
    ∀ (M : Nat) (H : Fin (M + 1) → Int) (e_map : Fin (M + 1) → Option Bool),
      (∀ (tau : Fin (M + 1)), 0 ≤ H tau) →
        0 < SzkPzk.finSum (M + 1) H →
          have accept0 := SzkPzk.finSum (M + 1) fun tau => if (false == SzkPzk.effBit (e_map tau)) = true then H tau else 0;
          have accept1 := SzkPzk.finSum (M + 1) fun tau => if (true == SzkPzk.effBit (e_map tau)) = true then H tau else 0;
          have totalSpace := SzkPzk.finSum (M + 1) H + SzkPzk.finSum (M + 1) H;
          0 ≤ accept0 ∧ 0 ≤ accept1 ∧ 0 < totalSpace ∧ 2 * (accept0 + accept1) = totalSpace := by
  sorry

theorem SzkPzk.bayesianPosterior_sim_eq_real :
    ∀ {M R : Nat} (vW : Fin (M + 1) → Int)
      (tapeW : Bool → Fin (M + 1) → Fin (R + 1) → Int) (corrW : Bool → Fin (M + 1) → Int)
      (e_map : Fin (M + 1) → Option Bool),
      (∀ (tau : Fin (M + 1)), 0 ≤ vW tau) →
        (∀ (b : Bool) (tau : Fin (M + 1)) (r : Fin (R + 1)), 0 ≤ tapeW b tau r) →
          (∀ (b : Bool) (tau : Fin (M + 1)), 0 ≤ corrW b tau) →
            (∀ (tau : Fin (M + 1)), SzkPzk.commitMass tapeW corrW false tau = SzkPzk.commitMass tapeW corrW true tau) →
              0 < SzkPzk.stageTotal vW tapeW corrW →
                (∀ (tau : Fin (M + 1)), 0 ≤ SzkPzk.realStopW vW tapeW corrW e_map tau) ∧
                  (∀ (tau : Fin (M + 1)) (e : Bool) (r : Fin (R + 1)), 0 ≤ SzkPzk.realOpenW vW tapeW e_map tau e r) ∧
                    (∀ (tau : Fin (M + 1)) (e : Bool), 0 ≤ SzkPzk.realFailW vW corrW e_map tau e) ∧
                      (∀ (b : Bool) (tau : Fin (M + 1)),
                          (SzkPzk.finSum (R + 1) fun r => 2 * tapeW b tau r) + corrW b tau =
                            SzkPzk.commitMass tapeW corrW false tau) ∧
                        (∀ (tau : Fin (M + 1)),
                            SzkPzk.simStopW vW tapeW corrW e_map tau = SzkPzk.realStopW vW tapeW corrW e_map tau) ∧
                          (∀ (tau : Fin (M + 1)) (e : Bool) (r : Fin (R + 1)),
                              SzkPzk.simOpenW vW tapeW e_map tau e r = SzkPzk.realOpenW vW tapeW e_map tau e r) ∧
                            (∀ (tau : Fin (M + 1)) (e : Bool),
                                SzkPzk.simFailW vW corrW e_map tau e = SzkPzk.realFailW vW corrW e_map tau e) ∧
                              SzkPzk.realStageOutcomeTotal vW tapeW corrW e_map = SzkPzk.stageTotal vW tapeW corrW ∧
                                2 * SzkPzk.simStageAcceptedTotal vW tapeW corrW e_map =
                                    SzkPzk.simTwoBitTotal vW tapeW corrW ∧
                                  0 < SzkPzk.simTwoBitTotal vW tapeW corrW := by
  sorry

theorem SzkPzk.boundedTrial_errorShift_sim_eq_real :
    ∀ {O : Nat} (K : Nat) (contW : Fin (O + 1) → Int),
      (∀ (o : Fin (O + 1)), 0 ≤ contW o) →
        0 < SzkPzk.finSum (O + 1) contW →
          have Z := SzkPzk.finSum (O + 1) contW;
          have scale := SzkPzk.ipow Z K;
          have realCont := fun o => (SzkPzk.ipow 2 (K + 1) - 1) * contW o;
          have realAbort := Z;
          have realTotal := SzkPzk.ipow 2 (K + 1) * Z;
          have simCont := fun o => contW o * SzkPzk.geomTrialSum (K + 1) Z;
          have simAbort := SzkPzk.ipow Z (K + 1);
          have simTotal := SzkPzk.ipow (2 * Z) (K + 1);
          0 < scale ∧
            0 < realTotal ∧
              0 < simTotal ∧
                (∀ (o : Fin (O + 1)), 0 ≤ realCont o) ∧
                  (∀ (o : Fin (O + 1)), simCont o = scale * realCont o) ∧
                    simAbort = scale * realAbort ∧
                      SzkPzk.finSum (O + 1) realCont + realAbort = realTotal ∧
                        SzkPzk.finSum (O + 1) simCont + simAbort = simTotal ∧ simTotal = scale * realTotal := by
  sorry

theorem SzkPzk.strictTruncation_restores_bias :
    ∀ (fastScale rareScale η P0 P1 R0 R1 : Int),
      0 < fastScale →
        0 ≤ η →
          η < rareScale →
            fastScale * P0 + rareScale * R0 = fastScale * P1 + rareScale * R1 →
              P0 ≠ P1 → fastScale * P0 ≠ fastScale * P1 ∧ fastScale * P0 + η * R0 ≠ fastScale * P1 + η * R1 := by
  sorry

end