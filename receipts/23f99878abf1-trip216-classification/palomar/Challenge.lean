module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 23f99878abf1; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Trip.Triple
--   Trip.allCases
--   Trip.rowProperty
--   Trip.M
--   Trip.representative
--   GF.act
--   Trip.Result.den
--   Trip.Result.values
--   GF.cf
--   Trip.Result.num
--   GF.Minimal
--   Trip.Result.order
--   GF.Ends
--   Trip.Result.first
--   Trip.allCases.length
--   Trip.Family.Nar
--   Trip.Family.Fib
--   Trip.Family.Pad
--   Trip.Family.A485
--   Trip.Family.A486
--   Trip.Family.A487
--   Trip.Family.A488
--   Trip.Family.A489
--   Trip.Family
--   Trip.law
--   GF.P
--   GF.Bez
--   GF.S
--   GF.pack
--   GF.mass
--   GF.base.natAbs
--   Trip.Result.A486.seq
--   GF.pick
--   Trip.Result.A486.phaseOrder
--   GF.eqP
--   Trip.Result.A486.den
--   GF.times
--   Trip.Result.A486.cubic
--   Trip.Result.A486.mixed3
--   Trip.Result.A486.mixed4

theorem Trip.Result.classification :
    ∀ (t : Trip.Triple),
      ∃ g,
        (t, g) ∈ Trip.allCases ∧
          Trip.rowProperty t (Trip.M (Trip.representative g)) ∧
            GF.act (Trip.Result.den g) (Trip.Result.values g) = GF.cf (Trip.Result.num g) ∧
              GF.Minimal (Trip.Result.values g) (Trip.Result.order g) ∧
                ∀ (start : Nat),
                  GF.Ends (GF.act (Trip.Result.den g) (Trip.Result.values g)) start ↔ Trip.Result.first g ≤ start := by
  sorry

theorem Trip.count216 :
    Trip.allCases.length = 216 ∧ (List.map Prod.fst Trip.allCases).Nodup := by
  sorry

theorem Trip.every :
    ∀ (t : Trip.Triple), ∃ g, (t, g) ∈ Trip.allCases := by
  sorry

theorem Trip.sizes :
    List.map (fun g => (List.filter (fun x => decide (x.snd = g)) Trip.allCases).length)
        [Trip.Family.Nar, Trip.Family.Fib, Trip.Family.Pad, Trip.Family.A485, Trip.Family.A486, Trip.Family.A487,
          Trip.Family.A488, Trip.Family.A489] =
      [60, 72, 24, 12, 12, 12, 12, 12] := by
  sorry

theorem Trip.all216 :
    ∀ (t : Trip.Triple) (g : Trip.Family),
      (t, g) ∈ Trip.allCases →
        Trip.rowProperty t (Trip.M (Trip.representative g)) ∧ Trip.law g (Trip.M (Trip.representative g)) := by
  sorry

theorem GF.minimal :
    ∀ (p q a b c : GF.P) (u : Int),
      u = 1 ∨ u = -1 →
        GF.Bez p (q ++ [u]) a b c → ∀ (f : GF.S), GF.act (q ++ [u]) f = GF.cf p → GF.Minimal f (List.length q) := by
  sorry

theorem GF.packedBez :
    ∀ (p q a b c : GF.P),
      GF.pack a * GF.pack p + GF.pack b * GF.pack q = 1 + 17 * GF.pack c →
        GF.mass a * GF.mass p + GF.mass b * GF.mass q + (1 + 17 * GF.mass c) < GF.base.natAbs → GF.Bez p q a b c := by
  sorry

theorem Trip.Result.rational :
    ∀ (g : Trip.Family),
      GF.act (Trip.Result.den g) (Trip.Result.values g) = GF.cf (Trip.Result.num g) := by
  sorry

theorem Trip.Result.minimal :
    ∀ (g : Trip.Family), GF.Minimal (Trip.Result.values g) (Trip.Result.order g) := by
  sorry

theorem Trip.Result.sharp :
    ∀ (g : Trip.Family) (start : Nat),
      GF.Ends (GF.act (Trip.Result.den g) (Trip.Result.values g)) start ↔ Trip.Result.first g ≤ start := by
  sorry

theorem Trip.Result.A486.least :
    GF.Minimal Trip.Result.A486.seq 1008 := by
  sorry

theorem Trip.Result.A486.phaseMinimal :
    ∀ (r : Nat),
      r < 14 → GF.Minimal (GF.pick r Trip.Result.A486.seq) (Trip.Result.A486.phaseOrder r) := by
  sorry

theorem Trip.Result.A486.factors :
    GF.eqP Trip.Result.A486.den
        (GF.times Trip.Result.A486.cubic (GF.times Trip.Result.A486.mixed3 Trip.Result.A486.mixed4)) =
      true := by
  sorry

theorem Trip.Result.A488.least :
    GF.Minimal Trip.Result.A488.seq 40 := by
  sorry

theorem Trip.Result.spectralCertificates :
    ∀ (g : Trip.Family),
      ∃ b x y z,
        GF.eqP (Trip.Result.den g) (Trip.Result.expand (Trip.Result.period g) b) = true ∧
          GF.Bez (Trip.Result.deriv b) b x y z := by
  sorry

theorem Trip.Result.A486.spectralData :
    GF.eqP Trip.Result.A486.q (Trip.Result.expand 14 Trip.Result.A486.blockQ) = true ∧
      GF.eqP Trip.Result.A486.blockQ (GF.times Trip.Result.A486.principal Trip.Result.A486.restQ) = true ∧
        GF.cf Trip.Result.A486.restQ 0 = 1 ∧
          Trip.Result.spectralTest 35 Trip.Result.A486.restQ = true ∧
            Trip.Result.signAt Trip.Result.A486.principal 102187866259072 1000000000000 < 0 ∧
              0 < Trip.Result.signAt Trip.Result.A486.principal 102187866259073 1000000000000 := by
  sorry

end