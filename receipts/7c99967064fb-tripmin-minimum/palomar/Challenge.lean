module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 7c99967064fb; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Trip.Low.pos
--   Trip.Low.vertex
--   Trip.Low.alive
--   Trip.Low.ones
--   Trip.Low.readMask
--   Trip.Low.Sharp
--   Trip.Low.polyP
--   Trip.Low.label
--   Trip.Low.polyQ
--   Trip.Low.count
--   Trip.Low.triples.length
--   Trip.Low.triples.Nodup
--   Trip.Low.triples
--   Trip.Low.tagsC
--   Trip.Low.tagsH
--   Trip.Low.Tag
--   Trip.Low.dies
--   Trip.Low.missing
--   Trip.Low.Tag.C2
--   Trip.Low.Tag.H2
--   Trip.Low.Tag.C5
--   Trip.Low.Tag.H5
--   Trip.Low.Tag.C11
--   Trip.Low.Tag.H12
--   Trip.Low.jointAt
--   Trip.Low.fibCase
--   Trip.Low.both
--   Trip.Low.fib

theorem Trip.Low.minimum :
    ∀ (t : Trip.Triple) (n : Nat),
      (∀ (w : List Bool), w.length = n → Trip.Low.pos (Trip.Low.vertex t w)) ∧
        ∃ w, w.length = n ∧ Trip.Low.alive (Trip.Low.ones (Trip.Low.vertex t w)) = true := by
  sorry

theorem Trip.Low.positions :
    ∀ (t : Trip.Triple) (w : List Bool),
      Trip.Low.pos (Trip.Low.vertex t w) ∧ Trip.Low.ones (Trip.Low.vertex t w) = Trip.Low.readMask t w := by
  sorry

theorem Trip.Low.classification :
    ∀ (t : Trip.Triple) (h : Bool),
      Trip.Low.Sharp (Trip.Low.polyP (Trip.Low.label (Trip.norm t) h)) (Trip.Low.polyQ (Trip.Low.label (Trip.norm t) h))
        (Trip.Low.count t h) := by
  sorry

theorem Trip.Low.firstOutput :
    ∀ (t : Trip.Triple) (h : Bool) (b : Nat),
      have i := Trip.Low.label (Trip.norm t) h;
      List.length (Trip.Low.polyQ i) - 1 ≤ b ∧ GF.Ends (GF.act (Trip.Low.polyQ i) (Trip.Low.count t h)) b ↔
        max (List.length (Trip.Low.polyQ i) - 1) (List.length (Trip.Low.polyP i)) ≤ b := by
  sorry

theorem Trip.Low.coverage :
    Trip.Low.triples.length = 216 ∧ Trip.Low.triples.Nodup := by
  sorry

theorem Trip.Low.exhaustive :
    ∀ (t : Trip.Triple), t ∈ Trip.Low.triples := by
  sorry

theorem Trip.Low.histogramC :
    List.map
        (fun t => (List.filter (fun u => decide (Trip.Low.label (Trip.norm u) false = t)) Trip.Low.triples).length)
        Trip.Low.tagsC =
      [12, 24, 12, 60, 12, 24, 12, 12, 12, 12, 24] := by
  sorry

theorem Trip.Low.histogramH :
    List.map
        (fun t => (List.filter (fun u => decide (Trip.Low.label (Trip.norm u) true = t)) Trip.Low.triples).length)
        Trip.Low.tagsH =
      [12, 24, 12, 36, 12, 24, 12, 12, 12, 12, 24, 24] := by
  sorry

theorem Trip.Low.distinct :
    ∀ (i j : Trip.Low.Tag) (f g : GF.S),
      Trip.Low.Sharp (Trip.Low.polyP i) (Trip.Low.polyQ i) f →
        Trip.Low.Sharp (Trip.Low.polyP j) (Trip.Low.polyQ j) g → (f = g ↔ i = j) := by
  sorry

theorem Trip.Low.question20 :
    ∀ (f : Trip.Rule),
      Trip.Low.dies f = Trip.Low.missing f ∧
        (Trip.Low.missing f = true →
          f = (Trip.Perm.e, Trip.Perm.p123) ∧
              Trip.Low.label f false = Trip.Low.Tag.C2 ∧ Trip.Low.label f true = Trip.Low.Tag.H2 ∨
            (f = (Trip.Perm.e, Trip.Perm.p132) ∨ f = (Trip.Perm.p132, Trip.Perm.p123)) ∧
                Trip.Low.label f false = Trip.Low.Tag.C5 ∧ Trip.Low.label f true = Trip.Low.Tag.H5 ∨
              f = (Trip.Perm.p132, Trip.Perm.p132) ∧
                Trip.Low.label f false = Trip.Low.Tag.C11 ∧ Trip.Low.label f true = Trip.Low.Tag.H12) := by
  sorry

theorem Trip.Low.size24 :
    (List.filter (fun t => Trip.Low.missing (Trip.norm t)) Trip.Low.triples).length = 24 := by
  sorry

theorem Trip.Low.gap :
    ∀ (t : Trip.Triple) (n : Nat),
      Trip.Low.count t true n ≤ Trip.Low.count t false n ∧ Trip.Low.count t false n ≤ Trip.Low.count t true n + 2 := by
  sorry

theorem Trip.Low.dichotomy :
    ∀ (t : Trip.Triple) (n : Nat),
      6 ≤ n → (Trip.Low.jointAt t n ↔ Trip.Low.fibCase (Trip.norm t) = true) := by
  sorry

theorem Trip.Low.numberJoint :
    (List.filter (fun t => Trip.Low.fibCase (Trip.norm t)) Trip.Low.triples).length = 72 := by
  sorry

theorem Trip.Low.boundary :
    Trip.Low.both (Trip.Perm.p13, Trip.Perm.p23) 5 ∧
      Trip.Low.fibCase (Trip.Perm.p13, Trip.Perm.p23) = false := by
  sorry

theorem Trip.Low.together :
    ∀ (f : Trip.Rule),
      Trip.Low.fibCase f = true → ∀ (n : Nat), Trip.Low.both f n ∧ Trip.M f n = Trip.Low.fib n := by
  sorry

end