module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt ea146c8e95cd; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Orbit.Perm
--   Orbit.board
--   Orbit.decode
--   Orbit.encode
--   Orbit.freq
--   Orbit.moving
--   Orbit.bar
--   Orbit.Board
--   Orbit.Paint
--   Orbit.Edge
--   Orbit.maj
--   Orbit.transport
--   Orbit.cyc
--   Orbit.forth
--   Orbit.turn
--   Orbit.back
--   Orbit.Matches
--   Orbit.Decor
--   Orbit.decoIso
--   Orbit.extendedDES
--   Orbit.decoratedDEX
--   Orbit.extInd
--   Orbit.decExc
--   Orbit.extMaj
--   Orbit.decMaj
--   Orbit.Extended
--   Orbit.sumOver
--   Orbit.poolP
--   Orbit.term
--   Orbit.poolC
--   Orbit.poolD
--   Orbit.poolE
--   Orbit.Word
--   Orbit.fundamental
--   Orbit.descent

theorem Orbit.question1 :
    ∀ {n : Nat} (p : Orbit.Perm (Orbit.board n)),
      Orbit.decode (Orbit.encode p) = p ∧
        (Orbit.encode p).wt = p.wt false ∧
          Orbit.freq (Orbit.board n) (Orbit.encode p).w 0 = (Orbit.moving p).gaps ∧
            ∀ (i : Nat),
              i + 1 < n → ((Orbit.encode p).w i > (Orbit.encode p).w (i + 1) ↔ Orbit.bar p i > Orbit.bar p (i + 1)) := by
  sorry

theorem Orbit.recover :
    ∀ {s : Orbit.Board} (p : Orbit.Perm s), Orbit.decode (Orbit.encode p) = p := by
  sorry

theorem Orbit.onto :
    ∀ {s : Orbit.Board} (c : Orbit.Paint s), Orbit.encode (Orbit.decode c) = c := by
  sorry

theorem Orbit.statistics :
    ∀ {s : Orbit.Board} (p : Orbit.Perm s),
      (Orbit.encode p).wt = p.wt false ∧
        Orbit.freq s (Orbit.encode p).w 0 = (Orbit.moving p).gaps ∧
          ∀ (i j : Nat), Orbit.Edge s i j → (Orbit.encode p).des i j = p.dex false i j := by
  sorry

theorem Orbit.major :
    ∀ {n : Nat} (p : Orbit.Perm (Orbit.board n)),
      Orbit.maj n (Orbit.encode p).w = Orbit.maj n p.f - p.wt false := by
  sorry

theorem Orbit.equivariant :
    ∀ {s : Orbit.Board} (p : Orbit.Perm s),
      have q := Orbit.transport (Orbit.cyc s) p;
      (Orbit.encode q).f = (Orbit.encode p).f ∧
        ∀ (i : Nat),
          i ∈ s →
            q.f (Orbit.forth s i) = Orbit.forth s (p.f i) ∧ (Orbit.encode q).w (Orbit.forth s i) = (Orbit.encode p).w i := by
  sorry

theorem Orbit.leftConvention :
    ∀ {s : Orbit.Board} (p : Orbit.Perm s),
      have q := Orbit.transport (Orbit.turn s) p;
      (Orbit.encode q).f = (Orbit.encode p).f ∧
        ∀ (i : Nat),
          i ∈ s → q.f i = Orbit.back s (p.f (Orbit.forth s i)) ∧ (Orbit.encode q).w i = (Orbit.encode p).w (Orbit.forth s i) := by
  sorry

theorem Orbit.obstruction :
    ∀ {n : Nat},
      3 ≤ n →
        ∀ (F : Orbit.Perm (Orbit.board n) → Orbit.Paint (Orbit.board n)),
          (∀ (p : Orbit.Perm (Orbit.board n)), Orbit.Matches p (F p)) →
            ¬∀ (p : Orbit.Perm (Orbit.board n)) (i : Nat),
                i < n → (F (Orbit.transport (Orbit.cyc (Orbit.board n)) p)).w i = (F p).w (Orbit.forth (Orbit.board n) i) := by
  sorry

theorem Orbit.smallSize :
    ∀ {n : Nat},
      n ≤ 2 →
        ∀ (p : Orbit.Perm (Orbit.board n)) (i : Nat),
          i < n →
            (Orbit.encode (Orbit.transport (Orbit.cyc (Orbit.board n)) p)).w i =
              (Orbit.encode p).w (Orbit.forth (Orbit.board n) i) := by
  sorry

theorem Orbit.question2 :
    ∀ {n m : Nat} (x : Orbit.Decor n m),
      have y := (Orbit.decoIso n m).f x;
      (Orbit.decoIso n m).g y = x ∧
        Orbit.extendedDES y = Orbit.decoratedDEX x ∧
          Orbit.extInd y = Orbit.decExc x ∧
            Orbit.extMaj y = Orbit.decMaj x - Orbit.decExc x ∧
              Orbit.freq (Orbit.board n) y.fst.w 0 = (Orbit.moving x.fst).gaps := by
  sorry

theorem Orbit.extended_inverse :
    ∀ {n m : Nat} (y : Orbit.Extended n m), (Orbit.decoIso n m).f ((Orbit.decoIso n m).g y) = y := by
  sorry

theorem Orbit.decorated_profile :
    ∀ {n m : Nat} (x : Orbit.Decor n m),
      Orbit.decoratedDEX x = Orbit.extendedDES ((Orbit.decoIso n m).f x) := by
  sorry

theorem Orbit.q_eulerian :
    ∀ (n : Nat) (a b : Int),
      (Orbit.sumOver (Orbit.poolP (Orbit.board n)) fun p =>
          Orbit.term (Orbit.maj n p.f - p.wt false) a * Orbit.term (p.wt false) b) =
        Orbit.sumOver (Orbit.poolC (Orbit.board n)) fun c => Orbit.term (Orbit.maj n c.w) a * Orbit.term c.wt b := by
  sorry

theorem Orbit.q_binomial :
    ∀ (n m : Nat) (a b : Int),
      (Orbit.sumOver (Orbit.poolD n m) fun x =>
          Orbit.term (Orbit.decMaj x - Orbit.decExc x) a * Orbit.term (Orbit.decExc x + 1) b) =
        Orbit.sumOver (Orbit.poolE n m) fun x => Orbit.term (Orbit.extMaj x) a * Orbit.term (Orbit.extInd x + 1) b := by
  sorry

theorem Orbit.qsym :
    ∀ (n : Nat) (u : Orbit.Word) (j : Int) (f : Nat),
      (Orbit.sumOver (Orbit.poolP (Orbit.board n)) fun p =>
          Orbit.fundamental n 0 u (Orbit.descent n (Orbit.bar p)) * Orbit.term (p.wt false) j *
            Orbit.term ↑(Orbit.moving p).gaps ↑f) =
        Orbit.sumOver (Orbit.poolC (Orbit.board n)) fun c =>
          Orbit.fundamental n 0 u (Orbit.descent n c.w) * Orbit.term c.wt j *
            Orbit.term ↑(Orbit.freq (Orbit.board n) c.w 0) ↑f := by
  sorry

theorem Orbit.extended_qsym :
    ∀ (n m : Nat) (u : Orbit.Word) (j : Int) (f : Nat),
      (Orbit.sumOver (Orbit.poolD n m) fun x =>
          Orbit.fundamental (n + m) 1 u (Orbit.decoratedDEX x) * Orbit.term (Orbit.decExc x + 1) j *
            Orbit.term ↑(Orbit.moving x.fst).gaps ↑f) =
        Orbit.sumOver (Orbit.poolE n m) fun x =>
          Orbit.fundamental (n + m) 1 u (Orbit.extendedDES x) * Orbit.term (Orbit.extInd x + 1) j *
            Orbit.term ↑(Orbit.freq (Orbit.board n) x.fst.w 0) ↑f := by
  sorry

end