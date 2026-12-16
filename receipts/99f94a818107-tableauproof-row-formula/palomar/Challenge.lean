module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 99f94a818107; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Young.row
--   Super.Good
--   Super.common
--   Super.Code
--   Super.inv
--   Super.key
--   Super.fibre
--   Super.off
--   Foata.Letter
--   Foata.inv
--   Foata.foata
--   Foata.maj
--   Foata.neg
--   Foata.Bag
--   Foata.words
--   Foata.hit
--   Walks.Level
--   Walks.Data
--   Walks.Anti
--   Walks.pool
--   Walks.ballot
--   Walks.lev
--   Walks.info
--   Walks.count
--   Super.tri
--   Walks.weight
--   Two.profile
--   Two.Tableaux
--   Two.moves

theorem Young.row_formula :
    ∀ {n : ℕ} [inst : NeZero n] (m : ℕ) (u : ZMod n),
      ↑n * ↑(Young.row m u) = ∑ d ∈ (n.gcd m).divisors, Circular.ram u.val d * ↑((n / d).choose (m / d)) := by
  sorry

theorem Young.compare_row :
    ∀ {n : ℕ} [inst : NeZero n] {m h : ℕ},
      0 < m →
        m < n →
          ∀ (r s : ZMod n),
            h ∣ n.gcd m →
              ¬h ∣ r.val →
                h ∣ s.val → (∀ (i : ℕ), i ∣ n.gcd m → i < h → (i ∣ r.val ↔ i ∣ s.val)) → Young.row m r < Young.row m s := by
  sorry

theorem Super.affine :
    ∀ (l : List ℕ) (u w : ℤ),
      u - 1 = 2 * w →
        (∀ a ∈ l, 0 < a) →
          Super.Good u l.sum →
            ∀ (v : ℤ),
              ↑(Super.common l) ∣ v → ∃ f, ∀ (x : Super.Code l), ↑l.sum ∣ Super.inv l (f x) - (u * Super.inv l x + v) := by
  sorry

theorem Super.transfer :
    ∀ (l b b' : List ℕ) (r s : ℤ) (d : ℕ),
      0 < l.sum →
        (∀ a ∈ l, 0 < a) →
          0 < d →
            d ∣ l.sum →
              Super.common l ∣ d →
                (∀ a ∈ b, a ∈ l) →
                  (∀ a ∈ b', a ∈ l) →
                    Super.key d b.sum r = Super.key d b'.sum s →
                      Nonempty (Super.fibre l (Super.off b) r ≃ Super.fibre l (Super.off b') s) := by
  sorry

theorem Foata.transports :
    ∀ (s : List Foata.Letter), Foata.inv (Foata.foata s) = Foata.maj s := by
  sorry

theorem Foata.encode :
    ∀ (w : List Foata.Letter),
      ∃ l b,
        l.sum = w.length ∧
          b.sum = Foata.neg w ∧
            (∀ a ∈ l, 0 < a) ∧
              (∀ a ∈ b, a ∈ l) ∧ ∃ e, ∀ (v : Foata.Bag w), ↑(Foata.inv ↑v) = Super.inv l (e v) + Super.off b := by
  sorry

theorem Foata.bag_equal :
    ∀ (w : List Foata.Letter) (n : ℕ),
      w.length = n →
        0 < n →
          ∀ (r s : ℤ),
            Super.key (n.gcd (Foata.neg w)) (Foata.neg w) r = Super.key (n.gcd (Foata.neg w)) (Foata.neg w) s →
              ∑ v ∈ Foata.words w, Foata.hit n r (Foata.maj v) = ∑ v ∈ Foata.words w, Foata.hit n s (Foata.maj v) := by
  sorry

theorem Walks.reflection :
    ∀ (h : ℕ) (W : Walks.Level → Walks.Data → ℤ),
      (∀ (i : ℕ), i + 1 < h → Walks.Anti W i) →
        ∀ (n : ℕ),
          (∑ w ∈ Walks.pool h n, if Walks.ballot h w then W (Walks.lev w) (Walks.info w) else 0) =
            ∑ w ∈ Walks.pool h n, W (Walks.lev w) (Walks.info w) := by
  sorry

theorem Walks.sufficient :
    ∀ (h : ℕ) {n m j : ℕ} [NeZero n],
      m ≤ n →
        j = m ∨ j = n - m →
          ∀ (r s : ℤ),
            Super.key (n.gcd m) m r = Super.key (n.gcd m) j s →
              ∀ (t : Fin h → ℤ), StrictAnti t → Walks.count h n t m r = Walks.count h n t j s := by
  sorry

theorem Two.line_formula :
    ∀ {n : ℕ} [inst : NeZero n] {m : ℕ},
      m ≤ n → ∀ (r : ℤ), Walks.count 1 n (fun x => ↑n) m r = ↑(Young.row m ↑(r - Super.tri m)) := by
  sorry

theorem Two.line_iff :
    ∀ {n : ℕ} [NeZero n] {m j : ℕ},
      0 < m →
        m < n →
          j = m ∨ j = n - m →
            ∀ (r s : ℤ),
              Walks.count 1 n (fun x => ↑n) m r = Walks.count 1 n (fun x => ↑n) j s ↔
                Super.key (n.gcd m) m r = Super.key (n.gcd m) j s := by
  sorry

theorem Two.diff :
    ∀ {n : ℕ} [inst : NeZero n],
      ∀ a < n,
        ∀ (r : ℤ),
          (∑ w ∈ Walks.pool 2 n,
              if Walks.ballot 2 w then
                (if Walks.lev w 1 = ↑a then Walks.weight n 0 r (Walks.info w) else 0) -
                  if Walks.lev w 0 = ↑a then Walks.weight n 0 r (Walks.info w) else 0
              else 0) =
            ↑(Young.row (a + 1) ↑r) - ↑(Young.row a ↑r) := by
  sorry

theorem Two.necessary :
    ∀ {n : ℕ} [NeZero n] {m j : ℕ},
      m ≤ n →
        j = m ∨ j = n - m →
          ∀ (r s : ℤ), Two.profile 1 n m r j s → Two.profile 2 n m r j s → Super.key (n.gcd m) m r = Super.key (n.gcd m) j s := by
  sorry

theorem Two.classification :
    ∀ {n : ℕ} [NeZero n] {m j : ℕ},
      m ≤ n →
        j = m ∨ j = n - m →
          ∀ (r s : ℤ),
            (Super.key (n.gcd m) m r = Super.key (n.gcd m) j s ↔ ∀ (h : ℕ), Two.profile h n m r j s) ∧
              ((∀ (h : ℕ), Two.profile h n m r j s) ↔ Two.profile 1 n m r j s ∧ Two.profile 2 n m r j s) := by
  sorry

theorem Two.match_iff :
    ∀ {n : ℕ} [NeZero n] {m j : ℕ},
      m ≤ n →
        j = m ∨ j = n - m →
          ∀ (r s : ℤ),
            Super.key (n.gcd m) m r = Super.key (n.gcd m) j s ↔
              ∀ (h : ℕ) (t : Fin h → ℤ), StrictAnti t → Nonempty (Two.Tableaux h n t m ↑r ≃ Two.Tableaux h n t j ↑s) := by
  sorry

theorem Two.affine_iff :
    ∀ {n : ℕ} [NeZero n] {m j : ℕ},
      m ≤ n →
        j = m ∨ j = n - m → ∀ (u B : ℤ), IsUnit ↑u → (Two.moves n m j u B ↔ ↑(n.gcd m) ∣ u * Super.tri m + B - Super.tri j) := by
  sorry

end