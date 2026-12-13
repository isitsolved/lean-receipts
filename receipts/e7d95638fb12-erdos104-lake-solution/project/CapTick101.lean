import Std

/-!
# A finite maximal inequality for a shift

The observable is integer-valued. This covers signed deficits and excesses after clearing
rational thresholds. No invariant measure or ergodic limit is assumed in the pointwise result.
-/

namespace CapTick101

variable {Ω : Type}

/-- Sum of the first `n` values, including the value at the initial point. -/
def walkSum (T : Ω → Ω) (f : Ω → Int) : Nat → Ω → Int
  | 0, _ => 0
  | n + 1, x => f x + walkSum T f n (T x)

/-- Largest sum over all initial segments of length at most `n`, including the empty one. -/
def peak (T : Ω → Ω) (f : Ω → Int) : Nat → Ω → Int
  | 0, _ => 0
  | n + 1, x => max 0 (f x + peak T f n (T x))

theorem peak_nonneg (T : Ω → Ω) (f : Ω → Int) (n : Nat) (x : Ω) :
    0 ≤ peak T f n x := by
  cases n with
  | zero => exact Int.le_refl 0
  | succ n => rw [peak]; exact Int.le_max_left _ _

theorem walkSum_le_peak (T : Ω → Ω) (f : Ω → Int) {k n : Nat} (h : k ≤ n) (x : Ω) :
    walkSum T f k x ≤ peak T f n x := by
  induction k generalizing n x with
  | zero => exact peak_nonneg T f n x
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [walkSum, peak]
      exact Int.le_trans (Int.add_le_add (Int.le_refl _) (ih (by omega : k ≤ n) (T x)))
        (Int.le_max_right _ _)

theorem peak_attained (T : Ω → Ω) (f : Ω → Int) (n : Nat) (x : Ω) :
    ∃ k ≤ n, walkSum T f k x = peak T f n x := by
  induction n generalizing x with
  | zero => exact ⟨0, Nat.le_refl 0, rfl⟩
  | succ n ih =>
    rw [peak]
    by_cases h : f x + peak T f n (T x) ≤ 0
    · exact ⟨0, Nat.zero_le _, (Int.max_eq_left h).symm⟩
    · obtain ⟨k, hkn, hk⟩ := ih (T x)
      refine ⟨k+1, by omega, ?_⟩
      rw [walkSum, hk, Int.max_eq_right (by omega)]

theorem peak_mono (T : Ω → Ω) (f : Ω → Int) {n m : Nat} (h : n ≤ m) (x : Ω) :
    peak T f n x ≤ peak T f m x := by
  obtain ⟨k, hk, he⟩ := peak_attained T f n x
  rw [← he]
  exact walkSum_le_peak T f (Nat.le_trans hk h) x

theorem peak_pos_iff (T : Ω → Ω) (f : Ω → Int) (n : Nat) (x : Ω) :
    0 < peak T f n x ↔ ∃ k ≤ n, 0 < walkSum T f k x := by
  constructor
  · intro h
    obtain ⟨k, hk, he⟩ := peak_attained T f n x
    exact ⟨k, hk, by omega⟩
  · rintro ⟨k, hk, he⟩
    exact Int.lt_of_lt_of_le he (walkSum_le_peak T f hk x)

/-- Keep `f x` precisely when some initial segment of length at most `n` has positive sum. -/
def selected (T : Ω → Ω) (f : Ω → Int) (n : Nat) (x : Ω) : Int :=
  if 0 < peak T f n x then f x else 0

/-- The pointwise finite maximal inequality. -/
theorem finite_max (T : Ω → Ω) (f : Ω → Int) (n : Nat) (x : Ω) :
    peak T f n x - peak T f n (T x) ≤ selected T f n x := by
  unfold selected
  split
  · rename_i h
    cases n with
    | zero => simp [peak] at h
    | succ n =>
      have hm : peak T f n (T x) ≤ peak T f (n+1) (T x) :=
        peak_mono T f (Nat.le_succ n) (T x)
      rw [peak] at h ⊢
      have hp : 0 ≤ f x + peak T f n (T x) := by omega
      rw [Int.max_eq_right hp]
      omega
  · have h := peak_nonneg T f n (T x)
    omega

/-- The point reached after `r` applications of `T`. -/
def advance (T : Ω → Ω) : Nat → Ω → Ω
  | 0, x => x
  | r + 1, x => advance T r (T x)

/-- Along any finite trajectory, the sole loss is a terminal peak. -/
theorem orbit_bound (T : Ω → Ω) (f : Ω → Int) (n r : Nat) (x : Ω) :
    peak T f n x - peak T f n (advance T r x) ≤
      walkSum T (selected T f n) r x := by
  induction r generalizing x with
  | zero => simp [walkSum, advance]
  | succ r ih =>
    rw [advance, walkSum]
    have h₁ := finite_max T f n x
    have h₂ := ih (T x)
    omega

private theorem perm_sum {u v : List Int} (h : u.Perm v) : u.sum = v.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp only [List.sum_cons]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem list_bound (T : Ω → Ω) (f : Ω → Int) (n : Nat) (L : List Ω) :
    (L.map (peak T f n)).sum - ((L.map T).map (peak T f n)).sum ≤
      (L.map (selected T f n)).sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.map_cons, List.sum_cons]
    have h := finite_max T f n x
    omega

/-- Finite invariant averaging, allowing repetitions in the sample. -/
theorem invariant_max (T : Ω → Ω) (f : Ω → Int) (n : Nat) (L : List Ω)
    (hT : (L.map T).Perm L) :
    0 ≤ (L.map (selected T f n)).sum := by
  have h := list_bound T f n L
  rw [perm_sum (hT.map (peak T f n))] at h
  omega

private theorem common_horizon (T : Ω → Ω) (f : Ω → Int) (L : List Ω)
    (h : ∀ x ∈ L, ∃ n, 0 < walkSum T f n x) :
    ∃ m, ∀ x ∈ L, 0 < peak T f m x := by
  induction L with
  | nil => exact ⟨0, by simp⟩
  | cons x L ih =>
    rw [List.forall_mem_cons] at h
    obtain ⟨k, hk⟩ := h.1
    obtain ⟨m, hm⟩ := ih h.2
    refine ⟨max k m, ?_⟩
    rw [List.forall_mem_cons]
    exact ⟨Int.lt_of_lt_of_le hk (walkSum_le_peak T f (Nat.le_max_left _ _) x),
      fun y hy => Int.lt_of_lt_of_le (hm y hy) (peak_mono T f (Nat.le_max_right _ _) y)⟩

/-- The positive-segment hypothesis need not supply a common length. -/
theorem positive_segments (T : Ω → Ω) (f : Ω → Int) (L : List Ω)
    (hT : (L.map T).Perm L) (h : ∀ x ∈ L, ∃ n, 0 < walkSum T f n x) :
    0 ≤ (L.map f).sum := by
  obtain ⟨m, hm⟩ := common_horizon T f L h
  have ht := invariant_max T f m L hT
  have e : L.map (selected T f m) = L.map f :=
    List.map_congr_left (fun x hx => if_pos (hm x hx))
  rwa [e] at ht

/-- A signed rescaling, useful for testing whether an average lies below a rational rate. -/
def deficit (p q : Int) (C : Ω → Int) (x : Ω) : Int := p - q * C x

theorem walkSum_deficit (T : Ω → Ω) (p q : Int) (C : Ω → Int) (n : Nat) (x : Ω) :
    walkSum T (deficit p q C) n x = (n : Int) * p - q * walkSum T C n x := by
  induction n generalizing x with
  | zero => simp [walkSum]
  | succ n ih =>
    rw [walkSum, walkSum, ih, Int.natCast_succ, Int.add_mul, Int.one_mul, Int.mul_add]
    unfold deficit
    omega

private theorem sum_deficit (p q : Int) (C : Ω → Int) (L : List Ω) :
    (L.map (deficit p q C)).sum = (L.length : Int) * p - q * (L.map C).sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih,
      Int.natCast_succ, Int.add_mul, Int.one_mul, Int.mul_add]
    unfold deficit
    omega

/-- On an invariant list, one strict low-rate observation per initial state
bounds the total count. For a positive denominator `q`, the threshold is `p / q`. -/
theorem low_rate (T : Ω → Ω) (p q : Int) (C : Ω → Int) (L : List Ω)
    (hT : (L.map T).Perm L)
    (h : ∀ x ∈ L, ∃ n : Nat, q * walkSum T C n x < (n : Int) * p) :
    q * (L.map C).sum ≤ (L.length : Int) * p := by
  have h' : ∀ x ∈ L, ∃ n, 0 < walkSum T (deficit p q C) n x := by
    intro x hx
    obtain ⟨n, hn⟩ := h x hx
    exact ⟨n, by rw [walkSum_deficit]; omega⟩
  have hp := positive_segments T (deficit p q C) L hT h'
  rw [sum_deficit] at hp
  omega

/-- The corresponding high-rate estimate, obtained by reversing the signed test. -/
theorem high_rate (T : Ω → Ω) (p q : Int) (C : Ω → Int) (L : List Ω)
    (hT : (L.map T).Perm L)
    (h : ∀ x ∈ L, ∃ n : Nat, (n : Int) * p < q * walkSum T C n x) :
    (L.length : Int) * p ≤ q * (L.map C).sum := by
  have h' : ∀ x ∈ L, ∃ n : Nat, (-q) * walkSum T C n x < (n : Int) * (-p) := by
    intro x hx
    obtain ⟨n, hn⟩ := h x hx
    exact ⟨n, by rw [Int.neg_mul, Int.mul_neg]; omega⟩
  have hp := low_rate T (-p) (-q) C L hT h'
  rw [Int.neg_mul, Int.mul_neg] at hp
  omega

/-- Restriction to an invariant class preserves the multiset hypothesis. -/
theorem perm_filter (T : Ω → Ω) (L : List Ω) (hT : (L.map T).Perm L)
    (A : Ω → Bool) (hA : ∀ x, A (T x) = A x) :
    ((L.filter A).map T).Perm (L.filter A) := by
  have hp := hT.filter A
  rw [List.filter_map, show A ∘ T = A from funext hA] at hp
  exact hp

/-- Finite analogue of charging deleted ticks against a rational rate threshold. -/
theorem charge_class (T : Ω → Ω) (p q : Int) (C : Ω → Int) (L : List Ω)
    (hT : (L.map T).Perm L) (A : Ω → Bool) (hA : ∀ x, A (T x) = A x)
    (h : ∀ x ∈ L, A x = true → ∃ n : Nat, q * walkSum T C n x < (n : Int) * p) :
    q * ((L.filter A).map C).sum ≤ ((L.filter A).length : Int) * p := by
  apply low_rate T p q C _ (perm_filter T L hT A hA)
  intro x hx
  exact h x (List.mem_filter.mp hx).1 (List.mem_filter.mp hx).2

end CapTick101

#print axioms CapTick101.peak_pos_iff
#print axioms CapTick101.finite_max
#print axioms CapTick101.orbit_bound
#print axioms CapTick101.invariant_max
#print axioms CapTick101.positive_segments
#print axioms CapTick101.walkSum_deficit
#print axioms CapTick101.low_rate
#print axioms CapTick101.high_rate
#print axioms CapTick101.charge_class
