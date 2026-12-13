import Std

/-!
# Selecting a single root with controlled occupancy tails

The input is an integer cumulative energy profile on a sequence of finite
configurations. The bound on the profile is uniform after scaling by a positive
integer denominator, allowed to depend on the configuration. No limit of
real-valued band masses is required.

The separate geometric input is a family of admissible root lists at every
fixed scale. It is stated explicitly in `Supply` below.
-/

namespace CapRoot101

/-- A set of configurations is cofinal if it contains arbitrarily large indices. -/
def Cofinal (P : Nat → Prop) : Prop := ∀ N, ∃ n ≥ N, P n

/-- `below n t` is the total energy of cells with occupancy strictly below `t`. -/
structure Profile where
  den : Nat → Nat
  bound : Nat
  below : Nat → Nat → Nat
  pos : ∀ n, 0 < den n
  mono : ∀ n i j, i ≤ j → below n i ≤ below n j
  bounded : ∀ n t, below n t ≤ bound * den n

private structure Stage where
  keep : Nat → Prop
  often : Cofinal keep
  threshold : Nat

private theorem last_level (P : Nat → Prop) (b : Nat)
    (h0 : P 0) (hb : ∀ k, P k → k ≤ b) : ∃ k, P k ∧ ¬P (k+1) := by
  classical
  apply Classical.byContradiction; intro h
  have hall : ∀ k, P k := by
    intro k
    induction k with
    | zero => exact h0
    | succ k ih =>
      apply Classical.byContradiction; intro h'
      exact h ⟨k, ih, h'⟩
  have hbad := hb (b+1) (hall (b+1))
  omega

private def Refines (F : Profile) (cut : Nat → Nat) (i : Nat) (s t : Stage) : Prop :=
  s.threshold < t.threshold ∧ cut i ≤ t.threshold ∧
    (∀ n, t.keep n → s.keep n) ∧
    ∀ b, ∃ N, ∀ n ≥ N, t.keep n →
      2^(i+1) * (F.below n b - F.below n t.threshold) ≤ F.den n

/-- Choose the last cofinally attainable integer level at the new precision. -/
private theorem refine_stage (F : Profile) (cut : Nat → Nat) (i : Nat) (s : Stage) :
    ∃ t : Stage, Refines F cut i s t := by
  classical
  let r := 2^(i+1)
  let P := fun k : Nat =>
    ∃ a, Cofinal (fun n => s.keep n ∧ k * F.den n ≤ r * F.below n a)
  have h0 : P 0 := by
    refine ⟨0, ?_⟩
    intro N
    obtain ⟨n, hn, hkeep⟩ := s.often N
    exact ⟨n, hn, hkeep, by simp⟩
  have hb : ∀ k, P k → k ≤ r * F.bound := by
    intro k hk
    obtain ⟨a, ha⟩ := hk
    obtain ⟨n, _, _, hkn⟩ := ha 0
    have h := Nat.mul_le_mul_left r (F.bounded n a)
    rw [← Nat.mul_assoc] at h
    exact Nat.le_of_mul_le_mul_right (Nat.le_trans hkn h) (F.pos n)
  obtain ⟨k, hk, hnext⟩ := last_level P (r * F.bound) h0 hb
  obtain ⟨a, ha⟩ := hk
  let t : Stage :=
    ⟨fun n => s.keep n ∧ k * F.den n ≤ r * F.below n a,
      ha, s.threshold + cut i + a + 1⟩
  refine ⟨t, ?_, ?_, ?_, ?_⟩
  · dsimp [t]; omega
  · dsimp [t]; omega
  · intro n hn; exact hn.1
  · intro b
    have he : ∃ N, ∀ n ≥ N, s.keep n → r * F.below n b < (k+1) * F.den n := by
      apply Classical.byContradiction; intro hex
      apply hnext
      refine ⟨b, ?_⟩
      intro N
      apply Classical.byContradiction; intro hh
      apply hex
      refine ⟨N, ?_⟩
      intro n hn hkeep
      exact Nat.lt_of_not_ge (fun hge => hh ⟨n, hn, hkeep, hge⟩)
    obtain ⟨N, hN⟩ := he
    refine ⟨N, ?_⟩
    intro n hn ht
    have hu := hN n hn ht.1
    rw [Nat.add_mul, Nat.one_mul] at hu
    have hl := Nat.le_trans ht.2
      (Nat.mul_le_mul_left r (F.mono n a t.threshold (by dsimp [t]; omega)))
    change r * (F.below n b - F.below n t.threshold) ≤ F.den n
    rw [Nat.mul_sub]
    omega

/-- The high-occupancy bands between the first `L` thresholds and a fixed
upper cutoff `b` all have small scaled mass in this configuration. -/
def BandBounds (F : Profile) (K : Nat → Nat) (L b n : Nat) : Prop :=
  ∀ i < L, 2^(i+1) * (F.below n b - F.below n (K i)) ≤ F.den n

/-- One strictly increasing threshold sequence works at every finite depth,
with arbitrarily late witnesses after the upper cutoff has been fixed. -/
theorem band_selection (F : Profile) (cut : Nat → Nat) :
    ∃ K : Nat → Nat, (∀ i, K i < K (i+1)) ∧ (∀ i, cut i ≤ K i) ∧
      ∀ L b, Cofinal (BandBounds F K L b) := by
  let init : Stage := ⟨fun _ => True, fun N => ⟨N, Nat.le_refl _, trivial⟩, 0⟩
  let step := fun i s => Classical.choose (refine_stage F cut i s)
  let s : Nat → Stage := Nat.rec init step
  have hr : ∀ i, Refines F cut i (s i) (s (i+1)) :=
    fun i => Classical.choose_spec (refine_stage F cut i (s i))
  let K : Nat → Nat := fun i => (s (i+1)).threshold
  refine ⟨K, fun i => (hr (i+1)).1, fun i => (hr i).2.1, ?_⟩
  intro L b
  have eventual : ∃ N, ∀ n ≥ N, (s L).keep n → BandBounds F K L b n := by
    induction L with
    | zero => exact ⟨0, fun _ _ _ i hi => False.elim (Nat.not_lt_zero i hi)⟩
    | succ L ih =>
      obtain ⟨N, hN⟩ := ih
      obtain ⟨M, hM⟩ := (hr L).2.2.2 b
      refine ⟨max N M, ?_⟩
      intro n hn hy i hi
      by_cases hei : i = L
      · subst i; exact hM n (by omega) hy
      · exact hN n (by omega) ((hr L).2.2.1 n hy) i (by omega)
  obtain ⟨N, hN⟩ := eventual
  intro U
  obtain ⟨n, hn, hy⟩ := (s L).often (max U N)
  exact ⟨n, by omega, hN n (by omega) hy⟩

/-- An initial sum of a natural-number sequence. -/
def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total f n + f n

/-- Integer dyadic tail arithmetic with no division: the missing mass
is at least a `2^(-L)` fraction of the initial budget. -/
theorem dyadic_remainder (f : Nat → Nat) (d L : Nat)
    (h : ∀ i < L, 2^(i+1) * f i ≤ d) :
    2^L * total f L + d ≤ 2^L * d := by
  induction L with
  | zero => simp [total]
  | succ L ih =>
    have hu := ih (fun i hi => h i (by omega))
    have hv := h L (by omega)
    rw [total, Nat.mul_add]
    have h₂ (x : Nat) : 2^(L+1) * x = 2 * (2^L * x) := by
      rw [Nat.pow_succ]
      ac_rfl
    rw [h₂ (total f L), h₂ d]
    omega

theorem dyadic_budget (f : Nat → Nat) (d L : Nat)
    (h : ∀ i < L, 2^(i+1) * f i ≤ d) : total f L ≤ d := by
  have hu := dyadic_remainder f d L h
  exact Nat.le_of_mul_le_mul_left (by omega : 2^L * total f L ≤ 2^L * d) (Nat.two_pow_pos _)

/-- A split parent. Its occupation is an unscaled count, its energy is in
the common integer energy units of the entire configuration. -/
structure Cell where
  occ : Nat
  cost : Nat

/-- Only cells of positive energy need to be listed. Distinct cells may have
identical numerical data and are counted with their list multiplicities. -/
def belowCost (t : Nat) (e : Cell) : Nat := if e.occ < t then e.cost else 0
def tailCost (t : Nat) (e : Cell) : Nat := if t ≤ e.occ then e.cost else 0

private theorem sum_mono {β : Type} (f g : β → Nat) (l : List β)
    (h : ∀ e ∈ l, f e ≤ g e) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x l ih =>
    rw [List.forall_mem_cons] at h
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add h.1 (ih h.2)

private theorem sum_perm {l m : List Nat} (h : l.Perm m) : l.sum = m.sum := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp [ih]
  | swap a b l => simp only [List.sum_cons]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem below_mono (l : List Cell) (i j : Nat) (h : i ≤ j) :
    (l.map (belowCost i)).sum ≤ (l.map (belowCost j)).sum := by
  apply sum_mono
  intro e _
  unfold belowCost
  split <;> split <;> omega

private theorem tail_mono (l : List Cell) (i j : Nat) (h : i ≤ j) :
    (l.map (tailCost j)).sum ≤ (l.map (tailCost i)).sum := by
  apply sum_mono
  intro e _
  unfold tailCost
  split <;> split <;> omega

private theorem tail_vanish (l : List Cell) (k : Nat) (h : ∀ e ∈ l, e.occ < k) :
    (l.map (tailCost k)).sum = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.forall_mem_cons] at h
    simp [tailCost, Nat.not_le.mpr h.1, ih h.2]

private theorem split_budget (l : List Cell) (k b : Nat) (hu : ∀ e ∈ l, e.occ < b) :
    (l.map (tailCost k)).sum + (l.map (belowCost k)).sum = (l.map (belowCost b)).sum := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [List.forall_mem_cons] at hu
    have he : tailCost k e + belowCost k e = belowCost b e := by
      unfold belowCost tailCost
      rw [if_pos hu.1]
      split <;> split <;> omega
    have hl := ih hu.2
    simp only [List.map_cons, List.sum_cons]
    omega

/-- The full list of split parents in each configuration, e.g. from nine grids. -/
structure Forest where
  den : Nat → Nat
  bound : Nat
  cells : Nat → List Cell
  pos : ∀ n, 0 < den n
  budget : ∀ n, ((cells n).map Cell.cost).sum ≤ bound * den n

def Forest.profile (F : Forest) : Profile where
  den := F.den
  bound := F.bound
  below n t := ((F.cells n).map (belowCost t)).sum
  pos := F.pos
  mono n i j h := below_mono (F.cells n) i j h
  bounded n t := by
    apply Nat.le_trans _ (F.budget n)
    apply sum_mono
    intro e _
    unfold belowCost
    split <;> omega

variable {α : Type}

/-- A candidate root retains its arbitrary geometric tag, the occupation count,
the scaled mass, and the cells charged to this root in its own grid. -/
structure Root (α : Type) where
  tag : α
  occ : Nat
  mass : Nat
  cells : List Cell

def Root.tail (R : Root α) (k : Nat) : Nat := (R.cells.map (tailCost k)).sum

/-- Exact required input at scale `L`, configuration `n`. The predicate `good`
can specify the two buffered masses, the number of lines, the mass scaling,
and the correspondence of the lists to actual geometric squares.
The permutation ensures no split is charged twice. -/
structure Supply (F : Forest) (D : Nat) (cut : Nat → Nat)
    (good : Nat → Nat → Root α → Prop) (L n : Nat) (pool : List (Root α)) : Prop where
  valid : ∀ R ∈ pool, good L n R
  nonzero : ∀ R ∈ pool, 0 < R.mass
  grows : ∀ R ∈ pool, L+1 ≤ R.occ
  upper : ∀ R ∈ pool, R.occ < cut L
  nested : ∀ R ∈ pool, ∀ e ∈ R.cells, e.occ ≤ R.occ
  enough : F.den n ≤ D * (pool.map Root.mass).sum
  disjoint : ∃ rest, ((pool.flatMap Root.cells) ++ rest).Perm (F.cells n)

private theorem flatten_tail (pool : List (Root α)) (k : Nat) :
    (pool.map (fun R => R.tail k)).sum =
      ((pool.flatMap Root.cells).map (tailCost k)).sum := by
  induction pool with
  | nil => rfl
  | cons R pool ih =>
    rw [List.map_cons, List.sum_cons, ih, List.flatMap_cons, List.map_append, List.sum_append]
    rfl

variable {F : Forest} {D : Nat} {cut : Nat → Nat} {good : Nat → Nat → Root α → Prop}
  {L n : Nat} {pool : List (Root α)}

/-- The total charged tail at threshold `k` fits inside one global band.
If `k` exceeds the upper cutoff, both sides are zero. -/
theorem Supply.tail_bound (s : Supply F D cut good L n pool) (k : Nat) :
    (pool.map (fun R => R.tail k)).sum ≤
      F.profile.below n (cut L) - F.profile.below n k := by
  rw [flatten_tail]
  let selected := pool.flatMap Root.cells
  have hu : ∀ e ∈ selected, e.occ < cut L := by
    intro e he
    obtain ⟨R, hr, hx⟩ := List.mem_flatMap.mp he
    exact Nat.lt_of_le_of_lt (s.nested R hr e hx) (s.upper R hr)
  by_cases hk : k ≤ cut L
  · obtain ⟨rest, hperm⟩ := s.disjoint
    have equal (b : Nat) : F.profile.below n b =
        (selected.map (belowCost b)).sum + (rest.map (belowCost b)).sum := by
      have h := sum_perm (hperm.map (belowCost b))
      rw [List.map_append, List.sum_append] at h
      exact h.symm
    rw [equal (cut L), equal k]
    have hs := split_budget selected k (cut L) hu
    have hr := below_mono rest k (cut L) hk
    change (selected.map (tailCost k)).sum ≤ _
    omega
  · rw [tail_vanish selected k (fun e he => Nat.lt_trans (hu e he) (by omega))]
    exact Nat.zero_le _

private theorem exchange_total (pool : List (Root α)) (K : Nat → Nat) (m : Nat) :
    (pool.map (fun R => total (fun i => R.tail (K i)) m)).sum =
      total (fun i => (pool.map (fun R => R.tail (K i))).sum) m := by
  induction m with
  | zero =>
    simp only [total, List.map_const', List.sum_replicate_nat, Nat.mul_zero]
  | succ m ih =>
    have hs (f g : Root α → Nat) :
        (pool.map (fun R => f R + g R)).sum = (pool.map f).sum + (pool.map g).sum := by
      clear ih
      induction pool with
      | nil => rfl
      | cons x xs h =>
        simp only [List.map_cons, List.sum_cons]
        omega
    simp only [total]
    rw [hs (fun R => total (fun i => R.tail (K i)) m) (fun R => R.tail (K m)), ih]

def Root.charge (R : Root α) (K : Nat → Nat) (m : Nat) : Nat :=
  total (fun i => R.tail (K i)) m

/-- The sum of the weighted charges of all roots consumes at most one denominator. -/
theorem Supply.charge_bound (s : Supply F D cut good L n pool) (K : Nat → Nat)
    (h : BandBounds F.profile K L (cut L) n) :
    (pool.map (fun R => R.charge K L)).sum ≤ F.den n := by
  unfold Root.charge
  rw [exchange_total]
  apply dyadic_budget
  intro i hi
  exact Nat.le_trans (Nat.mul_le_mul_left _ (s.tail_bound (K i))) (h i hi)

private theorem weighted_pick (cost : Root α → Nat) (d B : Nat) (l : List (Root α))
    (hd : 0 < d) (ha : d ≤ B * (l.map Root.mass).sum)
    (hc : (l.map cost).sum ≤ d) :
    ∃ R ∈ l, cost R ≤ B * R.mass := by
  apply Classical.byContradiction
  intro h
  have hbad : ∀ R ∈ l, B * R.mass < cost R :=
    fun R hr => Nat.lt_of_not_ge (fun he => h ⟨R, hr, he⟩)
  have aux (a : List (Root α)) (hgt : ∀ R ∈ a, B * R.mass < cost R) :
      B * (a.map Root.mass).sum + a.length ≤ (a.map cost).sum := by
    induction a with
    | nil => simp
    | cons x a ih =>
      rw [List.forall_mem_cons] at hgt
      have h₁ := hgt.1
      have h₂ := ih hgt.2
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add]
      omega
  have hz := aux l hbad
  have hnil : l = [] := List.eq_nil_of_length_eq_zero (by omega)
  rw [hnil] at ha
  simp at ha
  omega

private theorem step_mono (K : Nat → Nat) (hK : ∀ i, K i < K (i+1)) (i j : Nat)
    (h : i ≤ j) : K i ≤ K j := by
  induction j with
  | zero =>
    have hi : i = 0 := by omega
    rw [hi]; exact Nat.le_refl _
  | succ j ih =>
    by_cases he : i = j+1
    · exact he ▸ Nat.le_refl _
    · have h₁ := ih (by omega)
      exact Nat.le_trans h₁ (Nat.le_of_lt (hK j))

private theorem first_bounded (f : Nat → Nat) (c j : Nat) (h : ∀ i < j, c ≤ f i) :
    j * c ≤ total f j := by
  induction j with
  | zero => simp [total]
  | succ j ih =>
    rw [Nat.succ_mul, total]
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h j (by omega))

private theorem total_mono (f : Nat → Nat) (i j : Nat) (h : i ≤ j) :
    total f i ≤ total f j := by
  induction j with
  | zero =>
    have hi : i = 0 := by omega
    rw [hi]; exact Nat.le_refl _
  | succ j ih =>
    by_cases he : i = j+1
    · exact he ▸ Nat.le_refl _
    · have h₁ := ih (by omega)
      rw [total]
      omega

/-- Inside the chosen root, the same single charge controls every threshold,
including those beyond the depth used to select it. -/
theorem Supply.each_tail (s : Supply F D cut good L n pool) (K : Nat → Nat)
    (hK : ∀ i, K i < K (i+1)) (hk : cut L ≤ K L)
    (R : Root α) (hr : R ∈ pool) (i : Nat) :
    (i+1) * R.tail (K i) ≤ R.charge K L := by
  by_cases hi : i < L
  · let f := fun j => R.tail (K j)
    have hb : ∀ j < i+1, R.tail (K i) ≤ f j := by
      intro j hj
      exact tail_mono R.cells (K j) (K i) (step_mono K hK j i (by omega))
    exact Nat.le_trans (first_bounded f _ (i+1) hb) (total_mono f (i+1) L hi)
  · have hle := Nat.le_trans hk (step_mono K hK L i (by omega))
    have hall : ∀ e ∈ R.cells, e.occ < K i := by
      intro e he
      exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (s.nested R hr e he) (s.upper R hr)) hle
    unfold Root.tail
    rw [tail_vanish R.cells (K i) hall, Nat.mul_zero]
    exact Nat.zero_le _

/-- Certificate for one chosen root; the bound is simultaneous over all `i`. -/
structure Chosen (D : Nat) (cut K : Nat → Nat) (good : Nat → Nat → Root α → Prop)
    (L n : Nat) (R : Root α) : Prop where
  valid : good L n R
  nonzero : 0 < R.mass
  grows : L+1 ≤ R.occ
  upper : R.occ < cut L
  charge : R.charge K L ≤ D * R.mass
  tails : ∀ i, (i+1) * R.tail (K i) ≤ D * R.mass

/-- At any compatible scale and configuration one averaging step suffices. -/
theorem Supply.choose (s : Supply F D cut good L n pool) (K : Nat → Nat)
    (hK : ∀ i, K i < K (i+1)) (hk : cut L ≤ K L)
    (h : BandBounds F.profile K L (cut L) n) :
    ∃ R ∈ pool, Chosen D cut K good L n R := by
  obtain ⟨R, hr, hR⟩ := weighted_pick (fun R => R.charge K L) (F.den n) D pool
    (F.pos n) s.enough (s.charge_bound K h)
  exact ⟨R, hr, s.valid R hr, s.nonzero R hr, s.grows R hr, s.upper R hr, hR,
    fun i => Nat.le_trans (s.each_tail K hK hk R hr i) hR⟩

/-- Buffered-root selection. The geometric premise is only eventual supply
for each separately fixed scale `L`; no uniform bound on its starting index
is assumed. One sequence `K` works for every scale and all its chosen roots. -/
theorem choose_roots (F : Forest) (D : Nat) (cut : Nat → Nat)
    (good : Nat → Nat → Root α → Prop)
    (supply : ∀ L, ∃ N, ∀ n ≥ N, ∃ pool, Supply F D cut good L n pool) :
    ∃ K : Nat → Nat, (∀ i, K i < K (i+1)) ∧ (∀ i, cut i ≤ K i) ∧
      ∀ L B, ∃ n ≥ B, ∃ pool, Supply F D cut good L n pool ∧
        ∃ R ∈ pool, Chosen D cut K good L n R := by
  obtain ⟨K, hK, hk, hb⟩ := band_selection F.profile cut
  refine ⟨K, hK, hk, ?_⟩
  intro L B
  obtain ⟨N, hN⟩ := supply L
  obtain ⟨n, hn, hc⟩ := hb L (cut L) (max B N)
  obtain ⟨pool, hp⟩ := hN n (by omega)
  exact ⟨n, by omega, pool, hp, hp.choose K hK (hk L) hc⟩

/-- All larger occupancy cutoffs inherit any one of the simultaneous bounds. -/
theorem Chosen.uniform_tail {R : Root α} {K : Nat → Nat}
    (h : Chosen D cut K good L n R) (i t : Nat) (ht : K i ≤ t) :
    (i+1) * R.tail t ≤ D * R.mass :=
  Nat.le_trans (Nat.mul_le_mul_left _ (tail_mono R.cells _ _ ht)) (h.tails i)

/-- One strictly increasing sequence of actual configuration indices and
one eligible root in each. For every multiplier `q`, one occupancy cutoff
makes `q * tail ≤ mass` simultaneously for every chosen root. -/
theorem root_sequence (F : Forest) (D : Nat) (cut : Nat → Nat)
    (good : Nat → Nat → Root α → Prop)
    (supply : ∀ L, ∃ N, ∀ n ≥ N, ∃ pool, Supply F D cut good L n pool) :
    ∃ (idx : Nat → Nat) (roots : Nat → Root α) (K : Nat → Nat),
      (∀ L, idx L < idx (L+1)) ∧
      (∀ L, ∃ pool, Supply F D cut good L (idx L) pool ∧ roots L ∈ pool) ∧
      (∀ L, Chosen D cut K good L (idx L) (roots L)) ∧
      ∀ q : Nat, ∃ k, ∀ L t, k ≤ t → q * (roots L).tail t ≤ (roots L).mass := by
  obtain ⟨K, _, _, hp⟩ := choose_roots F D cut good supply
  let next := fun L B => Classical.choose (hp L B)
  let idx : Nat → Nat := Nat.rec (next 0 0) (fun i prev => next (i+1) (prev+1))
  have incr : ∀ L, idx L < idx (L+1) :=
    fun L => (Classical.choose_spec (hp (L+1) (idx L+1))).1
  have hex : ∀ L, ∃ pool, Supply F D cut good L (idx L) pool ∧
      ∃ R ∈ pool, Chosen D cut K good L (idx L) R := by
    intro L
    cases L with
    | zero => exact (Classical.choose_spec (hp 0 0)).2
    | succ i => exact (Classical.choose_spec (hp (i+1) (idx i+1))).2
  let pools := fun L => Classical.choose (hex L)
  have hpool : ∀ L, Supply F D cut good L (idx L) (pools L) :=
    fun L => (Classical.choose_spec (hex L)).1
  have hchoose : ∀ L, ∃ R ∈ pools L, Chosen D cut K good L (idx L) R :=
    fun L => (Classical.choose_spec (hex L)).2
  let roots := fun L => Classical.choose (hchoose L)
  have hroot : ∀ L, Chosen D cut K good L (idx L) (roots L) :=
    fun L => (Classical.choose_spec (hchoose L)).2
  refine ⟨idx, roots, K, incr, ?_, hroot, ?_⟩
  · exact fun L => ⟨pools L, hpool L, (Classical.choose_spec (hchoose L)).1⟩
  · have hD : 0 < D := by
      have hc := (hpool 0).enough
      have hd := F.pos (idx 0)
      by_cases h : D = 0
      · rw [h, Nat.zero_mul] at hc
        omega
      · omega
    intro q
    refine ⟨K (D*q), ?_⟩
    intro L t ht
    have h := (hroot L).uniform_tail (D*q) t ht
    rw [Nat.succ_mul, Nat.mul_assoc] at h
    exact Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.le_add_right _ _) h) hD

end CapRoot101

#print axioms CapRoot101.band_selection
#print axioms CapRoot101.dyadic_remainder
#print axioms CapRoot101.dyadic_budget
#print axioms CapRoot101.Supply.tail_bound
#print axioms CapRoot101.Supply.charge_bound
#print axioms CapRoot101.Supply.each_tail
#print axioms CapRoot101.Supply.choose
#print axioms CapRoot101.choose_roots
#print axioms CapRoot101.Chosen.uniform_tail
#print axioms CapRoot101.root_sequence
