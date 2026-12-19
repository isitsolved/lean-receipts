import LinSinghal.Facts
/-!
# Monomial models of the hypothesis package

A *model* is a finite family `M m` of Hilbert functions (trailing zeros removed), with `M m = []`
for all large `m`.  It defines the predicate `fun m a => strip a ∈ M m`.  The theorem
`facts_of_checks` shows that this predicate satisfies `Facts d` as soon as a finite list of
Boolean checks passes; the checks are then run by the kernel for concrete models.

The concrete models (`LinSinghal.Model34` and its analogues) list the Hilbert functions of the
monomial algebras `𝕜[x₁,…,x_m]/J` with `x₁^d,…,x_m^d ∈ J`.  Each listed function comes with an
explicit order ideal of `{0,…,d-1}^m` (its standard monomials, encoded by column heights), and
the kernel checks that the order ideal has the listed Hilbert function.  Nothing in a model is
derived from the conclusion of the main theorems.
-/
namespace LS

/-- Points of `{0,…,d-1}^n` in lexicographic order. -/
def cube (d : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => (List.range d).flatMap fun i => (cube d n).map (i :: ·)

/-- Position of `u` in `cube d n`. -/
def cubeIndex (d : Nat) (u : List Nat) : Nat := u.foldl (fun s x => s * d + x) 0

/-- Column heights `h` over `cube d n` describe the order ideal
`{(u,k) : u ∈ {0,…,d-1}^n, k < h(u)}` of `{0,…,d-1}^(n+1)` when every height is at most `d` and
the heights do not increase along any coordinate. -/
def isDownHeights (d n : Nat) (h : List Nat) : Bool :=
  h.length == d ^ n &&
    ((cube d n).zip h).all fun p =>
      decide (p.2 ≤ d) && (List.range n).all fun j =>
        get p.1 j == 0 || decide (p.2 ≤ get h (cubeIndex d p.1 - d ^ (n - 1 - j)))

/-- Number of points of that order ideal in each degree `0,…,s`: its Hilbert function. -/
def hfOfHeights (d n s : Nat) (h : List Nat) : List Nat :=
  (List.range (s+1)).map fun t =>
    ((cube d n).zip h).foldl
      (fun c p => if p.1.sum ≤ t && t < p.1.sum + p.2 then c + 1 else c) 0

/-- All finite checks for one Hilbert function `b` of `M m`, one conjunct per field of `Facts`.
`mem k x` is a membership test for `M k`; only its soundness is used (`facts_of_checks`). -/
def checkAll (d : Nat) (mem : Nat → List Nat → Bool) (m : Nat) (b : List Nat) : Bool :=
  (get b 0 == 1) &&
  decide (get b 1 ≤ m) &&
  mem (get b 1) b &&
  ((List.range b.length).all fun i => decide (get b i ≤ get (ciHF (List.replicate m d)) i)) &&
  decide (b.length ≤ (ciHF (List.replicate m d)).length) &&
  growthOK d (pad b (ciHF (List.replicate m d)).length) &&
  localOK m d b &&
  (decide (b.length < 2) || mem m (strip (decTop b))) &&
  (decide (b.length < 2) ||
    (allLinks m d b).all fun ap => strip ap == [] || mem m (strip ap)) &&
  decide (total b ≤ d ^ m)

/-- Membership through an index: `L.getD t []` is one bucket of the family `L`. -/
theorem mem_flatten_of_getD {L : List (List (List Nat))} {t : Nat} {x : List Nat}
    (h : (L.getD t []).contains x = true) : x ∈ L.flatten := by
  rw [List.contains_iff_mem] at h
  rw [List.mem_flatten]
  by_cases ht : t < L.length
  · refine ⟨L[t], List.getElem_mem ht, ?_⟩
    simpa [List.getD_eq_getElem?_getD, ht] using h
  · simp [List.getD_eq_getElem?_getD, ht] at h

theorem decTop_strip (a : List Nat) : decTop (strip a) = decTop a := by
  simp only [decTop, strip_strip]

theorem get_le_of_range_all {b D : List Nat}
    (h : ((List.range b.length).all fun i => decide (get b i ≤ get D i)) = true) :
    ∀ i, get b i ≤ get D i := by
  intro i
  by_cases hi : i < b.length
  · have := List.all_eq_true.mp h i (List.mem_range.mpr hi)
    simpa using this
  · rw [get_eq_zero_of_le (by omega)]; exact Nat.zero_le _

/-- **Soundness of the finite checks.**  If every member of every `M m` passes `checkAll`, the
predicate `strip a ∈ M m` satisfies the corrected hypothesis package `Facts d`. -/
theorem facts_of_checks {d : Nat} {M : Nat → List (List Nat)} {mem : Nat → List Nat → Bool}
    (hmem : ∀ k x, mem k x = true → x ∈ M k)
    (hM : ∀ m, (M m).all (checkAll d mem m) = true) :
    Facts d (fun m a => strip a ∈ M m) := by
  have key : ∀ {m a}, strip a ∈ M m → checkAll d mem m (strip a) = true :=
    fun {m} {_} h => List.all_eq_true.mp (hM m) _ h
  have unpack : ∀ {m a}, strip a ∈ M m →
      get (strip a) 0 = 1 ∧ get (strip a) 1 ≤ m ∧ strip a ∈ M (get (strip a) 1) ∧
      (∀ i, get (strip a) i ≤ get (ciHF (List.replicate m d)) i) ∧
      (strip a).length ≤ (ciHF (List.replicate m d)).length ∧
      growthOK d (pad (strip a) (ciHF (List.replicate m d)).length) = true ∧
      localOK m d (strip a) = true ∧
      (2 ≤ (strip a).length → strip (decTop (strip a)) ∈ M m) ∧
      (2 ≤ (strip a).length → ∀ ap ∈ allLinks m d (strip a), strip ap ≠ [] → strip ap ∈ M m) ∧
      total (strip a) ≤ d ^ m := by
    intro m a h
    have hk := key h
    simp only [checkAll, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hk
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := hk
    refine ⟨h0, h1, hmem _ _ h2, get_le_of_range_all h3, h4, h5, h6, ?_, ?_, h9⟩
    · intro hl
      rcases h7 with h7 | h7
      · omega
      · exact hmem _ _ h7
    · intro hl ap hap hne
      rcases h8 with h8 | h8
      · omega
      · have := List.all_eq_true.mp h8 ap hap
        simp only [Bool.or_eq_true, beq_iff_eq] at this
        rcases this with h | h
        · exact absurd h hne
        · exact hmem _ _ h
  refine
    { head := ?_, vars := ?_, stripP := ?_, eff := ?_, ci := ?_, ciLen := ?_, growth := ?_,
      loc := ?_, links := ?_, socle := ?_, len := ?_ }
  · intro m a h; have := (unpack h).1; rwa [get_strip] at this
  · intro m a h; have := (unpack h).2.1; rwa [get_strip] at this
  · intro m a h; show strip (strip a) ∈ M m; rw [strip_strip]; exact h
  · intro m a h; have := (unpack h).2.2.1; rwa [get_strip] at this
  · intro m a h i; have := (unpack h).2.2.2.1 i; rwa [get_strip] at this
  · intro m a h; exact (unpack h).2.2.2.2.1
  · intro m a h; exact (unpack h).2.2.2.2.2.1
  · intro m a h; exact (unpack h).2.2.2.2.2.2.1
  · intro m a h hl ap hap hne; exact (unpack h).2.2.2.2.2.2.2.2.1 hl ap hap hne
  · intro m a h hl
    have := (unpack h).2.2.2.2.2.2.2.1 hl
    show strip (decTop a) ∈ M m
    rwa [decTop_strip] at this
  · intro m a h; have := (unpack h).2.2.2.2.2.2.2.2.2; rwa [total_strip] at this

end LS
