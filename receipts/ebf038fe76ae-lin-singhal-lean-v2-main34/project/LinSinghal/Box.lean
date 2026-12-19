import LinSinghal.Lemmas
/-!
# The pruned enumeration of candidate Hilbert functions, and its completeness
-/
namespace LS

/-- Upper bound for the entry in position `i` (`a₁ ≤ m`, and `aᵢ ≤ Dᵢ`). -/
def cap (m : Nat) (D : List Nat) (i : Nat) : Nat := if i = 1 then min m (get D 1) else get D i

/-- Admissibility of the value `v` in position `i` after the prefix `pre`: the cap, and rules M, G
between positions `i-1` and `i` (for `i ≥ 2`). -/
def okAt (d m : Nat) (D pre : List Nat) (i v : Nat) : Bool :=
  v ≤ cap m D i &&
    (i < 2 || (v ≤ macUp (get pre (i-1)) (i-1) &&
      (i < d || get pre (i-1) == 0 || v < macUp (get pre (i-1)) (i-1))))

/-- Depth-first enumeration: `k` more positions after the prefix `pre`. -/
def seqsAux (d m : Nat) (D : List Nat) : Nat → List Nat → List (List Nat)
  | 0, pre => [pre]
  | k+1, pre =>
    ((List.range (cap m D pre.length + 1)).filter (fun v => okAt d m D pre pre.length v)).flatMap
      fun v => seqsAux d m D k (pre ++ [v])

/-- All candidates of length `D.length` starting with `1`. -/
def seqs (d m : Nat) (D : List Nat) : List (List Nat) := seqsAux d m D (D.length - 1) [1]

theorem take_succ_get {a : List Nat} {i : Nat} (h : i < a.length) :
    a.take (i+1) = a.take i ++ [get a i] := by
  rw [List.take_succ, List.getElem?_eq_getElem h, get_eq_of_lt h]; rfl

theorem mem_seqsAux (d m : Nat) (D : List Nat) :
    ∀ (k : Nat) (pre a : List Nat), a.length = pre.length + k → a.take pre.length = pre →
      (∀ i, pre.length ≤ i → i < a.length → okAt d m D (a.take i) i (get a i) = true) →
      a ∈ seqsAux d m D k pre := by
  intro k
  induction k with
  | zero =>
    intro pre a hl ht _
    have : a = pre := by rw [← ht, List.take_of_length_le (by omega)]
    simp [seqsAux, this]
  | succ k ih =>
    intro pre a hl ht hok
    have hi : pre.length < a.length := by omega
    have hv := hok pre.length (Nat.le_refl _) hi
    rw [ht] at hv
    simp only [seqsAux, List.mem_flatMap, List.mem_filter, List.mem_range]
    refine ⟨get a pre.length, ⟨?_, hv⟩, ?_⟩
    · simp only [okAt, Bool.and_eq_true, decide_eq_true_eq] at hv
      omega
    · have ht' : a.take (pre ++ [get a pre.length]).length = pre ++ [get a pre.length] := by
        simp only [List.length_append, List.length_singleton]
        rw [take_succ_get hi, ht]
      apply ih _ _ (by simp; omega) ht'
      intro i h1 h2
      exact hok i (by simp at h1; omega) h2

theorem mem_seqs (d m : Nat) (D a : List Nat) (hD : 1 ≤ D.length) (hl : a.length = D.length)
    (h0 : get a 0 = 1)
    (hok : ∀ i, 1 ≤ i → i < a.length → okAt d m D (a.take i) i (get a i) = true) :
    a ∈ seqs d m D := by
  apply mem_seqsAux d m D (D.length - 1) [1] a (by simp; omega)
  · show a.take 1 = [1]
    have h1 : 0 < a.length := by omega
    have := take_succ_get (a := a) (i := 0) h1
    simp only [List.take_zero, List.nil_append] at this
    rw [this, h0]
  · intro i h1 h2
    exact hok i (by simpa using h1) h2

end LS
