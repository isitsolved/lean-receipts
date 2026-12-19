import LinSinghal.V
import LinSinghal.ModelBasic
/-!
# Monomial models of rule V (`d = 2`)

`vfacts_of_checks` turns finite Boolean checks on a model `M` into the hypothesis package
`VFacts` for the predicate `fun m a => strip a ∈ M m`.  The splitting of a member `b` of `M m` is
found by searching the second piece among `[]` and the members of `M (m-1)`; the first piece is
then determined.
-/
namespace LS

/-- `q1` is a valid second piece for `b` in `m` variables, within the model `M`. -/
def splitGood (M : Nat → List (List Nat)) (m : Nat) (b q1 : List Nat) : Bool :=
  let L := max b.length (q1.length + 1)
  let q0 := (List.range L).map fun t => get b t - sh q1 t
  (List.range L).all (fun t => get b t == get q0 t + sh q1 t) &&
  (get q0 0 == 1) && (get q0 1 == m - 1) &&
  (List.range q1.length).all (fun u => decide (get q1 u ≤ get q0 u)) &&
  (M (m-1)).contains (strip q0) &&
  (strip q1 == [] || (M (m-1)).contains (strip q1))

/-- The rule-V check for one member `b` of `M m`. -/
def vcheck (M : Nat → List (List Nat)) (m : Nat) (b : List Nat) : Bool :=
  !((get b 1 == m) && decide (2 ≤ m) && decide (m ≤ 5) && decide (get b 2 ≤ m - 1)) ||
    ([] :: M (m-1)).any fun q1 => splitGood M m b q1

theorem get_map_range_eq_zero {f : Nat → Nat} {L t : Nat} (h : L ≤ t) :
    get ((List.range L).map f) t = 0 :=
  get_eq_zero_of_le (by simp; omega)

/-- **Soundness of the rule-V checks.**  If every member of every `M m` passes `vcheck`, and
`M e` is contained in `M 4` for `e ≤ 4`, the model predicate satisfies `VFacts`. -/
theorem vfacts_of_checks {M : Nat → List (List Nat)}
    (hs : ∀ m, (M m).all (vcheck M m) = true)
    (hm : ∀ e, e ≤ 4 → (M e).all (fun b => (M 4).contains b) = true) :
    VFacts (fun m a => strip a ∈ M m) := by
  constructor
  · intro m a h h1 h2 h5 ha2
    have hv := List.all_eq_true.mp (hs m) _ h
    have hg : ((get (strip a) 1 == m) && decide (2 ≤ m) && decide (m ≤ 5) &&
        decide (get (strip a) 2 ≤ m - 1)) = true := by
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, get_strip]
      exact ⟨⟨⟨h1, h2⟩, h5⟩, ha2⟩
    simp only [vcheck, hg, Bool.not_true, Bool.false_or, List.any_eq_true] at hv
    obtain ⟨q1, -, hq⟩ := hv
    simp only [splitGood, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true,
      List.contains_iff_mem, List.all_eq_true, List.mem_range] at hq
    obtain ⟨⟨⟨⟨⟨hsum, h0⟩, h1'⟩, hle⟩, hq0⟩, hq1⟩ := hq
    refine ⟨(List.range (max (strip a).length (q1.length + 1))).map
      (fun t => get (strip a) t - sh q1 t), q1, ?_, h0, h1', ?_, hq0, hq1⟩
    · intro t
      rw [← get_strip a t]
      by_cases ht : t < max (strip a).length (q1.length + 1)
      · exact hsum t ht
      · have hb : get (strip a) t = 0 := get_eq_zero_of_le (by omega)
        have hq : sh q1 t = 0 := by
          unfold sh; split
          · rfl
          · exact get_eq_zero_of_le (by omega)
        rw [hb, hq, get_map_range_eq_zero (by omega)]
    · intro u
      by_cases hu : u < q1.length
      · exact hle u hu
      · rw [get_eq_zero_of_le (by omega)]; exact Nat.zero_le _
  · intro e a h he
    have := List.all_eq_true.mp (hm e he) _ h
    simpa [List.contains_iff_mem] using this

end LS
