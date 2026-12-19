import LinSinghal.Cert.Cert42
import LinSinghal.Cert.Cert33
import LinSinghal.Cert.Cert52
import LinSinghal.Cert.Cert34
import LinSinghal.V
/-!
# Main theorems

For each certified `(m,d)`, every Hilbert function of an algebra of the class satisfies the
Artinian Lin–Singhal bound, and therefore its length is at most Lin–Singhal's `H'_{r-(m-1)}(d,m)`
whenever `a₀ + ⋯ + a_d ≤ N - r`.  The algebraic input is the structure `Facts` (and `VFacts` for
rule V); see Section 3 of the manuscript.
-/
namespace LS

variable {P : Nat → List Nat → Prop}

theorem bound42 (F : Facts 2 P) : ∀ {a}, P 4 a → boundB 4 2 a = true :=
  fun h => bound_of_cert F (extra := noExtra) (fun _ _ => rfl) (m := 4) (fuel := 12) cert42 h

theorem bound33 (F : Facts 3 P) : ∀ {a}, P 3 a → boundB 3 3 a = true :=
  fun h => bound_of_cert F (extra := noExtra) (fun _ _ => rfl) (m := 3) (fuel := 12) cert33 h

/-- The certified `(4,2)` list contains every Hilbert function of the class (four variables). -/
def V42list : List (List Nat) :=
  (seqs 2 4 D42).filterMap fun a => if f42 a && chk noExtra 2 13 true 4 a then some (strip a) else none

theorem V42list_eq : V42list = V42lit := by decide +kernel

theorem mem_V42lit (F : Facts 2 P) {q : List Nat} (h : P 4 q) : strip q ∈ V42lit := by
  rw [← V42list_eq]
  have hmem := pad_mem_seqs F h
  have hchk : chk noExtra 2 13 true 4 (pad (strip q) D42.length) = true := by
    rw [← chk_strip, strip_pad, strip_strip]
    exact chk_of_P F (extra := noExtra) (fun _ _ => rfl) _ _ _ _ (F.stripP h)
  have hb : boundB 4 2 (pad (strip q) D42.length) = true := by
    rw [boundB_pad, boundB_strip]; exact bound42 F h
  apply List.mem_filterMap.mpr
  refine ⟨pad (strip q) D42.length, hmem, ?_⟩
  simp [f42, hchk, hb, strip_pad, strip_strip]

theorem bound52 (F : Facts 2 P) (V : VFacts P) : ∀ {a}, P 5 a → boundB 5 2 a = true :=
  fun h => bound_of_cert F (extra := extraV) (extraV_ok F V (mem_V42lit F)) (m := 5) (fuel := 12)
    cert52 h

theorem cOf_le_34 : ∀ L, L ≤ 4 ^ 3 → cOf 3 4 L ≤ L := by decide +kernel

theorem cOf_step_34' : ∀ L, L ≤ 4 ^ 3 → (1 ≤ L → cOf 3 4 L ≤ cOf 3 4 (L-1) + 1 ∧
    (cOf 3 4 L = cOf 3 4 (L-1) + 1 →
      (decide (4 ^ 3 ≤ L - 1) || decide (digitSum 4 (L - 1) ≤ 4)) = true)) := by
  decide +kernel

theorem cOf_step_34 : ∀ L, 1 ≤ L → L ≤ 4 ^ 3 → cOf 3 4 L ≤ cOf 3 4 (L-1) + 1 ∧
    (cOf 3 4 L = cOf 3 4 (L-1) + 1 →
      (decide (4 ^ 3 ≤ L - 1) || decide (digitSum 4 (L - 1) ≤ 4)) = true) :=
  fun L h1 h2 => cOf_step_34' L h2 h1

theorem bound34 (F : Facts 4 P) : ∀ {a}, P 3 a → boundB 3 4 a = true :=
  fun h => bound_of_cert_mc F (extra := noExtra) (fun _ _ => rfl) (m := 3) (fuel := 12) cert34
    cOf_le_34 cOf_step_34 h

/-! ## Lin–Singhal's `H'` -/

/-- All `k`-tuples of naturals with sum `s`, in decreasing lexicographic order. -/
def tuples : Nat → Nat → List (List Nat)
  | s, 0 => if s = 0 then [[]] else []
  | s, 1 => [[s]]
  | s, k+2 => (List.range (s+1)).reverse.flatMap fun x => (tuples (s - x) (k+1)).map (x :: ·)

/-- `Ω'(d,m)`: tuples `(α₁,…,α_{m+1})` with sum `d` and `d ∉ {α₂,…,α_m}`, decreasing. -/
def omegaPrime (m d : Nat) : List (List Nat) :=
  (tuples d (m+1)).filter fun α => !((List.range (m-1)).any fun j => get α (j+1) == d)

/-- `H'_{r-(m-1)}(d,m) = α₁ d^{m-1} + ⋯ + α_m` for the `(r-(m-1))`-th largest tuple of `Ω'(d,m)`. -/
def HLS (m d r : Nat) : Nat :=
  let α := (omegaPrime m d).getD (r - m) []
  ((List.range m).map fun i => get α i * d ^ (m - 1 - i)).sum

/-- The finite bridge from the Artinian bound to `H'`. -/
def bridgeOK (m d : Nat) : Bool :=
  let N := choose (m+d) d
  (List.range (N+1)).all fun r =>
    r < m || (List.range (d^m+1)).all fun L => !(cOf m d L ≤ N - r) || L ≤ HLS m d r

theorem bridge42 : bridgeOK 4 2 = true := by decide +kernel
theorem bridge33 : bridgeOK 3 3 = true := by decide +kernel
theorem bridge52 : bridgeOK 5 2 = true := by decide +kernel
theorem bridge34 : bridgeOK 3 4 = true := by decide +kernel

theorem length_le_HLS {m d : Nat} (hbr : bridgeOK m d = true) {a : List Nat}
    (hb : boundB m d a = true) (hlen : total a ≤ d ^ m) {r : Nat} (hr1 : m ≤ r)
    (hr2 : r ≤ choose (m+d) d) (hH : sumTo a d ≤ choose (m+d) d - r) : total a ≤ HLS m d r := by
  unfold bridgeOK at hbr
  have h1 := List.all_eq_true.mp hbr r (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
  rcases h1 with h1 | h1
  · omega
  · have h2 := List.all_eq_true.mp h1 (total a) (List.mem_range.mpr (by omega))
    simp only [boundB, decide_eq_true_eq] at hb
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_le,
      decide_eq_true_eq] at h2
    rcases h2 with h2 | h2
    · omega
    · exact h2

/-- **Main theorem (Artinian form).**  If `a` is the Hilbert function of an algebra of the class
and `a₀ + ⋯ + a_d ≤ N - r` with `m ≤ r ≤ N = C(m+d,d)`, then `dim A ≤ H'_{r-(m-1)}(d,m)`, for
`(m,d) ∈ {(4,2), (5,2), (3,3), (3,4)}`. -/
theorem main42 (F : Facts 2 P) {a : List Nat} (h : P 4 a) {r : Nat} (hr1 : 4 ≤ r)
    (hr2 : r ≤ choose (4+2) 2) (hH : sumTo a 2 ≤ choose (4+2) 2 - r) : total a ≤ HLS 4 2 r :=
  length_le_HLS bridge42 (bound42 F h) (F.len h) hr1 hr2 hH

theorem main52 (F : Facts 2 P) (V : VFacts P) {a : List Nat} (h : P 5 a) {r : Nat} (hr1 : 5 ≤ r)
    (hr2 : r ≤ choose (5+2) 2) (hH : sumTo a 2 ≤ choose (5+2) 2 - r) : total a ≤ HLS 5 2 r :=
  length_le_HLS bridge52 (bound52 F V h) (F.len h) hr1 hr2 hH

theorem main33 (F : Facts 3 P) {a : List Nat} (h : P 3 a) {r : Nat} (hr1 : 3 ≤ r)
    (hr2 : r ≤ choose (3+3) 3) (hH : sumTo a 3 ≤ choose (3+3) 3 - r) : total a ≤ HLS 3 3 r :=
  length_le_HLS bridge33 (bound33 F h) (F.len h) hr1 hr2 hH

theorem main34 (F : Facts 4 P) {a : List Nat} (h : P 3 a) {r : Nat} (hr1 : 3 ≤ r)
    (hr2 : r ≤ choose (3+4) 4) (hH : sumTo a 4 ≤ choose (3+4) 4 - r) : total a ≤ HLS 3 4 r :=
  length_le_HLS bridge34 (bound34 F h) (F.len h) hr1 hr2 hH

end LS
