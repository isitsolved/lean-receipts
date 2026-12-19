import LinSinghal.MC
/-!
# Rule V for `d = 2` (the Veronese splitting)

If `a₂ ≤ m - 1`, some nonzero linear form `ℓ` has `ℓ² ∈ J`, and `A ⊇ ℓA ⊇ 0` gives
`a_t = q⁰_t + q¹_{t-1}` with `q⁰ = HF(A/ℓA)`, `q¹ = HF(A/(ℓA + (0:ℓ)))` a quotient of `A/ℓA`.
Both pieces lie in the class for `m - 1` variables.
-/
namespace LS

variable {P : Nat → List Nat → Prop}

structure VFacts (P : Nat → List Nat → Prop) : Prop where
  split : ∀ {m a}, P m a → get a 1 = m → 2 ≤ m → get a 2 ≤ m - 1 →
    ∃ q0 q1 : List Nat, (∀ t, get a t = get q0 t + sh q1 t) ∧ get q0 0 = 1 ∧ get q0 1 = m - 1 ∧
      (∀ u, get q1 u ≤ get q0 u) ∧ P (m-1) q0 ∧ (strip q1 = [] ∨ P (m-1) q1)
  mono : ∀ {e m a}, P e a → e ≤ m → P m a

/-- The Hilbert functions (trailing zeros removed) that pass the `(4,2)` certificate; the theorem
`V42.mem_V42lit` shows that every algebra of the class with at most four variables (`d = 2`) has
its Hilbert function in this list. -/
def V42lit : List (List Nat) :=
  [[1],[1,1],[1,2],[1,2,1],[1,3],[1,3,1],[1,3,2],[1,3,3],[1,3,3,1],[1,4],[1,4,1],[1,4,2],[1,4,3],[1,4,3,1],[1,4,4],[1,4,4,1],[1,4,5],[1,4,5,1],[1,4,5,2],[1,4,6],[1,4,6,1],[1,4,6,2],[1,4,6,3],[1,4,6,4],[1,4,6,4,1]]

/-- Pieces of a Veronese split must be certified `(4,2)` Hilbert functions (or zero). -/
def pieceOK42 (q : List Nat) : Bool := (strip q).isEmpty || decide (strip q ∈ V42lit)

/-- Rule V with the second piece searched among the candidates `cands`. -/
def vsplitL (cands : List (List Nat)) (pieceOK : List Nat → Bool) (m : Nat) (a : List Nat) : Bool :=
  cands.any fun q1 =>
    splitOK pieceOK m a ((List.range a.length).map fun t => get a t - sh q1 t) q1

/-- The extra rule V for `2 ≤ m ≤ 5`: the second piece is zero or a certified `(4,2)` function. -/
def extraV (m : Nat) (a : List Nat) : Bool :=
  m < 2 || 5 < m || m - 1 < get a 2 || vsplitL ([] :: V42lit) pieceOK42 m (pad a (m+1))

theorem strip_eq_of_get_eq : ∀ {a b : List Nat}, (∀ i, get a i = get b i) → strip a = strip b := by
  intro a
  induction a with
  | nil =>
    intro b h
    exact (strip_eq_nil_of_get (fun i => (h i).symm.trans (get_nil i))).symm
  | cons x xs ih =>
    intro b h
    cases b with
    | nil => exact strip_eq_nil_of_get (fun i => (h i).trans (get_nil i))
    | cons y ys =>
      have hxy : x = y := by simpa using h 0
      have hrest : strip xs = strip ys := ih (fun i => by simpa using h (i+1))
      rw [strip_cons, strip_cons, hxy, hrest]

theorem pieceOK42_congr {q q' : List Nat} (h : ∀ i, get q i = get q' i) :
    pieceOK42 q = pieceOK42 q' := by
  simp only [pieceOK42, strip_eq_of_get_eq h]

theorem mem_box : ∀ (bs l : List Nat), l.length = bs.length → (∀ i, get l i ≤ get bs i) → l ∈ box bs := by
  intro bs
  induction bs with
  | nil => intro l hl _; cases l with
    | nil => simp [box]
    | cons _ _ => simp at hl
  | cons b bs ih =>
    intro l hl hle
    cases l with
    | nil => simp at hl
    | cons x xs =>
      simp only [box, List.mem_flatMap, List.mem_range, List.mem_map]
      refine ⟨x, by have := hle 0; simp at this; omega, xs, ih xs (by simpa using hl)
        (fun i => by simpa using hle (i+1)), rfl⟩

theorem length_ciHF_two : ∀ m, (ciHF (List.replicate m 2)).length = m + 1 := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, ciHF, ih]

theorem get_map_range (f : Nat → Nat) (n i : Nat) :
    get ((List.range n).map f) i = if i < n then f i else 0 := by
  split
  · rename_i h; rw [get_eq_of_lt (by simpa using h)]; simp
  · rename_i h; exact get_eq_zero_of_le (by simp; omega)

theorem pieceOK42_of_P (V : VFacts P) (hmem : ∀ {q}, P 4 q → strip q ∈ V42lit)
    {e : Nat} (he : e ≤ 4) {q : List Nat} (hq : strip q = [] ∨ P e q) : pieceOK42 q = true := by
  rcases hq with hq | hq
  · simp [pieceOK42, hq]
  · simp [pieceOK42, hmem (V.mono hq he)]

/-- Rule V holds for every algebra of the class, as a Boolean statement. -/
theorem extraV_ok (F : Facts 2 P) (V : VFacts P) (hmem : ∀ {q}, P 4 q → strip q ∈ V42lit) :
    ∀ {m a}, P m a → get a 1 = m → extraV m (strip a) = true := by
  intro m a h hm
  unfold extraV
  by_cases hm2 : m < 2
  · simp [hm2]
  by_cases hm5 : 5 < m
  · simp [hm5]
  by_cases ha2 : m - 1 < get (strip a) 2
  · simp [ha2]
  simp only [hm2, hm5, ha2, decide_false, Bool.false_or]
  rw [get_strip] at ha2
  obtain ⟨q0, q1, hsum, h00, h01, hdec, hp0, hp1⟩ := V.split h hm (by omega) (by omega)
  have hlen : (strip a).length ≤ m + 1 := by have := F.ciLen h; rwa [length_ciHF_two] at this
  have hzero : ∀ t, m + 1 ≤ t → get a t = 0 := fun t ht => get_strip_eq_zero_of_ge a (by omega)
  have hn : (pad (strip a) (m+1)).length = m + 1 := length_pad hlen
  have haa : ∀ t, get (pad (strip a) (m+1)) t = get a t := fun t => by simp [get_strip]
  unfold vsplitL
  generalize pad (strip a) (m+1) = aa at hn haa ⊢
  let q1' := strip q1
  have hq1' : ∀ u, get q1' u = get q1 u := get_strip q1
  have hsh : ∀ t, sh q1' t = sh q1 t := fun t => by simp [sh, hq1']
  apply List.any_eq_true.mpr
  refine ⟨q1', ?_, ?_⟩
  · rcases hp1 with hp1 | hp1
    · simp [q1', hp1]
    · exact List.mem_cons_of_mem _ (hmem (V.mono hp1 (by omega)))
  · let q0' := (List.range aa.length).map fun t => get aa t - sh q1' t
    have hq0' : ∀ t, get q0' t = get q0 t := by
      intro t; simp only [q0', get_map_range, haa, hsh, hn]; split
      · have := hsum t; omega
      · rename_i ht
        have := hsum t; rw [hzero t (by omega)] at this; omega
    simp only [splitOK, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq,
      decide_eq_true_eq]
    refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · intro t _; rw [hq0', hsh, haa]; exact hsum t
    · rw [hq0']; exact h00
    · rw [hq0']; exact h01
    · intro u _; rw [hq1', hq0']; exact hdec u
    · rw [pieceOK42_congr hq0']
      exact pieceOK42_of_P V hmem (e := m - 1) (by omega) (Or.inr hp0)
    · rw [pieceOK42_congr hq1']
      exact pieceOK42_of_P V hmem (e := m - 1) (by omega) hp1

end LS
