import Split
namespace FL

/-- b is a floor ceiling, not the height of every step in the floor. -/
def allow (c g o : Seq) (i z : Nat) : Bool :=
  decide (i + z < c.length) &&
    g.all (fun b => decide (rank g (b+1) ≤ rank o (b+1) + i ∨
                             i + z < rank c (b+1)))

def Gates (c g o y : Seq) : Prop :=
  Weak y ∧ ∀ i, i < y.length → allow c g o i (val y i) = true

theorem allow_iff (c g o : Seq) (i z : Nat) :
    allow c g o i z = true ↔ i+z < c.length ∧
    ∀ b ∈ g, rank o (b+1) + i < rank g (b+1) → i+z < rank c (b+1) := by
  simp only [allow,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  constructor
  · rintro ⟨h,a⟩
    exact ⟨h,fun b hb r => (a b hb).resolve_left (by omega)⟩
  · rintro ⟨h,a⟩
    refine ⟨h,fun b hb => ?_⟩
    by_cases e : rank g (b+1) ≤ rank o (b+1) + i
    · exact Or.inl e
    · exact Or.inr (a b hb (by omega))

theorem relax {c g o : Seq} {i a b : Nat} (le : a ≤ b) (ok : allow c g o i b = true) :
    allow c g o i a = true := by
  rw [allow_iff] at *
  exact ⟨by omega,fun t m h => Nat.lt_of_le_of_lt (by omega) (ok.2 t m h)⟩

theorem Gates.code {c g o y : Seq} (h : Gates c g o y) : Code c y :=
  ⟨h.1,fun i hi => ((allow_iff _ _ _ _ _).mp (h.2 i hi)).1⟩

def best (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => if f (n+1) then n+1 else best f n

theorem best_spec (f : Nat → Bool) (n k : Nat) (hk : k ≤ n) (ok : f k = true) :
    k ≤ best f n ∧ f (best f n) = true := by
  induction n with
  | zero => have : k = 0 := by omega
            subst k; exact ⟨Nat.le_refl _,ok⟩
  | succ n ih =>
    rw [best]
    split
    · exact ⟨hk,by assumption⟩
    · have h : k ≠ n+1 := by intro e; subst k; contradiction
      exact ih (by omega)

def suffixOK (c g o : Seq) (d i z : Nat) : Bool :=
  (List.range d).all (fun j => decide (j < i) || allow c g o j z)

theorem suffix_iff (c g o : Seq) (d i z : Nat) :
    suffixOK c g o d i z = true ↔
      ∀ j, i ≤ j → j < d → allow c g o j z = true := by
  simp only [suffixOK,List.all_eq_true,List.mem_range,Bool.or_eq_true,decide_eq_true_eq]
  constructor
  · exact fun h j ij hj => (h j hj).resolve_left (by omega)
  · intro h j hj
    by_cases e : j < i
    · exact Or.inl e
    · exact Or.inr (h j (by omega) hj)

def cap (c g o : Seq) (d : Nat) : Seq :=
  (List.range d).map (fun i => best (suffixOK c g o d i) c.length)

@[simp] theorem cap_len (c g o : Seq) (d : Nat) : (cap c g o d).length = d := by
  simp [cap]

theorem cap_at {c g o : Seq} {d i : Nat} (hi : i < d) :
    val (cap c g o d) i = best (suffixOK c g o d i) c.length := by
  rw [at_lt (by simpa using hi : i < (cap c g o d).length)]
  simp [cap]

variable {c g o y : Seq}
theorem max_spec (h : Gates c g o y) {i : Nat} (hi : i < y.length) :
    val y i ≤ val (cap c g o y.length) i ∧
    suffixOK c g o y.length i (val (cap c g o y.length) i) = true := by
  rw [cap_at hi]
  have b := h.code.bound i hi
  apply best_spec _ _ _ (by omega)
  exact (suffix_iff ..).mpr (fun j ij hj => relax (h.1.mono ij hj) (h.2 j hj))

theorem cap_good (h : Gates c g o y) :
    Gates c g o (cap c g o y.length) := by
  have suf (i : Nat) (hi : i < y.length) :=
    (suffix_iff ..).mp (max_spec h hi).2
  constructor
  · apply weak_of; intro i j ij hj
    rw [cap_len] at hj
    have a := suf i (by omega) i (Nat.le_refl _) (by omega)
    have b := ((allow_iff ..).mp a).1
    rw [cap_at hj]
    exact (best_spec _ _ _ (by omega : val (cap c g o y.length) i ≤ c.length)
      ((suffix_iff ..).mpr (fun k jk hk => suf i (by omega) k (by omega) hk))).1
  · intro i hi
    rw [cap_len] at hi
    exact suf i hi i (Nat.le_refl _) hi

theorem fits_cap (h : Gates c g o y) : Fits 0 (cap c g o y.length) y := by
  rw [fits_iff,rise_iff]
  exact ⟨⟨h.1,fun _ _ => Nat.zero_le _⟩,by simp,fun _ hi => (max_spec h hi).1⟩

theorem under {u : Seq} (hu : Gates c g o u) (hf : Fits 0 u y) : Gates c g o y := by
  rw [fits_iff,rise_iff] at hf
  exact ⟨hf.1.1, fun i hi => relax (hf.2.2 i hi) (hu.2 i (by omega))⟩
end FL
