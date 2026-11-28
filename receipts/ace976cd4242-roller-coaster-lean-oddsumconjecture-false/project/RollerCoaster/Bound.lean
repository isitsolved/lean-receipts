import RollerCoaster.Search

/-!
# The bound `W f 0 0 17 ≤ 667865`

The table in `RCCheck/Table.lean` lists claimed bounds for small instances with a fixed
prefix order. `checkAll` re-proves every entry with the verified `search`, where an entry may
only use entries of strictly smaller total length. The last entry is the full problem of
length 17.
-/

namespace RC

theorem bsearch_mem (arr : Array Entry) (code : ℕ) :
    ∀ (fuel lo hi : ℕ) (e : Entry), bsearch arr code fuel lo hi = some e → e ∈ arr
  | 0, _, _, _, h => by simp [bsearch] at h
  | fuel + 1, lo, hi, e, h => by
    rw [bsearch] at h
    split at h
    · split at h
      · exact absurd h (by simp)
      · rename_i e' he'
        split at h
        · have : e' = e := by simpa using h
          subst this
          exact Array.mem_of_getElem? he'
        · split at h
          · exact bsearch_mem arr code fuel _ _ e h
          · exact bsearch_mem arr code fuel _ _ e h
    · exact absurd h (by simp)

theorem lookup_sound {key : List ℕ} {q v : ℕ} (h : lookup key q = some v) :
    ∃ e ∈ entriesL, e.key = key ∧ e.q = q ∧ e.v = v := by
  unfold lookup at h
  split at h
  · rename_i e he
    split at h
    · rename_i hk
      have hm := bsearch_mem _ _ _ _ _ _ he
      refine ⟨e, ?_, hk.1, hk.2, by simpa using h⟩
      simpa [entriesA] using hm
    · exact absurd h (by simp)
  · exact absurd h (by simp)

theorem table_valid (hc : checkAll () = true) :
    ∀ (n : ℕ) (e : Entry), e ∈ entriesL → e.key.length + e.q < n → Valid e.key e.q e.v := by
  unfold checkAll at hc
  rw [Bool.and_eq_true, List.all_eq_true] at hc
  intro n
  induction n with
  | zero => intro e _ h; omega
  | succ n ih =>
    intro e he _ f hinj hord
    refine search_sound lookup _ 6 ?_ e.q e.key e.v (hc.1 e he) f hinj hord
    intro key q v hl hlt
    obtain ⟨e', he', rfl, rfl, rfl⟩ := lookup_sound hl
    exact ih e' he' (by omega)

theorem checkAll_true : checkAll () = true := by native_decide

/-- **Main bound.** Every sequence of 17 distinct integers has weight at most 667865. -/
theorem W_le_17 (f : ℕ → ℤ) (hinj : InjOnN f 17) : W f 0 0 17 ≤ 667865 := by
  have hc := checkAll_true
  have hl : lookup [] 17 = some 667865 := by
    have := hc
    unfold checkAll at this
    rw [Bool.and_eq_true] at this
    simpa using this.2
  obtain ⟨e, he, hk, hq, hv⟩ := lookup_sound hl
  have hval := table_valid hc 18 e he (by rw [hk, hq]; simp)
  rw [hk, hq, hv] at hval
  exact hval f hinj ⟨List.Pairwise.nil, by simp⟩

end RC
