import LinSinghal.Box
/-!
# From the rules to the bound

`Facts d P` packages the algebraic input.  The intended `P m a` means: `a` is, up to trailing zeros,
the Hilbert function of a nonzero standard graded algebra `𝕜[x₁,…,x_m]/J` (`𝕜` algebraically
closed, any characteristic) whose degree-`d` component `J_d` has no common zero in `ℙ^{m-1}`; for
`m = 0` the only such algebra is `𝕜`.  Every field is proved for that class in Section 3 of the
manuscript; here the fields are hypotheses.  From them, a kernel-checked certificate yields the
bound for all `a` with `P m a`.

Version 1 of this structure was unsatisfiable by any predicate with a single instance (audit
iis:2612.01656): the unguarded `links` field, combined with fictitious complete-intersection types
at `m = 0`, forced `P 0 [1,1]`, contradicting `vars`.  Version 2 removes the fictitious types (see
`ciTypes`) and guards `links`; `LinSinghal.Model` proves the corrected package satisfiable by
monomial models containing the extremal quartic Hilbert function.
-/
namespace LS

structure Facts (d : Nat) (P : Nat → List Nat → Prop) : Prop where
  /-- `a₀ = 1` (manuscript, Lemma 3.1(a)). -/
  head   : ∀ {m a}, P m a → get a 0 = 1
  /-- `a₁ ≤ m` (Lemma 3.1(a)). -/
  vars   : ∀ {m a}, P m a → get a 1 ≤ m
  /-- Hilbert functions are taken up to trailing zeros. -/
  stripP : ∀ {m a}, P m a → P m (strip a)
  /-- Rule E: an algebra with `e` effective variables is in the class for `e` variables
  (Lemma 3.1(c); for `e = 0` the class is `{𝕜}`). -/
  eff    : ∀ {m a}, P m a → P (get a 1) a
  /-- Rule CI for the complete intersection of type `(d,…,d)` (Lemma 3.1(e)). -/
  ci     : ∀ {m a}, P m a → ∀ i, get a i ≤ get (ciHF (List.replicate m d)) i
  ciLen  : ∀ {m a}, P m a → (strip a).length ≤ (ciHF (List.replicate m d)).length
  /-- Rules M and G along the Hilbert function, zeros included, up to the socle degree of the
  `(d,…,d)` complete intersection (Lemma 3.3).  Version 1 asked this for every padding length;
  only this one is used. -/
  growth : ∀ {m a}, P m a → growthOK d (pad (strip a) (ciHF (List.replicate m d)).length) = true
  /-- Rules M, G, L2, CI, ML (Lemmas 3.1(e), 3.2, 3.3 and 3.5). -/
  loc    : ∀ {m a}, P m a → localOK m d (strip a) = true
  /-- Rules L and T: links of the algebra and of its truncations are in the class (Lemma 3.4).
  Required only when the stripped Hilbert function has at least two entries, as for `socle`;
  version 1 had no such guard. -/
  links  : ∀ {m a}, P m a → 2 ≤ (strip a).length →
    ∀ ap ∈ allLinks m d (strip a), strip ap ≠ [] → P m ap
  /-- Quotient by a socle element of positive top degree (Lemma 3.1(b)). -/
  socle  : ∀ {m a}, P m a → 2 ≤ (strip a).length → P m (decTop a)
  /-- The length is at most `d^m` (Lemma 3.1(e)). -/
  len    : ∀ {m a}, P m a → total a ≤ d ^ m

variable {d : Nat} {P : Nat → List Nat → Prop}

theorem get_take {a : List Nat} {i j : Nat} (h : j < i) : get (a.take i) j = get a j := by
  simp [get, List.getD_eq_getElem?_getD, h]

theorem growthAt_of_growthOK {a : List Nat} (h : growthOK d a = true) {i : Nat} (h1 : 1 ≤ i)
    (h2 : i + 1 < a.length) : growthAt d a i = true := by
  unfold growthOK at h
  have := List.all_eq_true.mp h i (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
  rcases this with (h3 | h3) | h3
  · omega
  · omega
  · exact h3

theorem ne_nil_of_P (F : Facts d P) {m : Nat} {a : List Nat} (h : P m a) : strip a ≠ [] :=
  strip_ne_nil_of_get (i := 0) (by rw [F.head h]; decide)

/-- Every algebra of the class passes `chk`, given the extra rule is valid. -/
theorem chk_of_P (F : Facts d P) {extra : Nat → List Nat → Bool}
    (hx : ∀ {m a}, P m a → get a 1 = m → extra m (strip a) = true) :
    ∀ (fuel : Nat) (full : Bool) (m : Nat) (a : List Nat), P m a → chk extra d fuel full m a = true := by
  intro fuel
  induction fuel with
  | zero => intros; simp [chk]
  | succ n ih =>
    intro full m a h
    have h0 : get (strip a) 0 = 1 := by rw [get_strip]; exact F.head h
    have hne := ne_nil_of_P F h
    have hv : get (strip a) 1 ≤ m := by rw [get_strip]; exact F.vars h
    have he : List.isEmpty (strip a) = false := by
      cases hs : strip a with
      | nil => exact absurd hs hne
      | cons _ _ => rfl
    simp only [chk, he, h0, bne_self_eq_false, Bool.false_eq_true, if_false]
    split
    · rfl
    · split
      · omega
      · split
        · rename_i hlt
          apply ih
          rw [get_strip]
          have := F.eff h
          exact F.stripP this
        · have hm : get (strip a) 1 = m := by omega
          have hloc := F.loc h
          have hext : extra m (strip a) = true := hx h (by rw [← get_strip]; exact hm)
          simp only [hloc, hext, Bool.true_and, Bool.or_eq_true, Bool.not_eq_true']
          cases full with
          | false => simp
          | true =>
            right
            apply List.all_eq_true.mpr
            intro ap hap
            by_cases hs : strip ap = []
            · exact chk_of_strip_nil _ _ _ _ _ _ hs
            · have pos := List.length_pos_iff.mpr hne
              have n1 : ¬ ((strip a).length == 1) = true := by assumption
              rw [beq_iff_eq] at n1
              exact ih false m ap (F.links h (by omega) ap hap hs)

/-- The padded Hilbert function of an algebra of the class lies in the enumeration. -/
theorem pad_mem_seqs (F : Facts d P) {m : Nat} {a : List Nat} (h : P m a) :
    pad (strip a) (ciHF (List.replicate m d)).length ∈ seqs d m (ciHF (List.replicate m d)) := by
  have hlen := F.ciLen h
  have hD : 1 ≤ (ciHF (List.replicate m d)).length := by
    have := List.length_pos_iff.mpr (ne_nil_of_P F h); omega
  apply mem_seqs d m _ _ hD (length_pad hlen)
  · rw [get_pad, get_strip]; exact F.head h
  · intro i h1 h2
    have hg := F.growth h
    simp only [okAt, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq]
    refine ⟨?_, ?_⟩
    · rw [get_pad, get_strip]
      unfold cap
      split
      · rename_i hi; subst hi
        exact Nat.le_min.mpr ⟨F.vars h, F.ci h 1⟩
      · exact F.ci h i
    · by_cases hi : i < 2
      · left; omega
      · right
        rw [get_take (by omega)]
        have hga := growthAt_of_growthOK hg (i := i - 1) (by omega) (by omega)
        simp only [growthAt, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hga
        have e : i - 1 + 1 = i := by omega
        rw [e] at hga
        refine ⟨hga.1, ?_⟩
        rcases hga.2 with (h3 | h3) | h3
        · left; left; omega
        · left; right; exact h3
        · right; exact h3

/-- Direct certificates: every candidate that passes `chk` satisfies the bound. -/
theorem bound_of_cert (F : Facts d P) {extra : Nat → List Nat → Bool}
    (hx : ∀ {m a}, P m a → get a 1 = m → extra m (strip a) = true) {m fuel : Nat}
    (cert : (seqs d m (ciHF (List.replicate m d))).all
      (fun a => !chk extra d (fuel+1) true m a || boundB m d a) = true)
    {a : List Nat} (h : P m a) : boundB m d a = true := by
  have hmem := pad_mem_seqs F h
  have hc := List.all_eq_true.mp cert _ hmem
  have hchk : chk extra d (fuel+1) true m (pad (strip a) (ciHF (List.replicate m d)).length) = true := by
    rw [← chk_strip, strip_pad, strip_strip]
    exact chk_of_P F hx _ _ _ _ (F.stripP h)
  rw [hchk] at hc
  simp only [Bool.not_true, Bool.false_or] at hc
  rw [boundB_pad, boundB_strip] at hc
  exact hc

end LS
