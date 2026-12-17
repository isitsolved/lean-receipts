import Distribution
import PairRule
open Finset
namespace H17Proof

/-- Merge two strictly ascending lists of `ℕ`, returning `none` if they share an element.
    Uses explicit fuel for structural recursion so kernel reduction (`decide +kernel`) unfolds it. -/
def mergeNodup : ℕ → List ℕ → List ℕ → Option (List ℕ)
  | 0, _, _ => none
  | _ + 1, [], ys => some ys
  | _ + 1, xs, [] => some xs
  | fuel + 1, x :: xs, y :: ys =>
    if x < y then
      match mergeNodup fuel xs (y :: ys) with
      | some zs => some (x :: zs)
      | none => none
    else if y < x then
      match mergeNodup fuel (x :: xs) ys with
      | some zs => some (y :: zs)
      | none => none
    else none

/-- Given a list `xs` of elements in `[0, 128)` sorted ascending and `r < 128`,
    produce `(xs.map (fun x => (x + r) % 128))` sorted ascending by splitting at `128 - r`. -/
def splitShift (r : ℕ) : List ℕ → List ℕ × List ℕ
  | [] => ([], [])
  | x :: xs =>
    let (hi, lo) := splitShift r xs
    if x + r < 128 then ((x + r) :: hi, lo)
    else (hi, (x + r - 128) :: lo)

def shiftSorted (r : ℕ) (xs : List ℕ) : List ℕ :=
  let (hi, lo) := splitShift r xs
  lo ++ hi

def stepSorted (r : ℕ) (xs : List ℕ) : Option (List ℕ) :=
  mergeNodup 129 xs (shiftSorted r xs)

lemma mergeNodup_spec : ∀ {fuel : ℕ} {xs ys zs : List ℕ},
    xs.Pairwise (· < ·) → ys.Pairwise (· < ·) →
    mergeNodup fuel xs ys = some zs →
    zs.Pairwise (· < ·) ∧ (∀ a, a ∈ zs ↔ a ∈ xs ∨ a ∈ ys) ∧ (∀ a ∈ xs, a ∉ ys)
  | 0, _, _, _, _, _, h => by simp [mergeNodup] at h
  | _ + 1, [], ys, zs, _, hys, h => by
    simp [mergeNodup] at h; subst h; exact ⟨hys, by simp, by simp⟩
  | _ + 1, x :: xs, [], zs, hxs, _, h => by
    simp [mergeNodup] at h; subst h; exact ⟨hxs, by simp, by simp⟩
  | fuel + 1, x :: xs, y :: ys, zs, hxs, hys, h => by
    have hxs' := List.pairwise_cons.mp hxs
    have hys' := List.pairwise_cons.mp hys
    unfold mergeNodup at h
    split at h
    · rename_i hlt
      cases hm : mergeNodup fuel xs (y :: ys) with
      | none => simp [hm] at h
      | some rest =>
        simp [hm] at h; subst h
        obtain ⟨hsort, hmem, hdisj⟩ := mergeNodup_spec hxs'.2 hys hm
        refine ⟨List.pairwise_cons.mpr ⟨fun a ha => ?_, hsort⟩, ?_, ?_⟩
        · rcases (hmem a).mp ha with hax | hay
          · exact hxs'.1 a hax
          · rcases List.mem_cons.mp hay with rfl | hay'
            · exact hlt
            · exact lt_trans hlt (hys'.1 a hay')
        · intro a; simp [hmem a, or_assoc]
        · intro a ha hay
          rcases List.mem_cons.mp ha with rfl | hax
          · rcases List.mem_cons.mp hay with hxy | hay'
            · omega
            · have := hys'.1 a hay'; omega
          · exact hdisj a hax hay
    · split at h
      · rename_i hge hlt
        cases hm : mergeNodup fuel (x :: xs) ys with
        | none => simp [hm] at h
        | some rest =>
          simp [hm] at h; subst h
          obtain ⟨hsort, hmem, hdisj⟩ := mergeNodup_spec hxs hys'.2 hm
          refine ⟨List.pairwise_cons.mpr ⟨fun a ha => ?_, hsort⟩, ?_, ?_⟩
          · rcases (hmem a).mp ha with hax | hay
            · rcases List.mem_cons.mp hax with rfl | hax'
              · exact hlt
              · exact lt_trans hlt (hxs'.1 a hax')
            · exact hys'.1 a hay
          · intro a
            constructor
            · intro ha
              rcases List.mem_cons.mp ha with rfl | ha'
              · exact Or.inr List.mem_cons_self
              · rcases (hmem a).mp ha' with hax | hay
                · exact Or.inl hax
                · exact Or.inr (List.mem_cons_of_mem _ hay)
            · rintro (hax | hay)
              · exact List.mem_cons_of_mem _ ((hmem a).mpr (Or.inl hax))
              · rcases List.mem_cons.mp hay with rfl | hay'
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ ((hmem a).mpr (Or.inr hay'))
          · intro a ha hay
            rcases List.mem_cons.mp hay with rfl | hay'
            · rcases List.mem_cons.mp ha with hxy | hax'
              · omega
              · have := hxs'.1 a hax'; omega
            · exact hdisj a ha hay'
      · simp at h

lemma splitShift_spec (r : ℕ) (hr : r < 128) : ∀ (xs : List ℕ),
    xs.Pairwise (· < ·) → (∀ x ∈ xs, x < 128) →
    let (hi, lo) := splitShift r xs
    hi.Pairwise (· < ·) ∧ lo.Pairwise (· < ·) ∧
    (∀ a ∈ hi, r ≤ a ∧ a < 128) ∧ (∀ a ∈ lo, a < r) ∧
    (∀ a, a ∈ lo ∨ a ∈ hi ↔ ∃ x ∈ xs, (x + r) % 128 = a)
  | [], _, _ => by simp [splitShift]
  | x :: xs, hsort, hlt => by
    have hs := List.pairwise_cons.mp hsort
    have hx : x < 128 := hlt x List.mem_cons_self
    have ih := splitShift_spec r hr xs hs.2 (fun y hy => hlt y (List.mem_cons_of_mem _ hy))
    rcases hp : splitShift r xs with ⟨hi, lo⟩
    rw [hp] at ih
    obtain ⟨hhi, hlo, bhi, blo, hmem⟩ := ih
    by_cases hxr : x + r < 128
    · simp only [splitShift, hp, hxr, ↓reduceIte]
      refine ⟨List.pairwise_cons.mpr ⟨fun a ha => ?_, hhi⟩, hlo, ?_, blo, ?_⟩
      · obtain ⟨y, hy, ey⟩ := (hmem a).mp (Or.inr ha)
        have hxy := hs.1 y hy
        have hy128 := hlt y (List.mem_cons_of_mem _ hy)
        have ha_ge := (bhi a ha).1
        omega
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | ha'
        · omega
        · exact bhi a ha'
      · intro a
        constructor
        · rintro (ha | ha)
          · obtain ⟨y, hy, ey⟩ := (hmem a).mp (Or.inl ha)
            exact ⟨y, List.mem_cons_of_mem _ hy, ey⟩
          · rcases List.mem_cons.mp ha with rfl | ha'
            · exact ⟨x, List.mem_cons_self, Nat.mod_eq_of_lt hxr⟩
            · obtain ⟨y, hy, ey⟩ := (hmem a).mp (Or.inr ha')
              exact ⟨y, List.mem_cons_of_mem _ hy, ey⟩
        · rintro ⟨y, hy, rfl⟩
          rcases List.mem_cons.mp hy with rfl | hy'
          · right; rw [Nat.mod_eq_of_lt hxr]; exact List.mem_cons_self
          · rcases (hmem _).mpr ⟨y, hy', rfl⟩ with h1 | h2
            · exact Or.inl h1
            · exact Or.inr (List.mem_cons_of_mem _ h2)
    · simp only [splitShift, hp, hxr, ↓reduceIte]
      refine ⟨hhi, List.pairwise_cons.mpr ⟨fun a ha => ?_, hlo⟩, bhi, ?_, ?_⟩
      · obtain ⟨y, hy, ey⟩ := (hmem a).mp (Or.inl ha)
        have hxy := hs.1 y hy
        have hy128 := hlt y (List.mem_cons_of_mem _ hy)
        have ha_lt := blo a ha
        omega
      · intro a ha
        rcases List.mem_cons.mp ha with heq | ha'
        · omega
        · exact blo a ha'
      · intro a
        constructor
        · rintro (ha | ha)
          · rcases List.mem_cons.mp ha with heq | ha'
            · exact ⟨x, List.mem_cons_self, by omega⟩
            · obtain ⟨y, hy, ey⟩ := (hmem a).mp (Or.inl ha')
              exact ⟨y, List.mem_cons_of_mem _ hy, ey⟩
          · obtain ⟨y, hy, ey⟩ := (hmem a).mp (Or.inr ha)
            exact ⟨y, List.mem_cons_of_mem _ hy, ey⟩
        · rintro ⟨y, hy, rfl⟩
          rcases List.mem_cons.mp hy with hyx | hy'
          · subst hyx
            left
            have e : (y + r) % 128 = y + r - 128 := by omega
            rw [e]; exact List.mem_cons_self
          · rcases (hmem _).mpr ⟨y, hy', rfl⟩ with h1 | h2
            · exact Or.inl (List.mem_cons_of_mem _ h1)
            · exact Or.inr h2

lemma shiftSorted_spec {r : ℕ} (hr : r < 128) {xs : List ℕ}
    (hsort : xs.Pairwise (· < ·)) (hlt : ∀ x ∈ xs, x < 128) :
    (shiftSorted r xs).Pairwise (· < ·) ∧
    (∀ a ∈ shiftSorted r xs, a < 128) ∧
    (∀ a, a ∈ shiftSorted r xs ↔ ∃ x ∈ xs, (x + r) % 128 = a) := by
  have h := splitShift_spec r hr xs hsort hlt
  unfold shiftSorted
  rcases hp : splitShift r xs with ⟨hi, lo⟩
  rw [hp] at h
  obtain ⟨hhi, hlo, bhi, blo, hmem⟩ := h
  refine ⟨List.pairwise_append.mpr ⟨hlo, hhi, fun a ha b hb => lt_of_lt_of_le (blo a ha) (bhi b hb).1⟩,
    fun a ha => ?_, fun a => by simpa [List.mem_append] using hmem a⟩
  rcases List.mem_append.mp ha with h1 | h2
  · exact lt_trans (blo a h1) hr
  · exact (bhi a h2).2

lemma stepSorted_spec {r : ℕ} (hr : r < 128) {xs zs : List ℕ}
    (hsort : xs.Pairwise (· < ·)) (hlt : ∀ x ∈ xs, x < 128)
    (hstep : stepSorted r xs = some zs) :
    zs.Pairwise (· < ·) ∧ (∀ a ∈ zs, a < 128) ∧
    (∀ a, a ∈ zs ↔ a ∈ xs ∨ ∃ x ∈ xs, (x + r) % 128 = a) ∧
    (∀ x ∈ xs, (x + r) % 128 ∉ xs) := by
  obtain ⟨hs, hb, hm⟩ := shiftSorted_spec hr hsort hlt
  obtain ⟨hzs, hzm, hdisj⟩ := mergeNodup_spec hsort hs hstep
  refine ⟨hzs, fun a ha => ?_, fun a => by rw [hzm a, hm a], fun x hx hx2 => ?_⟩
  · rcases (hzm a).mp ha with h1 | h2
    · exact hlt a h1
    · exact hb a h2
  · exact hdisj _ hx2 ((hm _).mpr ⟨x, hx, rfl⟩)

/-- Run `stepSorted` sequentially for a list of residues. -/
def runSteps : List ℕ → List ℕ → Option (List ℕ)
  | [], xs => some xs
  | r :: rs, xs =>
    match stepSorted r xs with
    | some ys => runSteps rs ys
    | none => none

def dotList : List ℤ → List ℕ → ℤ
  | c :: cs, r :: rs => c * (r : ℤ) + dotList cs rs
  | _, _ => 0

theorem runSteps_sound : ∀ (rs : List ℕ) (xs ys : List ℕ),
    (∀ r ∈ rs, r < 128) →
    xs.Pairwise (· < ·) → (∀ a ∈ xs, a < 128) →
    runSteps rs xs = some ys →
    ∀ (a b : ℕ), a ∈ xs → b ∈ xs →
    ∀ (cs : List ℤ), cs.length = rs.length → (∀ c ∈ cs, -1 ≤ c ∧ c ≤ 1) →
    ((a : ℤ) - (b : ℤ) + dotList cs rs) % 128 = 0 →
    a = b ∧ ∀ c ∈ cs, c = 0
  | [], xs, ys, _, _, hlt, _, a, b, ha, hb, cs, hlen, _, heq => by
    have hcs : cs = [] := List.length_eq_zero_iff.mp hlen
    subst hcs
    simp only [dotList, add_zero] at heq
    have ha' := hlt a ha
    have hb' := hlt b hb
    exact ⟨by omega, by simp⟩
  | r :: rs, xs, ys, hrl, hsort, hlt, hrun, a, b, ha, hb, cs, hlen, hbd, heq => by
    cases cs with
    | nil => simp at hlen
    | cons c cs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [runSteps] at hrun
      cases hs : stepSorted r xs with
      | none => simp [hs] at hrun
      | some xs' =>
        simp [hs] at hrun
        have hr : r < 128 := hrl r List.mem_cons_self
        obtain ⟨hsort', hlt', hmem', hdisj'⟩ := stepSorted_spec hr hsort hlt hs
        have ih := runSteps_sound rs xs' ys
          (fun x hx => hrl x (List.mem_cons_of_mem _ hx)) hsort' hlt' hrun
        have hc := hbd c List.mem_cons_self
        have hcs := fun x hx => hbd x (List.mem_cons_of_mem _ hx)
        simp only [dotList] at heq
        have hc_cases : c = -1 ∨ c = 0 ∨ c = 1 := by omega
        rcases hc_cases with rfl | rfl | rfl
        · -- c = -1: (a - (b + r) + dot) % 128 = 0
          have hb' : (b + r) % 128 ∈ xs' := (hmem' _).mpr (Or.inr ⟨b, hb, rfl⟩)
          have ha' : a ∈ xs' := (hmem' _).mpr (Or.inl ha)
          have heq' : ((a : ℤ) - (((b + r) % 128 : ℕ) : ℤ) + dotList cs rs) % 128 = 0 := by
            have : ((((b + r) % 128 : ℕ) : ℤ)) = ((b : ℤ) + (r : ℤ)) % 128 := by push_cast; rfl
            omega
          obtain ⟨eab, _⟩ := ih a ((b + r) % 128) ha' hb' cs hlen hcs heq'
          exact (hdisj' b hb (eab ▸ ha)).elim
        · -- c = 0
          have ha' : a ∈ xs' := (hmem' _).mpr (Or.inl ha)
          have hb' : b ∈ xs' := (hmem' _).mpr (Or.inl hb)
          have heq' : ((a : ℤ) - (b : ℤ) + dotList cs rs) % 128 = 0 := by omega
          obtain ⟨eab, hcz⟩ := ih a b ha' hb' cs hlen hcs heq'
          refine ⟨eab, fun x hx => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx'
          · rfl
          · exact hcz x hx'
        · -- c = 1: ((a + r) - b + dot) % 128 = 0
          have ha' : (a + r) % 128 ∈ xs' := (hmem' _).mpr (Or.inr ⟨a, ha, rfl⟩)
          have hb' : b ∈ xs' := (hmem' _).mpr (Or.inl hb)
          have heq' : ((((a + r) % 128 : ℕ) : ℤ) - (b : ℤ) + dotList cs rs) % 128 = 0 := by
            have : ((((a + r) % 128 : ℕ) : ℤ)) = ((a : ℤ) + (r : ℤ)) % 128 := by push_cast; rfl
            omega
          obtain ⟨eab, _⟩ := ih ((a + r) % 128) b ha' hb' cs hlen hcs heq'
          exact (hdisj' a ha (eab ▸ hb)).elim

/-- Fast pure-6 checker using sorted merges. -/
def fastPure6 (a b c d e f : Class) : Bool :=
  (runSteps [2*a.val+1, 2*b.val+1, 2*c.val+1, 2*d.val+1, 2*e.val+1, 2*f.val+1] [0]).isSome

/-- Fast pair (2+1+1+1+1) checker for arbitrary anchor `x` and 4 singletons `y z w v`. -/
def fastPair (x y z w v : Class) : Bool :=
  let r := 2 * x.val + 1
  (runSteps [2*y.val+1, 2*z.val+1, 2*w.val+1, 2*v.val+1] [0, r, 2*r]).isSome

theorem fastPure6_sound (a b c d e f : Class) (ok : fastPure6 a b c d e f = true) :
    Sufficient (asInt ![2*a.val+1, 2*b.val+1, 2*c.val+1, 2*d.val+1, 2*e.val+1, 2*f.val+1])
      (fun _ => 0) := by
  unfold fastPure6 at ok
  cases hr : runSteps [2*a.val+1, 2*b.val+1, 2*c.val+1, 2*d.val+1, 2*e.val+1, 2*f.val+1] [0] with
  | none => simp [hr] at ok
  | some ys =>
    apply useNat (L := [])
    · intro v hv nz he
      have hlt : ∀ r ∈ [2*a.val+1, 2*b.val+1, 2*c.val+1, 2*d.val+1, 2*e.val+1, 2*f.val+1], r < 128 := by
        intro r hrm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrm
        rcases hrm with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      have hdot : dotList [v 0, v 1, v 2, v 3, v 4, v 5]
          [2*a.val+1, 2*b.val+1, 2*c.val+1, 2*d.val+1, 2*e.val+1, 2*f.val+1] =
          ∑ i, v i * asInt ![2*a.val+1, 2*b.val+1, 2*c.val+1, 2*d.val+1, 2*e.val+1, 2*f.val+1] i := by
        simp [dotList, asInt, Fin.sum_univ_succ, add_assoc]
      have hbd : ∀ c ∈ [v 0, v 1, v 2, v 3, v 4, v 5], -1 ≤ c ∧ c ≤ 1 := by
        intro c hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hv _
      obtain ⟨_, hzero⟩ := runSteps_sound _ [0] ys hlt (by simp) (by simp) hr 0 0
        List.mem_cons_self List.mem_cons_self [v 0, v 1, v 2, v 3, v 4, v 5] rfl hbd
        (by rw [hdot]; simpa using he)
      obtain ⟨i, hi⟩ := nz
      exact (hi (by fin_cases i <;> exact hzero _ (by simp))).elim
    · exact List.nodup_nil
    · simp
    · decide +kernel

theorem fastPair_sound (x y z w v : Class) (ok : fastPair x y z w v = true) :
    Sufficient (asInt ![2*x.val+1, 2*x.val+1, 2*y.val+1, 2*z.val+1, 2*w.val+1, 2*v.val+1])
      ![1, 0, 0, 0, 0, 0] := by
  unfold fastPair at ok
  set r := 2 * x.val + 1
  cases hr : runSteps [2*y.val+1, 2*z.val+1, 2*w.val+1, 2*v.val+1] [0, r, 2*r] with
  | none => simp [hr] at ok
  | some ys =>
    have hsort : ([0, r, 2*r] : List ℕ).Pairwise (· < ·) := by simp [r]
    have hlt0 : ∀ a ∈ ([0, r, 2*r] : List ℕ), a < 128 := by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> omega
    have hrl : ∀ t ∈ [2*y.val+1, 2*z.val+1, 2*w.val+1, 2*v.val+1], t < 128 := by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl <;> omega
    apply pairRule (2*x.val+1) (2*y.val+1) (2*z.val+1) (2*w.val+1) (2*v.val+1)
    unfold pass21111
    simp only [List.all_eq_true, Bool.or_eq_true, bne_iff_ne, Bool.and_eq_true, beq_iff_eq]
    intro k hk a ha b hb c hc d hd
    have hk' := List.mem_range.mp hk
    have ha' : a ≤ 2 := by simp [digits] at ha; omega
    have hb' : b ≤ 2 := by simp [digits] at hb; omega
    have hc' : c ≤ 2 := by simp [digits] at hc; omega
    have hd' : d ≤ 2 := by simp [digits] at hd; omega
    by_cases he : (k * r + a * (2*y.val+1) + b * (2*z.val+1) + c * (2*w.val+1) + d * (2*v.val+1)) % 128 =
        (2 * r + (2*y.val+1) + (2*z.val+1) + (2*w.val+1) + (2*v.val+1)) % 128
    · right
      let k1 : ℕ := if k ≥ 2 then k - 2 else 0
      let k2 : ℕ := if k ≥ 2 then 0 else 2 - k
      have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
      have hk1 : k1 * r ∈ ([0, r, 2*r] : List ℕ) := by
        rcases hk_cases with rfl|rfl|rfl|rfl|rfl <;> simp [k1]
      have hk2 : k2 * r ∈ ([0, r, 2*r] : List ℕ) := by
        rcases hk_cases with rfl|rfl|rfl|rfl|rfl <;> simp [k2]
      have hdiff : ((k1 * r : ℕ) : ℤ) - ((k2 * r : ℕ) : ℤ) = ((k : ℤ) - 2) * (r : ℤ) := by
        rcases hk_cases with rfl|rfl|rfl|rfl|rfl <;> simp [k1, k2]
      let cs : List ℤ := [(a : ℤ) - 1, (b : ℤ) - 1, (c : ℤ) - 1, (d : ℤ) - 1]
      have hbd : ∀ t ∈ cs, -1 ≤ t ∧ t ≤ 1 := by
        intro t ht
        simp only [cs, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl <;> omega
      have heq' : (((k1 * r : ℕ) : ℤ) - ((k2 * r : ℕ) : ℤ) +
          dotList cs [2*y.val+1, 2*z.val+1, 2*w.val+1, 2*v.val+1]) % 128 = 0 := by
        rw [hdiff]
        simp only [cs, dotList, add_zero]
        have hcast : ((k * r + a * (2*y.val+1) + b * (2*z.val+1) + c * (2*w.val+1) + d * (2*v.val+1) : ℕ) : ℤ) % 128 =
            ((2 * r + (2*y.val+1) + (2*z.val+1) + (2*w.val+1) + (2*v.val+1) : ℕ) : ℤ) % 128 := by
          exact_mod_cast he
        push_cast at hcast ⊢
        have hlin : ((k : ℤ) - 2) * r + (((a : ℤ) - 1) * (2*y.val+1) + (((b : ℤ) - 1) * (2*z.val+1) +
            (((c : ℤ) - 1) * (2*w.val+1) + ((d : ℤ) - 1) * (2*v.val+1)))) =
            ((k : ℤ) * r + a * (2*y.val+1) + b * (2*z.val+1) + c * (2*w.val+1) + d * (2*v.val+1)) -
            (2 * r + (2*y.val+1) + (2*z.val+1) + (2*w.val+1) + (2*v.val+1)) := by ring
        rw [hlin]
        omega
      obtain ⟨ek, hz⟩ := runSteps_sound _ [0, r, 2*r] ys hrl hsort hlt0 hr (k1 * r) (k2 * r) hk1 hk2 cs rfl hbd heq'
      have ha0 : (a : ℤ) - 1 = 0 := hz _ (by simp [cs])
      have hb0 : (b : ℤ) - 1 = 0 := hz _ (by simp [cs])
      have hc0 : (c : ℤ) - 1 = 0 := hz _ (by simp [cs])
      have hd0 : (d : ℤ) - 1 = 0 := hz _ (by simp [cs])
      have hk0 : k = 2 := by
        have h12 : k1 = k2 := by
          have hrpos : 0 < r := by omega
          exact Nat.eq_of_mul_eq_mul_right hrpos ek
        dsimp [k1, k2] at h12
        split at h12 <;> omega
      exact ⟨⟨⟨⟨hk0, by omega⟩, by omega⟩, by omega⟩, by omega⟩
    · exact Or.inl he

lemma applyPure6 {A : Finset ℕ} {u : ℤ} {a b c d e f : Class}
    (ha : 0 < multiplicity A u a) (hb : 0 < multiplicity A u b)
    (hc : 0 < multiplicity A u c) (hd : 0 < multiplicity A u d)
    (he : 0 < multiplicity A u e) (hf : 0 < multiplicity A u f)
    (ok : fastPure6 a b c d e f = true) : Goal A := by
  apply fastPure6_sound a b c d e f ok A u
  intro i
  fin_cases i
  · exact ha
  · exact hb
  · exact hc
  · exact hd
  · exact he
  · exact hf

lemma applyPair {A : Finset ℕ} {u : ℤ} {x y z w v : Class}
    (hx : 2 ≤ multiplicity A u x) (hy : 0 < multiplicity A u y)
    (hz : 0 < multiplicity A u z) (hw : 0 < multiplicity A u w)
    (hv : 0 < multiplicity A u v)
    (ok : fastPair x y z w v = true) : Goal A := by
  apply fastPair_sound x y z w v ok A u
  intro i
  fin_cases i
  · exact hx
  · change 0 < multiplicity A u x; omega
  · exact hy
  · exact hz
  · exact hw
  · exact hv

#print axioms fastPure6_sound
#print axioms fastPair_sound
end H17Proof
