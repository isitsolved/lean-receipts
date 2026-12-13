import Std

/-!
# A deterministic weak maximal inequality on the integer plane

Each center comes with a square witnessing a large average for the same nonnegative
integer-valued function. The number of distinct centers admits a weak-type bound
with constant four. This is a packing argument, without any probability hypotheses.
-/

namespace CapSquare101

abbrev Site := Int × Int

private def row (c : Site) (r i : Nat) : List Site :=
  (List.range (2*r+1)).map fun (j : Nat) => (c.1 - r + i, c.2 - r + j)

/-- Integer lattice points in the centered closed square of radius `r`. -/
def square (c : Site) (r : Nat) : List Site :=
  (List.range (2*r+1)).flatMap (row c r)

theorem mem_square (z c : Site) (r : Nat) :
    z ∈ square c r ↔
      c.1 - r ≤ z.1 ∧ z.1 ≤ c.1 + r ∧ c.2 - r ≤ z.2 ∧ z.2 ≤ c.2 + r := by
  unfold square row
  simp only [List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, j, hj, e⟩
    have hx := congrArg Prod.fst e
    have hy := congrArg Prod.snd e
    simp only at hx hy
    omega
  · intro h
    refine ⟨(z.1 - c.1 + r).toNat, by omega, (z.2 - c.2 + r).toNat, by omega, ?_⟩
    exact Prod.ext (by simp only; omega) (by simp only; omega)

theorem square_card (c : Site) (r : Nat) :
    (square c r).length = (2*r+1) * (2*r+1) := by
  simp only [square, List.length_flatMap, row, List.length_map, List.length_range,
    List.map_const', List.sum_replicate_nat]

private theorem rows_nodup (c : Site) (r : Nat) (L : List Nat) (h : L.Nodup) :
    (L.flatMap (row c r)).Nodup := by
  induction L with
  | nil => simp
  | cons i L ih =>
    have hi := List.nodup_cons.mp h
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨?_, ih hi.2, ?_⟩
    · unfold row
      rw [List.nodup_iff_pairwise_ne]
      refine List.Pairwise.map _ ?_ (List.nodup_iff_pairwise_ne.mp List.nodup_range)
      intro a b hab e
      have he := congrArg Prod.snd e
      simp only at he
      omega
    · intro a ha b hb hab
      obtain ⟨k, hk, hb'⟩ := List.mem_flatMap.mp hb
      obtain ⟨u, _, hu⟩ := List.mem_map.mp ha
      obtain ⟨v, _, hv⟩ := List.mem_map.mp hb'
      have e := congrArg Prod.fst (hu.trans (hab.trans hv.symm))
      simp only at e
      have eq : k = i := by omega
      exact hi.1 (eq ▸ hk)

theorem square_nodup (c : Site) (r : Nat) : (square c r).Nodup :=
  rows_nodup c r _ List.nodup_range

theorem center_mem (x : Site) (r : Nat) : x ∈ square x r := by
  rw [mem_square]; omega

private theorem double_card (c : Site) (r : Nat) :
    (square c (2*r)).length ≤ 4 * (square c r).length := by
  rw [square_card, square_card]
  have h : 2*(2*r)+1 ≤ 2*(2*r+1) := by omega
  refine Nat.le_trans (Nat.mul_le_mul h h) (Nat.le_of_eq ?_)
  have e : (4:Nat) = 2*2 := rfl
  rw [e]; ac_rfl

private theorem hit {a b z : Site} {r t : Nat} (ht : t ≤ r)
    (ha : z ∈ square a r) (hb : z ∈ square b t) : b ∈ square a (2*r) := by
  rw [mem_square] at ha hb ⊢
  omega

private theorem sum_erase (w : Site → Nat) (A : List Site) (x : Site) (hx : x ∈ A) :
    (A.map w).sum = w x + ((A.erase x).map w).sum := by
  induction A with
  | nil => simp at hx
  | cons y A ih =>
    by_cases he : y = x
    · subst y; simp
    · rw [List.erase_cons_tail (by simpa using he)]
      have ht : x ∈ A := (List.mem_cons.mp hx).resolve_left (Ne.symm he)
      simp only [List.map_cons, List.sum_cons]
      rw [ih ht]; omega

private theorem sum_le (w : Site → Nat) {A B : List Site} (ha : A.Nodup) (hs : A ⊆ B) :
    (A.map w).sum ≤ (B.map w).sum := by
  induction A generalizing B with
  | nil => simp
  | cons x A ih =>
    obtain ⟨hx, hn⟩ := List.nodup_cons.mp ha
    have hst : A ⊆ B.erase x := by
      intro y hy
      have hne : y ≠ x := by intro h; exact hx (h ▸ hy)
      exact (List.mem_erase_of_ne hne).mpr (hs (List.mem_cons.mpr (Or.inr hy)))
    rw [List.map_cons, List.sum_cons, sum_erase w B x (hs List.mem_cons_self)]
    exact Nat.add_le_add_left (ih hn hst) _

private theorem split_length (L : List Site) (p : Site → Bool) :
    L.length = (L.filter p).length + (L.filter fun x => !(p x)).length := by
  induction L with
  | nil => simp
  | cons x L ih =>
    cases hx : p x <;> simp [hx] <;> omega

private theorem split_sum (w : Site → Nat) (L : List Site) (p : Site → Bool) :
    (L.map w).sum = ((L.filter p).map w).sum +
      ((L.filter fun x => !(p x)).map w).sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    cases hx : p x <;> simp [hx] <;> omega

private theorem largest (r : Site → Nat) (L : List Site) (h : L ≠ []) :
    ∃ c ∈ L, ∀ x ∈ L, r x ≤ r c := by
  induction L with
  | nil => contradiction
  | cons x L ih =>
    by_cases he : L = []
    · subst L; exact ⟨x, by simp, by simp⟩
    obtain ⟨c, hc, hh⟩ := ih he
    by_cases hxc : r x ≤ r c
    · exact ⟨c, List.mem_cons.mpr (.inr hc), List.forall_mem_cons.mpr ⟨hxc, hh⟩⟩
    · exact ⟨x, List.mem_cons_self, List.forall_mem_cons.mpr ⟨Nat.le_refl _,
        fun y hy => Nat.le_trans (hh y hy) (by omega)⟩⟩

/-- Count distinct centers with a square of average at least `p/q`, for `q > 0`.
The ambient list may contain extra points or repetitions. -/
theorem weak_max (w r : Site → Nat) (p q : Nat) (centers ambient : List Site)
    (hn : centers.Nodup)
    (hs : ∀ x ∈ centers, square x (r x) ⊆ ambient)
    (hw : ∀ x ∈ centers, p * (square x (r x)).length ≤
        q * ((square x (r x)).map w).sum) :
    p * centers.length ≤ 4 * (q * (ambient.map w).sum) := by
  suffices h : ∀ n : Nat, ∀ C W : List Site, C.length ≤ n → C.Nodup →
      (∀ x ∈ C, square x (r x) ⊆ W) →
      (∀ x ∈ C, p * (square x (r x)).length ≤ q * ((square x (r x)).map w).sum) →
      p * C.length ≤ 4 * (q * (W.map w).sum) from
    h centers.length centers ambient (Nat.le_refl _) hn hs hw
  intro n
  induction n with
  | zero =>
    intro C W hn' _ _ _
    rw [List.eq_nil_of_length_eq_zero (by omega : C.length = 0)]
    simp
  | succ n ih =>
    intro C W hlen hnod hsub havg
    by_cases hnil : C = []
    · rw [hnil]; simp
    obtain ⟨c, hc, hmax⟩ := largest r C hnil
    let near : Site → Bool := fun x => decide (x ∈ square c (2*r c))
    let inner : Site → Bool := fun z => decide (z ∈ square c (r c))
    let far : Site → Bool := fun x => !(near x)
    let outer : Site → Bool := fun z => !(inner z)
    have hcenter : c ∈ C.filter near :=
      List.mem_filter.mpr ⟨hc, decide_eq_true (center_mem c _)⟩
    have heq : C.length = (C.filter near).length + (C.filter far).length :=
      split_length C near
    have hsmall : (C.filter far).length ≤ n := by
      have hp := List.length_pos_of_mem hcenter
      omega
    have hfar : ∀ x ∈ C.filter far, square x (r x) ⊆ W.filter outer := by
      intro x hx z hz
      obtain ⟨hxc, hxout⟩ := List.mem_filter.mp hx
      apply List.mem_filter.mpr
      refine ⟨hsub x hxc hz, ?_⟩
      have hnot : x ∉ square c (2*r c) := by simpa [far, near] using hxout
      have hznot : z ∉ square c (r c) := fun he => hnot (hit (hmax x hxc) he hz)
      simp [outer, inner, hznot]
    have hrest := ih (C.filter far) (W.filter outer) hsmall
      (List.filter_sublist.nodup hnod) hfar
      (fun x hx => havg x (List.mem_filter.mp hx).1)
    have hnear : (C.filter near).length ≤ 4 * (square c (r c)).length := by
      have hss : C.filter near ⊆ square c (2*r c) := by
        intro x hx
        exact of_decide_eq_true (List.mem_filter.mp hx).2
      exact Nat.le_trans ((List.filter_sublist.nodup hnod).length_le_of_subset hss)
        (double_card c (r c))
    have hins : square c (r c) ⊆ W.filter inner := by
      intro z hz
      exact List.mem_filter.mpr ⟨hsub c hc hz, decide_eq_true hz⟩
    have hfirst : p * (C.filter near).length ≤
        4 * (q * ((W.filter inner).map w).sum) := by
      apply Nat.le_trans (Nat.mul_le_mul_left p hnear)
      rw [Nat.mul_left_comm]
      exact Nat.mul_le_mul_left _ (Nat.le_trans (havg c hc)
        (Nat.mul_le_mul_left _ (sum_le w (square_nodup _ _) hins)))
    have he : (W.map w).sum =
        ((W.filter inner).map w).sum + ((W.filter outer).map w).sum :=
      split_sum w W inner
    rw [heq, Nat.mul_add, he, Nat.mul_add q, Nat.mul_add 4]
    exact Nat.add_le_add hfirst hrest

/-- Test every radius up to `M` for a witness to the rational average threshold. -/
def hits (w : Site → Nat) (p q M : Nat) (x : Site) : Bool :=
  (List.range (M+1)).any fun r =>
    decide (p * ((2*r+1) * (2*r+1)) ≤ q * ((square x r).map w).sum)

theorem hits_iff (w : Site → Nat) (p q M : Nat) (x : Site) :
    hits w p q M x = true ↔ ∃ r ≤ M,
      p * ((2*r+1) * (2*r+1)) ≤ q * ((square x r).map w).sum := by
  simp [hits, Nat.lt_succ_iff]

/-- Finite centered-square maximal bound, with no chosen radius among the inputs. -/
theorem centered_weak_max (w : Site → Nat) (p q L M : Nat) (o : Site) :
    p * ((square o L).filter (hits w p q M)).length ≤
      4 * (q * ((square o (L+M)).map w).sum) := by
  let C := (square o L).filter (hits w p q M)
  have h : ∀ x : Site, ∃ r : Nat, x ∈ C →
      r ≤ M ∧ p * (square x r).length ≤ q * ((square x r).map w).sum := by
    intro x
    by_cases hx : x ∈ C
    · obtain ⟨r, hr, hwr⟩ := (hits_iff w p q M x).mp (List.mem_filter.mp hx).2
      exact ⟨r, fun _ => ⟨hr, by rw [square_card]; exact hwr⟩⟩
    · exact ⟨0, fun hm => False.elim (hx hm)⟩
  let r : Site → Nat := fun x => Classical.choose (h x)
  have hr (x : Site) (hx : x ∈ C) :
      r x ≤ M ∧ p * (square x (r x)).length ≤ q * ((square x (r x)).map w).sum :=
    Classical.choose_spec (h x) hx
  refine weak_max w r p q C (square o (L+M))
    (List.filter_sublist.nodup (square_nodup o L)) ?_ (fun x hx => (hr x hx).2)
  intro x hx z hz
  have hmem : x ∈ square o L := (List.mem_filter.mp hx).1
  have hle := (hr x hx).1
  rw [mem_square] at hmem hz ⊢
  omega

end CapSquare101

#print axioms CapSquare101.mem_square
#print axioms CapSquare101.square_card
#print axioms CapSquare101.square_nodup
#print axioms CapSquare101.weak_max
#print axioms CapSquare101.hits_iff
#print axioms CapSquare101.centered_weak_max
