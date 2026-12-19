import Std
set_option autoImplicit false

/- Half-open intervals. C a b means [a,b) is a witness.
   A grid instance uses all its inclusion-minimal spanning subwords. -/
namespace Longest
abbrev Family := Nat → Nat → Prop
def Hit (C : Family) (i j : Nat) : Prop :=
  ∃ a b, i ≤ a ∧ a < b ∧ b ≤ j ∧ C a b
def Cut (C : Family) (t : Nat) : Prop :=
  ∃ a b, a < t ∧ t < b ∧ C a b
def Start (C : Family) (i m : Nat) : Prop :=
  Hit C i (i+1+m) ∧ ¬ Hit C (i+1) (i+1+m)
def Long (C : Family) (i r : Nat) : Prop :=
  ∃ b, i+1+r < b ∧ C i b

theorem sub (C : Family) {i j u v : Nat} (a : i ≤ u) (b : v ≤ j)
    (huv : Hit C u v) : Hit C i j := by
  obtain ⟨l,r,hl,hlr,hr,h⟩ := huv
  exact ⟨l,r,by omega,hlr,by omega,h⟩

theorem atLeft (C : Family) {i m : Nat} (s : Start C i m) :
    ∃ b, i < b ∧ b ≤ i+1+m ∧ C i b := by
  obtain ⟨⟨a,b,ha,hab,hb,h⟩,no⟩ := s
  have : a = i := by
    apply Classical.byContradiction; intro hn
    exact no ⟨a,b,by omega,hab,hb,h⟩
  subst a
  exact ⟨b,hab,hb,h⟩

-- A failed window exists iff the first fails or a Start occurs.
theorem scan (C : Family) (m n : Nat) :
    (∃ i, i ≤ n ∧ ¬ Hit C i (i+m)) ↔
    ¬ Hit C 0 m ∨ ∃ i, i < n ∧ Start C i m := by
  constructor
  · intro h
    induction n with
    | zero =>
      obtain ⟨i,hi,hf⟩ := h
      have : i = 0 := by omega
      subst i
      exact Or.inl (by simpa using hf)
    | succ n ih =>
      by_cases prev : ∃ i, i ≤ n ∧ ¬ Hit C i (i+m)
      · rcases ih prev with hf | ⟨i,hi,hs⟩
        · exact Or.inl hf
        · exact Or.inr ⟨i,by omega,hs⟩
      obtain ⟨i,hi,hf⟩ := h
      have : i = n+1 := by
        apply Classical.byContradiction; intro hn
        exact prev ⟨i,by omega,hf⟩
      subst i
      have hh : Hit C n (n+m) := by
        apply Classical.byContradiction; intro hn
        exact prev ⟨n,by omega,hn⟩
      exact Or.inr ⟨n,by omega,sub C (by omega) (by omega) hh,hf⟩
  · rintro (hf | ⟨i,hi,_,hf⟩)
    · exact ⟨0,by omega,by simpa using hf⟩
    · exact ⟨i+1,by omega,hf⟩

-- Extension-hazard factorization except for a long witness or a crossing.
theorem splitUpper (C : Family) {i r m : Nat} (hr : r ≤ m)
    (s : Start C i m) : (Start C i r ∧ ¬ Hit C (i+1+r) (i+1+m)) ∨ Long C i r := by
  obtain ⟨b,hb,hbm,hw⟩ := atLeft C s
  by_cases e : b ≤ i+1+r
  · exact Or.inl ⟨⟨⟨i,b,by omega,hb,e,hw⟩,
      fun h => s.2 (sub C (by omega) (by omega) h)⟩,
      fun h => s.2 (sub C (by omega) (by omega) h)⟩
  exact Or.inr ⟨b,by omega,hw⟩

theorem splitLower (C : Family) {i r m : Nat} (hr : r ≤ m)
    (s : Start C i r) (tail : ¬ Hit C (i+1+r) (i+1+m)) :
    Start C i m ∨ Cut C (i+1+r) := by
  by_cases f : Hit C (i+1) (i+1+m)
  · obtain ⟨a,b,ha,hab,hb,hw⟩ := f
    have la : a < i+1+r := by
      apply Classical.byContradiction; intro hn
      exact tail ⟨a,b,by omega,hab,hb,hw⟩
    have rb : i+1+r < b := by
      apply Classical.byContradiction; intro hn
      exact s.2 ⟨a,b,ha,hab,by omega,hw⟩
    exact Or.inr ⟨a,b,la,rb,hw⟩
  exact Or.inl ⟨sub C (by omega) (by omega) s.1, f⟩

theorem nearPair (C : Family) {i k m : Nat} (hk : 0 < k) (hm : k ≤ m)
    (s : Start C i m) (t : Start C (i+k) m) : Long C (i+k) (m-k) := by
  obtain ⟨b,hb,_,hw⟩ := atLeft C t
  refine ⟨b,?_,hw⟩
  apply Classical.byContradiction; intro hn
  exact s.2 ⟨i+k,b,by omega,hb,by omega,hw⟩

theorem farPair (C : Family) {i k r m : Nat} (hk : r < k) (hm : k ≤ m)
    (s : Start C i m) (t : Start C (i+k) m) :
    Long C i r ∨ (Start C i r ∧ ¬ Hit C (i+1+r) (i+k) ∧ Start C (i+k) m) := by
  rcases splitUpper C (show r ≤ m by omega) s with ⟨a,b⟩ | l
  · exact Or.inr ⟨a,fun h => b (sub C (by omega) (by omega) h),t⟩
  exact Or.inl l

-- Two disjoint witnesses force a second hit after the first completion.
theorem twoHits (C : Family) {i j a b c d t : Nat}
    (hi : i ≤ a) (hab : a < b) (hbc : b ≤ c) (hcd : c < d) (hj : d ≤ j)
    (h : C a b) (g : C c d) (first : ∀ u, Hit C i u → t ≤ u) :
    Hit C t j := by
  have ht := first b ⟨a,b,hi,hab,by omega,h⟩
  exact ⟨c,d,by omega,hcd,hj,g⟩

-- In a block with no disjoint pair, a witness with least right endpoint
-- supplies a common letter to every witness in that block.
theorem commonLetter (C : Family) {b : Nat}
    (least : ∀ a d, C a d → b ≤ d)
    (meet : ∀ a d, C a d → a < b) :
    ∀ a d, C a d → a ≤ b-1 ∧ b-1 < d := by
  intro a d h
  have l := least a d h
  have r := meet a d h
  omega

-- Rounding to the full blocks contained in a window loses < 2B letters.
theorem blockRounding {i j B l r : Nat} (_pos : 0 < B) (h : i ≤ j)
    (left : i ≤ l) (cl : l < i+B) (right : r ≤ j) (cr : j < r+B) :
    r-l ≤ j-i ∧ j-i < r-l + 2*B := by omega

-- Algebra for products of no-event probabilities, in rational arithmetic.
-- u=probability of no earlier start, v=probability of no distant earlier
-- start, w=probability of a new start and no earlier one.
theorem oneStep (u v w p a b : Rat) (p0 : 0 ≤ p) (hu : u ≤ v)
    (hu' : v-u ≤ a) (hw : w ≤ p*v) (hw' : p*v-w ≤ b) :
    -(p*a) ≤ (u-w) - (1-p)*u ∧ (u-w) - (1-p)*u ≤ b := by
  have ha := Rat.mul_le_mul_of_nonneg_left hu' p0
  have hb := Rat.mul_le_mul_of_nonneg_left hu p0
  grind

theorem iterate (u : Nat → Rat) (q e : Rat) (init : u 0 = 1)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (he : 0 ≤ e)
    (hs : ∀ i, -e ≤ u (i+1) - q*u i ∧ u (i+1) - q*u i ≤ e) (j : Nat) :
    -(j:Rat)*e ≤ u j - q^j ∧ u j - q^j ≤ (j:Rat)*e := by
  induction j with
  | zero => simp [init] <;> grind
  | succ j ih =>
    have hp : (0:Rat) ≤ j := by grind
    have hz := Rat.mul_nonneg hp he
    have hm := Rat.mul_le_mul_of_nonneg_left ih.1 hq
    have hn := Rat.mul_le_mul_of_nonneg_left ih.2 hq
    have hc := Rat.mul_le_mul_of_nonneg_right hq' hz
    have ht := hs j
    rw [Rat.pow_succ]
    grind

theorem decrement (f : Nat → Rat) (a n : Nat) :
    ((List.range n).map (fun i => f (a+i) - f (a+i+1))).sum =
    f a - f (a+n) := by
  induction n with
  | zero => simp <;> grind
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ← Nat.add_assoc]
    grind

end Longest

#print axioms Longest.sub
#print axioms Longest.atLeft
#print axioms Longest.scan
#print axioms Longest.splitUpper
#print axioms Longest.splitLower
#print axioms Longest.nearPair
#print axioms Longest.farPair
#print axioms Longest.twoHits
#print axioms Longest.commonLetter
#print axioms Longest.blockRounding
#print axioms Longest.oneStep
#print axioms Longest.iterate
#print axioms Longest.decrement
