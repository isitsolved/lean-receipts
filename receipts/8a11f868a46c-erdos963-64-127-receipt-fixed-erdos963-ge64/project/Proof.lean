import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Basic

open Finset
namespace H17Proof

def Balanced (A : Finset ℕ) (f : ℕ → ℤ) : Prop :=
  ∀ S T : Finset ℕ, S ⊆ A → T ⊆ A → S.card = T.card → S.sum f = T.sum f → S = T

def Sep (A : Finset ℕ) (f : ℕ → ℤ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, f x = f y → x = y

lemma halves {A : Finset ℕ} {f : ℕ → ℤ} {r : ℤ}
    (h : ∀ x ∈ A, f x % 2 = r) :
    A.sum f = 2 * A.sum (fun x => f x / 2) + A.card * r := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have e := h a (mem_insert_self _ _)
    rw [sum_insert ha, sum_insert ha, card_insert_of_not_mem ha,
      ih (fun x hx => h x (mem_insert_of_mem hx)), Nat.cast_add, Nat.cast_one,
      add_mul, one_mul]
    omega

lemma splitParity {A : Finset ℕ} (a b : ℕ) (ha : a ∈ A) (hb : b ∈ A) (hne : a ≠ b)
    (f : ℕ → ℤ) (hf : Sep A f) :
    ∃ g : ℕ → ℤ, Sep A g ∧ (∃ x ∈ A, ∃ y ∈ A, g x % 2 ≠ g y % 2) ∧
      ∀ B ⊆ A, Balanced B g → Balanced B f := by
  by_cases h : ∀ x ∈ A, f x % 2 = f a % 2
  · let q := fun x => f x / 2
    have hq : Sep A q := by
      intro x hx y hy e
      apply hf x hx y hy
      dsimp [q] at e
      have := h x hx
      have := h y hy
      omega
    have dec : (q a - q b).natAbs < (f a - f b).natAbs := by
      have ne : f a ≠ f b := fun e => hne (hf a ha b hb e)
      have := h b hb
      dsimp [q]
      omega
    obtain ⟨g, hg, hs, ht⟩ := splitParity a b ha hb hne q hq
    refine ⟨g,hg,hs,?_⟩
    intro B hB H S T hS hT hc he
    apply ht B hB H S T hS hT hc
    rw [halves (fun x hx => h x (hB (hS hx))),
        halves (fun x hx => h x (hB (hT hx))), hc] at he
    dsimp [q]
    omega
  · simp only [not_forall] at h
    obtain ⟨x,hx,he⟩ := h
    exact ⟨f,hf,⟨x,hx,a,ha,he⟩,fun _ _ H => H⟩
termination_by (f a - f b).natAbs

lemma extend {B : Finset ℕ} {f : ℕ → ℤ} {r : ℤ} {z : ℕ}
    (h : Balanced B f) (rr : r = 0 ∨ r = 1) (hr : ∀ x ∈ B, f x % 2 = r) (hz : f z % 2 ≠ r) :
    Balanced (insert z B) f := by
  have sub : ∀ S : Finset ℕ, S ⊆ insert z B → S.erase z ⊆ B := by
    intro S hs x hx
    obtain ⟨hne,hm⟩ := mem_erase.mp hx
    exact (mem_insert.mp (hs hm)).resolve_left hne
  have same : ∀ S T : Finset ℕ, S ⊆ insert z B → T ⊆ insert z B →
      S.card = T.card → S.sum f = T.sum f → z ∈ S → z ∈ T := by
    intro S T hs ht hc he hzs
    by_contra hzt
    have ht' : T ⊆ B := by simpa [erase_eq_of_not_mem hzt] using sub T ht
    have e := add_sum_erase S f hzs
    rw [he, halves (fun x hx => hr x (sub S hs hx)),
      halves (fun x hx => hr x (ht' hx))] at e
    have c : T.card = (S.erase z).card + 1 := by
      rw [← hc, card_erase_add_one hzs]
    rw [c, Nat.cast_add, Nat.cast_one, add_mul, one_mul] at e
    omega
  intro S T hs ht hc he
  by_cases hzs : z ∈ S
  · have hzt := same S T hs ht hc he hzs
    have e := add_sum_erase S f hzs
    have e' := add_sum_erase T f hzt
    have eq := h _ _ (sub S hs) (sub T ht)
      (by rw [card_erase_of_mem hzs, card_erase_of_mem hzt, hc]) (add_left_cancel (e.trans (he.trans e'.symm)))
    rw [← insert_erase hzs, eq, insert_erase hzt]
  · have hzt : z ∉ T := fun hz' => hzs (same T S ht hs hc.symm he.symm hz')
    exact h _ _ (by simpa [erase_eq_of_not_mem hzs] using sub S hs)
      (by simpa [erase_eq_of_not_mem hzt] using sub T ht) hc he

def Enough (n k : ℕ) := ∀ (A : Finset ℕ) (f : ℕ → ℤ), Sep A f → n ≤ A.card →
  ∃ B ⊆ A, B.card = k ∧ Balanced B f

lemma step {n k m : ℕ} (prev : Enough n k) (hm : 1 < m) (hn : 2*n ≤ m+1) :
    Enough m (k+1) := by
  intro A f hf hc
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp (lt_of_lt_of_le hm hc)
  obtain ⟨g,hg,⟨x,hx,y,hy,hxy⟩,ht⟩ := splitParity a b ha hb ne f hf
  let p := fun i => g i % 2 = g x % 2
  have partition := filter_card_add_filter_neg_card_eq_card (s := A) p
  suffices ∃ C ⊆ A, n ≤ C.card ∧ ∃ z ∈ A, ∃ r : ℤ, (r = 0 ∨ r = 1) ∧ g z % 2 ≠ r ∧
      ∀ i ∈ C, g i % 2 = r by
    obtain ⟨C,hC,c,z,hz,r,rr,hzr,hr⟩ := this
    obtain ⟨B,hB,d,H⟩ := prev C g
      (fun i hi j hj => hg i (hC hi) j (hC hj)) c
    have sub := insert_subset hz (Subset.trans hB hC)
    have out : z ∉ B := fun e => hzr (hr z (hB e))
    exact ⟨_,sub,by rw [card_insert_of_not_mem out,d],
      ht _ sub (extend H (r := r) rr (fun i hi => hr i (hB hi)) hzr)⟩
  by_cases h : n ≤ (A.filter p).card
  · exact ⟨_,filter_subset p A,h,y,hy,g x % 2,by omega,Ne.symm hxy,fun _ hi => (mem_filter.mp hi).2⟩
  · refine ⟨_,filter_subset (fun i => ¬p i) A,by omega,x,hx,g y % 2,by omega,hxy,?_⟩
    intro i hi
    have e := (mem_filter.mp hi).2
    unfold p at e
    omega

lemma start : Enough 1 1 := by
  intro A f _ hc
  obtain ⟨x,hx⟩ := card_pos.mp hc
  refine ⟨{x},singleton_subset_iff.mpr hx,card_singleton _,?_⟩
  intro S T hs ht h _
  have aux : ∀ U : Finset ℕ, U ⊆ {x} → U = ∅ ∨ U = {x} := by
    intro U hu
    by_cases hx' : x ∈ U
    · exact Or.inr (Subset.antisymm hu (singleton_subset_iff.mpr hx'))
    · exact Or.inl (eq_empty_iff_forall_not_mem.mpr fun i hi =>
        hx' ((mem_singleton.mp (hu hi)) ▸ hi))
  rcases aux S hs with rfl|rfl <;> rcases aux T ht with rfl|rfl <;> simp_all

theorem balanced17 : Enough 17 6 :=
  step (n := 9) (step (n := 5) (step (n := 3) (step (n := 2)
    (step start (by decide) (by decide)) (by decide) (by decide))
    (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)

#print axioms balanced17
end H17Proof


namespace H17Proof

def Free (A : Finset ℕ) (f : ℕ → ℤ) :=
  ∀ S T : Finset ℕ, S ⊆ A → T ⊆ A → S.sum f = T.sum f → S = T

def Ternary (A : Finset ℕ) (f : ℕ → ℤ) :=
  ∀ c : ℕ → ℤ, (∀ i ∈ A, -1 ≤ c i ∧ c i ≤ 1) →
    A.sum (fun i => c i * f i) = 0 → ∀ i ∈ A, c i = 0

theorem free_iff (A : Finset ℕ) (f : ℕ → ℤ) : Free A f ↔ Ternary A f := by
  constructor
  · intro h c hc e
    have eq : (A.filter (fun i => c i = 1)).sum f =
        (A.filter (fun i => c i = -1)).sum f := by
      rw [sum_filter, sum_filter, ← sub_eq_zero, ← sum_sub_distrib]
      refine Eq.trans ?_ e
      apply sum_congr rfl
      intro i hi
      have := hc i hi
      rcases (show c i = -1 ∨ c i = 0 ∨ c i = 1 by omega) with h'|h'|h' <;> simp [h']
    have E := h _ _ (filter_subset _ _) (filter_subset _ _) eq
    intro i hi
    have t := Finset.ext_iff.mp E i
    simp only [mem_filter,hi,true_and] at t
    have := hc i hi
    omega
  · intro h S T hs ht e
    let c := fun i => (if i ∈ S then (1 : ℤ) else 0) - (if i ∈ T then 1 else 0)
    have hc : ∀ i ∈ A, -1 ≤ c i ∧ c i ≤ 1 := by
      intro i _
      unfold c
      split <;> split <;> decide
    have he : A.sum (fun i => c i * f i) = 0 := by
      have s : (A.filter (fun i => i ∈ S)) = S := by
        ext i
        exact mem_filter.trans ⟨And.right,fun hi => ⟨hs hi,hi⟩⟩
      have t : (A.filter (fun i => i ∈ T)) = T := by
        ext i
        exact mem_filter.trans ⟨And.right,fun hi => ⟨ht hi,hi⟩⟩
      simp only [c,sub_mul,ite_mul,one_mul,zero_mul,sum_sub_distrib,
        ← sum_filter,s,t,e,sub_self]
    ext i
    by_cases hi : i ∈ A
    · have H := h c hc he i hi
      by_cases a : i ∈ S <;> by_cases b : i ∈ T <;> simp_all [c]
    · exact iff_of_false (fun x => hi (hs x)) (fun x => hi (ht x))

lemma signTransfer {A : Finset ℕ} {f g : ℕ → ℤ} (h : Free A g)
    (hs : ∀ i ∈ A, g i = f i ∨ g i = -f i) : Free A f := by
  rw [free_iff] at h ⊢
  intro c hc he i hi
  let d := fun j => if g j = f j then c j else -c j
  have hd : ∀ j ∈ A, -1 ≤ d j ∧ d j ≤ 1 := by
    intro j hj
    have := hc j hj
    unfold d
    split <;> omega
  have eq : A.sum (fun j => d j * g j) = 0 := by
    rw [← he]
    apply sum_congr rfl
    intro j hj
    unfold d
    split
    · rename_i e
      rw [e]
    · rename_i e
      rw [(hs j hj).resolve_left e,neg_mul_neg]
  have := h d hd eq i hi
  unfold d at this
  split at this <;> omega

lemma scaleTransfer {A : Finset ℕ} {f : ℕ → ℤ} (u : ℤ)
    (h : Free A (fun i => u * f i)) : Free A f := by
  intro S T hs ht e
  apply h S T hs ht
  rw [← mul_sum, ← mul_sum, e]

end H17Proof

namespace H17Proof

lemma modEight {A : Finset ℕ} {f : ℕ → ℤ} (h : ∀ x ∈ A, f x % 8 = 1) :
    A.sum f = 8 * A.sum (fun x => f x / 8) + A.card := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have e := h a (mem_insert_self _ _)
    rw [sum_insert ha, sum_insert ha, card_insert_of_not_mem ha,
      ih (fun x hx => h x (mem_insert_of_mem hx)), Nat.cast_add, Nat.cast_one]
    omega

def Goal (A : Finset ℕ) :=
  ∃ B : Finset ℕ, B ⊆ A ∧ B.card = 6 ∧
    ∀ S T : Finset ℕ, S ⊆ B → T ⊆ B → S.sum id = T.sum id → S = T

lemma back {A B : Finset ℕ} (hb : B ⊆ A) (hc : B.card = 6)
    (hf : Free B (fun i => (i : ℤ))) : Goal A := by
  refine ⟨B,hb,hc,?_⟩
  intro S T hs ht e
  apply hf S T hs ht
  simpa only [Nat.cast_sum,id_eq] using congrArg (fun n : ℕ => (n : ℤ)) e

theorem oneClass (A : Finset ℕ) (hc : A.card = 17) (u : ℤ) (hu : u ≠ 0)
    (h : ∀ i ∈ A, (u * i) % 8 = 1 ∨ (-(u * i)) % 8 = 1) : Goal A := by
  let g := fun i : ℕ => if (u * i) % 8 = 1 then u * i else -(u * i)
  have hg : ∀ i ∈ A, g i % 8 = 1 := by
    intro i hi
    unfold g
    split
    · assumption
    · rename_i e
      exact (h i hi).resolve_left e
  have sep : Sep A g := by
    intro i _ j _ he
    have aux : (i : ℤ) = j ∨ (i : ℤ) = -(j : ℤ) := by
      unfold g at he
      split at he <;> split at he
      · exact Or.inl (mul_left_cancel₀ hu he)
      · exact Or.inr (mul_left_cancel₀ hu (by rw [mul_neg]; exact he))
      · exact Or.inr (mul_left_cancel₀ hu (by rw [mul_neg]; omega))
      · exact Or.inl (mul_left_cancel₀ hu (by omega))
    omega
  obtain ⟨B,hb,c,H⟩ := balanced17 A g sep hc.ge
  apply back hb c
  apply scaleTransfer u
  apply signTransfer (g := g)
  · intro S T hs ht e
    apply H S T hs ht _ e
    have := card_le_card hs
    have := card_le_card ht
    rw [modEight (fun i hi => hg i (hb (hs hi))),
      modEight (fun i hi => hg i (hb (ht hi)))] at e
    omega
  · intro i _
    unfold g
    split <;> simp

#print axioms free_iff
#print axioms oneClass
end H17Proof


namespace H17Proof

/-- All anchor elements have signed residue 1. Other selected indices have
individual residues given by f. The test includes zero counts and empty sets. -/
def CountTest (k : ℕ) (D : Finset ℕ) (f : ℕ → ℤ) :=
  ∀ a b : ℕ, a ≤ k → b ≤ k → ∀ X Y : Finset ℕ, X ⊆ D → Y ⊆ D →
    ((a : ℤ) + X.sum f) % 128 = ((b : ℤ) + Y.sum f) % 128 → a = b ∧ X = Y

lemma modAnchor {A : Finset ℕ} {f : ℕ → ℤ} (h : ∀ x ∈ A, f x % 128 = 1) :
    A.sum f = 128 * A.sum (fun x => f x / 128) + A.card := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have e := h a (mem_insert_self _ _)
    rw [sum_insert ha, sum_insert ha, card_insert_of_not_mem ha,
      ih (fun x hx => h x (mem_insert_of_mem hx)), Nat.cast_add, Nat.cast_one]
    omega

lemma countSound {C D : Finset ℕ} {f : ℕ → ℤ}
    (hc : ∀ i ∈ C, f i % 128 = 1) (hb : Balanced C f)
    (ht : CountTest C.card D f) : Free (C ∪ D) f := by
  intro S T hs hT e
  let p := fun i => i ∈ C
  let q := fun i => ¬ p i
  have left : ∀ U : Finset ℕ, U.filter p ⊆ C :=
    fun _ _ hi => (mem_filter.mp hi).2
  have right : ∀ U : Finset ℕ, U ⊆ C ∪ D → U.filter q ⊆ D := by
    intro U hU i hi
    obtain ⟨hi',hn⟩ := mem_filter.mp hi
    exact (mem_union.mp (hU hi')).resolve_left hn
  have es : (S.filter p).sum f + (S.filter q).sum f = S.sum f :=
    sum_filter_add_sum_filter_not S p f
  have et : (T.filter p).sum f + (T.filter q).sum f = T.sum f :=
    sum_filter_add_sum_filter_not T p f
  have rs := modAnchor (f := f) (A := S.filter p) (fun i hi => hc i (left S hi))
  have rt := modAnchor (f := f) (A := T.filter p) (fun i hi => hc i (left T hi))
  obtain ⟨eqc,eqr⟩ := ht _ _ (card_le_card (left S)) (card_le_card (left T)) _ _
    (right S hs) (right T hT) (by omega)
  have eql := hb _ _ (left S) (left T) eqc (by
    rw [eqr] at es
    exact add_right_cancel (es.trans (e.trans et.symm)))
  have u : ∀ U : Finset ℕ, U.filter p ∪ U.filter q = U :=
    fun U => filter_union_filter_neg_eq p U
  exact (u S).symm.trans ((congrArg₂ (· ∪ ·) eql eqr).trans (u T))

theorem countCase {A C D : Finset ℕ} {n k : ℕ} (u : ℤ) (f : ℕ → ℤ)
    (signs : ∀ i ∈ A, f i = u * i ∨ f i = -(u * i))
    (hC : C ⊆ A) (hD : D ⊆ A) (dis : Disjoint C D)
    (sep : Sep C f) (res : ∀ i ∈ C, f i % 128 = 1)
    (size : n ≤ C.card) (threshold : Enough n k) (six : k + D.card = 6)
    (test : CountTest k D f) : Goal A := by
  obtain ⟨B,hB,cb,bal⟩ := threshold C f sep size
  have sub := union_subset (Subset.trans hB hC) hD
  apply back sub
  · rw [card_union_of_disjoint (Disjoint.mono_left hB dis),cb,six]
  apply scaleTransfer u
  apply signTransfer (g := f) _ (fun i hi => signs i (sub hi))
  exact countSound (fun i hi => res i (hB hi)) bal (by rw [cb]; exact test)

#print axioms countCase
end H17Proof

namespace H17Proof

set_option maxHeartbeats 1200000 in
lemma invSmall : ∀ i : Fin 64, ∃ j : Fin 64,
    ((2 * j.val + 1) * (2 * i.val + 1)) % 128 = 1 := by
  decide +kernel

lemma unit128 (a : ℕ) (ha : a % 2 = 1) :
    ∃ u : ℤ, u % 2 = 1 ∧ (u * a) % 128 = 1 := by
  let i : Fin 64 := ⟨a % 128 / 2, by omega⟩
  obtain ⟨j,hj⟩ := invSmall i
  have hi : 2 * i.val + 1 = a % 128 := by dsimp [i]; omega
  rw [hi] at hj
  let v := 2 * j.val + 1
  have hv : v < 128 := by dsimp [v]; omega
  have eq : v * a % 128 = 1 := by
    rw [Nat.mul_mod, Nat.mod_eq_of_lt hv]
    exact hj
  refine ⟨v,by dsimp [v]; omega,?_⟩
  exact_mod_cast eq

def liftOdd (u : ℤ) (a : ℕ) : ℤ :=
  if u * a % 128 < 64 then u * a else -(u * a)

lemma liftSigns (u : ℤ) (a : ℕ) :
    liftOdd u a = u * a ∨ liftOdd u a = -(u * a) := by
  unfold liftOdd
  split <;> simp

theorem normalize (A : Finset ℕ) (odd : ∀ i ∈ A, i % 2 = 1) (a : ℕ) (ha : a ∈ A) :
    ∃ u : ℤ, u % 2 = 1 ∧ liftOdd u a % 128 = 1 ∧ Sep A (liftOdd u) ∧
      ∀ i ∈ A, (liftOdd u i % 128) % 2 = 1 ∧ liftOdd u i % 128 ≤ 63 := by
  obtain ⟨u,hu,he⟩ := unit128 a (odd a ha)
  have hn : u ≠ 0 := by omega
  refine ⟨u,hu,?_,?_,?_⟩
  · simp [liftOdd,he]
  · intro i _ j _ e
    have h : (i : ℤ) = j ∨ (i : ℤ) = -(j : ℤ) := by
      unfold liftOdd at e
      split at e <;> split at e
      · exact Or.inl (mul_left_cancel₀ hn e)
      · exact Or.inr (mul_left_cancel₀ hn (by rw [mul_neg]; exact e))
      · exact Or.inr (mul_left_cancel₀ hn (by rw [mul_neg]; omega))
      · exact Or.inl (mul_left_cancel₀ hn (by omega))
    omega
  · intro i hi
    have h : (i : ℤ) % 2 = 1 := by have := odd i hi; omega
    have g : u * i % 2 = 1 := by rw [Int.mul_emod,hu,h]; decide
    unfold liftOdd
    split <;> omega

#print axioms normalize
end H17Proof
