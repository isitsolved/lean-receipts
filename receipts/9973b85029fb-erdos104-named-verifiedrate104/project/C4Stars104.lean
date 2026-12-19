import D2Stars104
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! C4 finite layer reduction: count ordered triples at an active first role.
Repetitions are retained throughout, including repeated alternate centers. -/

open Finset UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4
  UnitCircleNetwork.T4.QE UnitCircleNetwork.T4.QE.Packets

namespace Erdos104C4

noncomputable section
open scoped Classical

variable {I X A : Type*}

/-- Total width of a subfamily of retained layers. -/
def mass (L : Finset I) (w : I → ℝ) (P : I → Prop) : ℝ :=
  ∑ i ∈ L, if P i then w i else 0

theorem mass_mono {L : Finset I} {w : I → ℝ} (pos : ∀ i ∈ L, 0 ≤ w i)
    {P Q : I → Prop} (sub : ∀ i ∈ L, P i → Q i) : mass L w P ≤ mass L w Q := by
  refine sum_le_sum ?_
  intro i hi
  split_ifs with h j j
  · exact le_rfl
  · exact False.elim (j (sub _ hi h))
  · exact pos _ hi
  · exact le_rfl

def triples (u : Finset A) := u ×ˢ (u ×ˢ u)

theorem triples_card (u : Finset A) : (triples u).card = u.card^3 := by
  rw [triples, card_product,card_product]
  ring

theorem mem_triples {a : A × A × A} {u : Finset A} :
    a ∈ triples u ↔ a.1 ∈ u ∧ a.2.1 ∈ u ∧ a.2.2 ∈ u := by
  simp only [triples,mem_product]

private theorem cap_one {B C : ℝ} (hC : 0 ≤ C) {P : Prop} {z : ℝ}
    (all : z ≤ B) (small : ¬P → z ≤ C) :
    z ≤ C + if P then B else 0 := by
  split_ifs with h
  · exact all.trans (le_add_of_nonneg_left hC)
  · simpa using small h

theorem cubic_one (L : Finset I) (w : I → ℝ) (pos : ∀ i ∈ L, 0 ≤ w i)
    (u : Finset A) (b : I → Finset A) (sub : ∀ i ∈ L, b i ⊆ u)
    (P : A × A × A → Prop) {B C : ℝ} (hC : 0 ≤ C)
    (support : mass L w (fun i => (b i).Nonempty) ≤ B)
    (fee : ∀ a ∈ triples u, ¬P a → mass L w (fun i => a ∈ triples (b i)) ≤ C) :
    ∑ i ∈ L, w i * ((b i).card : ℝ)^3 ≤
      (u.card : ℝ)^3*C + ((triples u).filter P).card*B := by
  have pay (a) (ha : a ∈ triples u) :
      mass L w (fun i => a ∈ triples (b i)) ≤ C + if P a then B else 0 :=
    cap_one hC ((mass_mono pos (fun _ _ h => ⟨_, (mem_triples.mp h).1⟩)).trans support) (fee a ha)
  calc
    _ = ∑ a ∈ triples u, mass L w (fun i => a ∈ triples (b i)) := by
      simp only [mass]
      rw [sum_comm]
      apply sum_congr rfl
      intro i hi
      rw [← @sum_filter _ _ (triples u) _ (fun a => a ∈ triples (b i))
        (fun _ => Classical.propDecidable _) (fun _ => w i)]
      have eq : @Finset.filter _ (fun a => a ∈ triples (b i)) (fun _ => Classical.propDecidable _) (triples u) = triples (b i) := by
        ext a
        simp only [mem_filter,mem_triples]
        exact and_iff_right_of_imp (fun h =>
          ⟨sub i hi h.1,sub i hi h.2.1,sub i hi h.2.2⟩)
      rw [eq,sum_const,nsmul_eq_mul,triples_card,Nat.cast_pow,mul_comm]
    _ ≤ _ := (sum_le_sum pay).trans_eq (by
      rw [sum_add_distrib,←sum_filter,sum_const,sum_const,
        nsmul_eq_mul,nsmul_eq_mul,triples_card,Nat.cast_pow])

theorem threshold_one {s : ℝ} (hs : 0 ≤ s) (L : Finset I) (w : I → ℝ)
    (pos : ∀ i ∈ L, 0 ≤ w i) (b : I → Finset A) :
    s^2 * (∑ i ∈ L, w i * (b i).card) ≤
      s^3 * mass L w (fun i => (b i).Nonempty) +
      ∑ i ∈ L, w i * ((b i).card : ℝ)^3 := by
  rw [mass,mul_sum,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have hu := pos i hi
  split_ifs with h
  · let x : ℝ := (b i).card
    change s^2 * (w i * x) ≤ s^3 * w i + w i * x^3
    have hx : 0 ≤ x := by unfold x; positivity
    rcases le_total x s with small | large
    · nlinarith only [mul_nonneg (mul_nonneg (sq_nonneg s) hu) (sub_nonneg.mpr small),
        mul_nonneg hu (pow_nonneg hx 3)]
    · nlinarith only [mul_nonneg (mul_nonneg hu hx)
        (sub_nonneg.mpr (pow_le_pow_left₀ hs large 2)), mul_nonneg hu (pow_nonneg hs 3)]
  · rw [not_nonempty_iff_eq_empty.mp h]
    simp

theorem atMost_finset {R : Type} {P : R → Prop} {M : ℕ}
    (p : AtMost P M) (s : Finset R) (h : ∀ x ∈ s, P x) : s.card ≤ M := by
  simpa using p.list s.toList s.nodup_toList (fun x hx => h x (mem_toList.mp hx))

theorem labels_finset {X : Type} {n : ℕ} (e : Nonempty (Labels X n)) (s : Finset X) :
    s.card ≤ n := by
  obtain ⟨u,h⟩ := e.some
  simpa using Fintype.card_le_of_injective (fun x : ↥s => u x)
    (fun _ _ hxy => Subtype.ext (h hxy))

theorem cubic_many {X A : Type} {n m : ℕ} (L : Finset I) (w : I → ℝ)
    (pos : ∀ i ∈ L, 0 ≤ w i) (W : Finset X) (u : X → Finset A) (b : I → X → Finset A)
    (cardW : W.card ≤ n) (cardU : ∀ x ∈ W, (u x).card ≤ n)
    (sub : ∀ x ∈ W, ∀ i ∈ L, b i x ⊆ u x)
    {P : X × A × A × A → Prop} (p : AtMost P m) {B C s : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hs : 0 ≤ s)
    (support : ∀ x ∈ W, mass L w (fun i => (b i x).Nonempty) ≤ B)
    (fee : ∀ x ∈ W, ∀ a ∈ triples (u x), ¬P (x,a) →
      mass L w (fun i => a ∈ triples (b i x)) ≤ C) :
    s^2 * (∑ i ∈ L, w i * ∑ x ∈ W, ((b i x).card : ℝ)) ≤
      s^3 * n * B + (n:ℝ)^4 * C + m * B := by
  let exc (x : X) := (triples (u x)).filter (fun a => P (x,a))
  have summ : ∑ x ∈ W, (exc x).card ≤ m := by
    let f (t : Σ _ : X, A × A × A) : X × A × A × A := (t.1,t.2)
    have hf : Function.Injective f := by
      rintro ⟨x,a⟩ ⟨y,b'⟩ h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      rfl
    have t := AtMost.pull f hf (P := fun t => P (f t)) (fun _ h => h) p
    simpa only [card_sigma] using atMost_finset t (W.sigma exc)
      (fun _ h => (mem_filter.mp (mem_sigma.mp h).2).2)
  have single (x : X) (hx : x ∈ W) :
      s^2 * (∑ i ∈ L, w i * (b i x).card) ≤
        (s^3 * B + (n:ℝ)^3*C) + (exc x).card * B := by
    have e := cubic_one L w pos (u x) (fun i => b i x) (sub x hx) (fun a => P (x,a))
      hC (support x hx) (fee x hx)
    have su : ((u x).card:ℝ) ≤ n := by exact_mod_cast cardU x hx
    refine (threshold_one hs L w pos (fun i => b i x)).trans ?_
    rw [add_assoc (s^3 * B)]
    exact add_le_add (mul_le_mul_of_nonneg_left (support x hx) (pow_nonneg hs _))
      (e.trans (add_le_add_left (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) su 3) hC) _))
  simp only [mul_sum]
  rw [sum_comm]
  apply (sum_le_sum (s:=W) (fun x hx => by simpa only [mul_sum] using single x hx)).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,←sum_mul]
  have cw : (W.card : ℝ) ≤ n := by exact_mod_cast cardW
  have sw : ((∑ x ∈ W, (exc x).card) : ℝ) ≤ m := by exact_mod_cast summ
  refine (add_le_add (mul_le_mul_of_nonneg_right cw (by positivity :
      0 ≤ s^3 * B + (n:ℝ)^3*C)) (mul_le_mul_of_nonneg_right sw hB)).trans_eq ?_
  ring

/-- Actual D2 stars.  Both table-realization costs and the no-diameter
condition concern the same original table.  The layers need not all
occur on the same cover. -/
theorem actual_stars {F : Type} [Lean.Grind.Field F] [Lean.Grind.IsCharP F 0]
    {S : RealSlice F} (D : Grid.Split S) (big : Large F) :
    ∃ t M : ℕ, 0 < t ∧ ∀ {X Y Z : Type} {H : X → Y → Z → Prop}
      {J : Realization F H} {n : ℕ}, Table J S n → D2.Off J →
      ∃ m : ℕ, m^t*n ≤ M^t*(n^4)^t ∧
      ∀ {I : Type*} (L : Finset I) (w : I → ℝ), (∀ i ∈ L, 0 ≤ w i) →
        ∀ (W : Finset X) (b : I → X → Finset (Y×Z)),
        (∀ x ∈ W, ∀ i ∈ L, ∀ a ∈ b i x, H x a.1 a.2) →
        ∀ {B C s : ℝ}, 0 ≤ B → 0 ≤ C → 0 ≤ s →
        (∀ x ∈ W, mass L w (fun i => (b i x).Nonempty) ≤ B) →
        (∀ x ∈ W, ∀ a, ¬D2.ordered J (x,a) →
          mass L w (fun i => a ∈ triples (b i x)) ≤ C) →
        s^2 * (∑ i ∈ L, w i * ∑ x ∈ W, ((b i x).card : ℝ)) ≤
          s^3 * n * B + (n:ℝ)^4 * C + m * B := by
  obtain ⟨t,M,ht,r⟩ := D2.orderedBound D big
  refine ⟨t,M,ht,?_⟩
  intro X Y Z H J n T o
  obtain ⟨m,p,c⟩ := r T o
  refine ⟨m,c,?_⟩
  intro I L w hw W b hb B C s hB hC hs support fee
  let u (x : X) := L.biUnion (fun i => b i x)
  have row (x) (hx : x ∈ W) (a) (ha : a ∈ u x) : H x a.1 a.2 := by
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp ha
    exact hb x hx i hi a h
  have cu (x) (hx : x ∈ W) : (u x).card ≤ n := by
    have h : Set.InjOn Prod.fst (↑(u x) : Set (Y × Z)) := by
      rintro ⟨y,z⟩ a ⟨y',z'⟩ a' (e : y=y')
      subst y'
      exact Prod.ext rfl (T.lat.z (row x hx _ a) (row x hx _ a'))
    rw [← card_image_of_injOn h]
    exact labels_finset T.ys _
  exact cubic_many L w hw W u b (labels_finset T.xs W) cu
    (fun _ _ i hi _ h => mem_biUnion.mpr ⟨i,hi,h⟩)
    p hB hC hs support (fun x hx a _ => fee x hx a)

theorem powerSmall {t : ℕ} (ht : 0<t) (M : ℕ) {e : ℝ} (he : 0 < e) :
    ∃ N : ℕ, ∀ {m n a : ℕ}, 0 < n → N ≤ n → m^t*n ≤ M^t*a^t →
      (m:ℝ) ≤ e*a := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((M:ℝ)^t/e^t)
  refine ⟨N,?_⟩
  intro m n a hn large pay
  have k : (M:ℝ)^t ≤ n*e^t :=
    ((div_lt_iff₀ (by positivity)).mp (hN.trans_le (Nat.cast_le.mpr large))).le
  apply le_of_pow_le_pow_left₀ ht.ne' (by positivity)
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hn : 0 < (n:ℝ))
  calc
    _ ≤ (M:ℝ)^t * (a:ℝ)^t := by exact_mod_cast pay
    _ ≤ n*e^t * (a:ℝ)^t := mul_le_mul_of_nonneg_right k (by positivity)
    _ = _ := by rw [mul_pow]; ring

/-- Fix the desired error first. Both thresholds are independent of all covers,
of the layer set, and of all velocity tags. Here B dominates the cost of the
position of a single p and the uniform C3 cost *before* division by k. -/
theorem rare_stars {F : Type} [Lean.Grind.Field F] [Lean.Grind.IsCharP F 0]
    {S : RealSlice F} (D : Grid.Split S) (big : Large F) {e : ℝ} (he : 0 < e) :
    ∃ k₀ N₀ : ℕ, ∀ {k : ℕ}, k₀ ≤ k →
      ∀ {X Y Z : Type} {H : X → Y → Z → Prop} {J : Realization F H} {n : ℕ},
      N₀ ≤ n → Table J S n → D2.Off J →
      ∀ {I : Type*} (L : Finset I) (w : I → ℝ), (∀ i ∈ L, 0 ≤ w i) →
        ∀ (W : Finset X) (b : I → X → Finset (Y×Z)),
        (∀ x ∈ W, ∀ i ∈ L, ∀ a ∈ b i x, H x a.1 a.2) →
        ∀ {B : ℝ}, 0 ≤ B →
        (∀ x ∈ W, mass L w (fun i => (b i x).Nonempty) ≤ B) →
        (∀ x ∈ W, ∀ a, ¬D2.ordered J (x,a) →
          (k:ℝ) * mass L w (fun i => a ∈ triples (b i x)) ≤ B) →
        (∑ i ∈ L, w i * ∑ x ∈ W, ((b i x).card : ℝ)) ≤ e * n^2 * B := by
  let u := e/3
  have hu : 0 < u := by dsimp [u]; positivity
  have hu' : 0 < u^3 := by positivity
  obtain ⟨k₀,hk⟩ := exists_nat_gt (1 / u^3)
  obtain ⟨t,M,ht,bill⟩ := actual_stars D big
  obtain ⟨N₀,hN⟩ := powerSmall ht M hu'
  refine ⟨k₀,N₀,?_⟩
  intro k large X Y Z H J n bigN T off I L w pos W b active B hB support fee
  have hk' : 1 / u^3 < k := hk.trans_le (Nat.cast_le.mpr large)
  have hk0 : (0:ℝ) < k := lt_trans (by positivity) hk'
  have unit : 1 ≤ k*u^3 := ((div_lt_iff₀ hu').mp hk').le
  have pay (x) (hx : x ∈ W) (a) (ha : ¬D2.ordered J (x,a)) :
      mass L w (fun i => a ∈ triples (b i x)) ≤ u^3*B := by
    apply le_of_mul_le_mul_left _ hk0
    apply (fee _ hx a ha).trans
    simpa only [one_mul,mul_assoc] using mul_le_mul_of_nonneg_right unit hB
  obtain ⟨m,hm,C⟩ := bill T off
  have paym := hN T.pos bigN hm
  rw [Nat.cast_pow] at paym
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr T.pos
  apply le_of_mul_le_mul_left _ (show 0 < (u * n)^2 by positivity)
  refine (C L w pos W b active hB (mul_nonneg hu'.le hB)
    (mul_nonneg hu.le hn.le) support pay).trans ?_
  apply (add_le_add_right (mul_le_mul_of_nonneg_right paym hB) _).trans_eq
  dsimp [u]
  ring

end
end Erdos104C4
