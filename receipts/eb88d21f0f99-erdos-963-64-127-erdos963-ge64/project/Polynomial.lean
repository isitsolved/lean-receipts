import Proof
import Mathlib.Combinatorics.Nullstellensatz

open Finset MvPolynomial
namespace H17Proof

abbrev Vec := Fin 6 → ℤ

noncomputable def factorsPoly (R : Finset Vec) : MvPolynomial (Fin 6) ℤ :=
  ∏ c ∈ R, ∑ i : Fin 6, C (c i) * X i

def Covers (R : Finset Vec) (r : Vec) :=
  ∀ c : Vec, (∀ i, -1 ≤ c i ∧ c i ≤ 1) → (∃ i, c i ≠ 0) →
    (∑ i, c i * r i) % 128 = 0 → c ∈ R ∨ -c ∈ R

lemma congrSum (s : Finset (Fin 6)) (c x r : Vec)
    (h : ∀ i, x i % 128 = r i % 128) :
    (∑ i ∈ s, c i * x i) % 128 = (∑ i ∈ s, c i * r i) % 128 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi,Int.add_emod,Int.add_emod (c i * r i),
        Int.mul_emod,Int.mul_emod (c i) (r i),h,ih]

lemma factorSound {R : Finset Vec} {r x : Vec} (cover : Covers R r)
    (res : ∀ i, x i % 128 = r i % 128) (hn : eval x (factorsPoly R) ≠ 0) :
    ∀ c : Vec, (∀ i, -1 ≤ c i ∧ c i ≤ 1) → (∑ i, c i * x i) = 0 → ∀ i, c i = 0 := by
  have nz : ∀ c ∈ R, (∑ i, c i * x i) ≠ 0 := by
    intro c hc h
    apply hn
    rw [factorsPoly,eval_prod]
    apply prod_eq_zero hc
    simpa only [eval_sum,map_mul,eval_C,eval_X] using h
  intro c hc eq i
  by_contra hne
  have z : (∑ j, c j * r j) % 128 = 0 := by
    rw [← congrSum univ c x r res,eq]; decide
  rcases cover c hc ⟨i,hne⟩ z with h | h
  · exact nz c h eq
  · apply nz (-c) h
    simp only [Pi.neg_apply,neg_mul,sum_neg_distrib,eq,neg_zero]

lemma degreeBound (R : Finset Vec) : (factorsPoly R).totalDegree ≤ R.card := by
  unfold factorsPoly
  refine (totalDegree_finset_prod _ _).trans ?_
  calc
    _ ≤ ∑ _c ∈ R, (1 : ℕ) := by
      apply Finset.sum_le_sum
      intro c _
      apply (totalDegree_finset_sum _ _).trans
      apply Finset.sup_le
      intro i _
      apply (totalDegree_mul _ _).trans
      rw [totalDegree_C,totalDegree_X,zero_add]
    _ = R.card := by simp

lemma coeffStep (R : Finset Vec) (c : Vec) (hc : c ∉ R) (t : Fin 6 →₀ ℕ) :
    (factorsPoly (insert c R)).coeff t =
      ∑ i : Fin 6, c i * (if i ∈ t.support then
        (factorsPoly R).coeff (t - Finsupp.single i 1) else 0) := by
  unfold factorsPoly
  rw [prod_insert hc, Finset.sum_mul, coeff_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_assoc, coeff_C_mul, coeff_X_mul']

theorem polyCase {A : Finset ℕ} (u : ℤ) (R : Finset Vec) (r : Vec)
    (S : Fin 6 → Finset ℤ)
    (grid : ∀ i, ∀ z ∈ S i, (∃ a ∈ A, liftOdd u a = z) ∧ z % 128 = r i % 128)
    (cover : Covers R r) (t : Fin 6 →₀ ℕ)
    (coef : (factorsPoly R).coeff t ≠ 0)
    (degree : R.card = t.degree)
    (bounds : ∀ i, t i < (S i).card) : Goal A := by
  have deg : (factorsPoly R).totalDegree = t.degree := by
    apply le_antisymm ((degreeBound R).trans degree.le)
    exact le_totalDegree (mem_support_iff.mpr coef)
  obtain ⟨x,hx,hn⟩ := combinatorial_nullstellensatz_exists_eval_nonzero
    _ t coef deg S bounds
  have H := factorSound cover (x := x) (fun i => (grid i _ (hx i)).2) hn
  have ex : ∀ i, ∃ a ∈ A, liftOdd u a = x i := fun i => (grid i _ (hx i)).1
  choose b hb eb using ex
  have inj : Function.Injective b := by
    intro i j e
    by_contra h
    let c : Vec := fun k => (if i = k then 1 else 0) - (if j = k then 1 else 0)
    have bound : ∀ k, -1 ≤ c k ∧ c k ≤ 1 := by
      intro k
      unfold c
      split <;> split <;> decide
    have s : (∑ k, c k * x k) = 0 := by
      simp [c,sub_mul,ite_mul,sum_sub_distrib,← eb,e]
    have := H c bound s i
    simp [c,Ne.symm h] at this
  have sub : univ.image b ⊆ A := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact hb i
  apply back sub (by rw [card_image_of_injective _ inj]; simp)
  apply scaleTransfer u
  apply signTransfer (g := liftOdd u) _ (fun i _ => liftSigns u i)
  rw [free_iff]
  intro c hc he a ha
  rw [sum_image inj.injOn] at he
  simp only [eb] at he
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  exact H (fun k => c (b k)) (fun k => hc _ (mem_image_of_mem _ (mem_univ k))) he i

#print axioms polyCase
end H17Proof

namespace H17Proof

def recCoeff : List Vec → (Fin 6 → ℕ) → ℤ
  | [], e => if ∀ i, e i = 0 then 1 else 0
  | c :: cs, e => ∑ i : Fin 6, c i * (if e i = 0 then 0 else
      recCoeff cs (fun j => e j - if i = j then 1 else 0))

theorem recCoeff_correct (L : List Vec) (h : L.Nodup) (t : Fin 6 →₀ ℕ) :
    recCoeff L t = (factorsPoly L.toFinset).coeff t := by
  induction L generalizing t with
  | nil =>
    have eq : (∀ i, t i = 0) ↔ 0 = t := by
      constructor
      · intro h
        ext i
        simp [h]
      · intro h
        rw [← h]
        simp
    simp only [recCoeff,List.toFinset_nil,factorsPoly,prod_empty,coeff_one,eq]
  | cons c cs ih =>
    obtain ⟨hc,hs⟩ := List.nodup_cons.mp h
    rw [List.toFinset_cons, coeffStep _ _ (by simpa using hc),recCoeff]
    apply sum_congr rfl
    intro i _
    by_cases hi : t i = 0
    · simp [Finsupp.mem_support_iff,hi]
    · have eq : (fun j => t j - if i = j then 1 else 0) =
          ⇑(t - Finsupp.single i 1 : Fin 6 →₀ ℕ) := by
        funext j
        simp [Finsupp.single_apply]
      rw [if_neg hi,if_pos (Finsupp.mem_support_iff.mpr hi),eq,ih hs]

-- A degree-four coefficient from the first new nine-class certificate.
set_option maxHeartbeats 2000000 in
example : recCoeff [![1,-1,-1,1,0,0],![1,1,1,0,-1,0],![0,1,-1,-1,1,0],
    ![1,-1,-1,-1,-1,-1]] ![1,1,1,1,0,0] = 2 := by decide +kernel

#print axioms recCoeff_correct
end H17Proof

