import Polynomial
open Finset MvPolynomial
namespace H17Proof

def Goal5 (A : Finset ℕ) :=
  ∃ B : Finset ℕ, B ⊆ A ∧ B.card = 5 ∧
    ∀ S T : Finset ℕ, S ⊆ B → T ⊆ B → S.sum id = T.sum id → S = T

lemma back5 {A B : Finset ℕ} (hb : B ⊆ A) (hc : B.card = 5)
    (hf : Free B (fun i => (i : ℤ))) : Goal5 A := by
  refine ⟨B, hb, hc, ?_⟩
  intro S T hs ht e
  apply hf S T hs ht
  have : ((S.sum id : ℕ) : ℤ) = ((T.sum id : ℕ) : ℤ) := congrArg Nat.cast e
  simpa [Nat.cast_sum] using this

theorem balanced9 : Enough 9 5 :=
  step (n := 5) (step (n := 3) (step (n := 2)
    (step start (by decide) (by decide)) (by decide) (by decide))
    (by decide) (by decide)) (by decide) (by decide)

def liftOdd32 (u : ℤ) (a : ℕ) : ℤ :=
  if u * a % 32 < 16 then u * a else -(u * a)

lemma liftSigns32 (u : ℤ) (a : ℕ) :
    liftOdd32 u a = u * a ∨ liftOdd32 u a = -(u * a) := by
  unfold liftOdd32; split <;> simp

def bucket32 (A : Finset ℕ) (u r : ℤ) : Finset ℤ :=
  (A.image (liftOdd32 u)).filter (fun z => z % 32 = r % 32)

lemma unit32 (a : ℕ) (ha : a % 2 = 1) : ∃ u : ℤ, u % 2 = 1 ∧ (u * a) % 32 = 1 := by
  have h : ∀ x : Fin 32, x.val % 2 = 1 → ∃ u : Fin 32, u.val % 2 = 1 ∧ (u.val * x.val) % 32 = 1 := by
    decide +kernel
  obtain ⟨u, hu, he⟩ := h ⟨a % 32, Nat.mod_lt _ (by decide)⟩ (by dsimp; omega)
  refine ⟨u.val, by omega, ?_⟩
  have h1 : ((u.val : ℤ) * (a : ℤ)) % 32 = ((u.val : ℤ) * ((a % 32 : ℕ) : ℤ)) % 32 := by
    rw [Int.mul_emod, Int.mul_emod (u.val : ℤ)]; push_cast; rw [Int.emod_emod]
  rw [h1]
  exact_mod_cast he

lemma liftSep32 (A : Finset ℕ) (u : ℤ) (hu : u ≠ 0) : Sep A (liftOdd32 u) := by
  intro i _ j _ e
  have h : (i : ℤ) = j ∨ (i : ℤ) = -(j : ℤ) := by
    unfold liftOdd32 at e
    split at e <;> split at e
    · exact Or.inl (mul_left_cancel₀ hu e)
    · exact Or.inr (mul_left_cancel₀ hu (by rw [mul_neg]; exact e))
    · exact Or.inr (mul_left_cancel₀ hu (by rw [mul_neg]; exact neg_eq_iff_eq_neg.mp e))
    · exact Or.inl (mul_left_cancel₀ hu (neg_inj.mp e))
  omega

theorem oneClass9 (A : Finset ℕ) (hc : A.card = 9) (u : ℤ) (hu : u ≠ 0)
    (h : ∀ i ∈ A, (u * i) % 8 = 1 ∨ (-(u * i)) % 8 = 1) : Goal5 A := by
  let g := fun i : ℕ => if (u * i) % 8 = 1 then u * i else -(u * i)
  have hg : ∀ i ∈ A, g i % 8 = 1 := by
    intro i hi
    dsimp [g]; split
    · assumption
    · rename_i e; exact (h i hi).resolve_left e
  have sep : Sep A g := by
    intro i _ j _ he
    have aux : (i : ℤ) = j ∨ (i : ℤ) = -(j : ℤ) := by
      dsimp [g] at he
      split at he <;> split at he
      · exact Or.inl (mul_left_cancel₀ hu he)
      · exact Or.inr (mul_left_cancel₀ hu (by rw [mul_neg]; exact he))
      · exact Or.inr (mul_left_cancel₀ hu (by rw [mul_neg]; exact neg_eq_iff_eq_neg.mp he))
      · exact Or.inl (mul_left_cancel₀ hu (neg_inj.mp he))
    omega
  obtain ⟨B, hBA, hBc, hbal⟩ := balanced9 A g sep hc.ge
  apply back5 hBA hBc
  apply scaleTransfer u
  apply signTransfer (g := g) _ (fun i _ => by dsimp [g]; split <;> simp)
  intro S T hS hT heq
  have hcard : S.card = T.card := by
    have hmod_aux : ∀ s : Finset ℕ, s ⊆ B → (s.sum g) % 8 = (s.card : ℤ) % 8 := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [sum_insert ha, card_insert_of_not_mem ha, Nat.cast_add, Nat.cast_one,
            Int.add_emod, hg a (hBA (hs (mem_insert_self a s))),
            ih (Subset.trans (subset_insert _ _) hs)]
        omega
    have hSmod := hmod_aux S hS
    have hTmod := hmod_aux T hT
    have hS5 : S.card ≤ 5 := (card_le_card hS).trans hBc.le
    have hT5 : T.card ≤ 5 := (card_le_card hT).trans hBc.le
    rw [heq] at hSmod
    omega
  exact hbal S T hS hT hcard heq

-- 5-variable Combinatorial Nullstellensatz mod 32
abbrev Vec5 := Fin 5 → ℤ
abbrev Five := Fin 5 → ℕ
def asInt5 (r : Five) : Vec5 := fun i => r i

noncomputable def factorsPoly5 (R : Finset Vec5) : MvPolynomial (Fin 5) ℤ :=
  ∏ c ∈ R, ∑ i : Fin 5, C (c i) * X i

def Covers5 (R : Finset Vec5) (r : Vec5) :=
  ∀ c : Vec5, (∀ i, -1 ≤ c i ∧ c i ≤ 1) → (∃ i, c i ≠ 0) →
    (∑ i, c i * r i) % 32 = 0 → c ∈ R ∨ -c ∈ R

lemma congrSum5 (s : Finset (Fin 5)) (c x r : Vec5)
    (h : ∀ i, x i % 32 = r i % 32) :
    (∑ i ∈ s, c i * x i) % 32 = (∑ i ∈ s, c i * r i) % 32 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi, Int.add_emod, Int.add_emod (c i * r i),
        Int.mul_emod, Int.mul_emod (c i) (r i), h, ih]

lemma factorSound5 {R : Finset Vec5} {r x : Vec5} (cover : Covers5 R r)
    (res : ∀ i, x i % 32 = r i % 32) (hn : eval x (factorsPoly5 R) ≠ 0) :
    ∀ c : Vec5, (∀ i, -1 ≤ c i ∧ c i ≤ 1) → (∑ i, c i * x i) = 0 → ∀ i, c i = 0 := by
  have nz : ∀ c ∈ R, (∑ i, c i * x i) ≠ 0 := by
    intro c hc h
    apply hn
    rw [factorsPoly5, eval_prod]
    apply prod_eq_zero hc
    simpa only [eval_sum, map_mul, eval_C, eval_X] using h
  intro c hc eq i
  by_contra hne
  have z : (∑ j, c j * r j) % 32 = 0 := by
    rw [← congrSum5 univ c x r res, eq]; decide
  rcases cover c hc ⟨i, hne⟩ z with h | h
  · exact nz c h eq
  · apply nz (-c) h
    simp only [Pi.neg_apply, neg_mul, sum_neg_distrib, eq, neg_zero]

lemma degreeBound5 (R : Finset Vec5) : (factorsPoly5 R).totalDegree ≤ R.card := by
  unfold factorsPoly5
  refine (totalDegree_finset_prod _ _).trans ?_
  calc
    _ ≤ ∑ _c ∈ R, (1 : ℕ) := by
      apply Finset.sum_le_sum; intro c _
      apply (totalDegree_finset_sum _ _).trans
      apply Finset.sup_le; intro i _
      apply (totalDegree_mul _ _).trans
      rw [totalDegree_C, totalDegree_X, zero_add]
    _ = R.card := by simp

lemma coeffStep5 (R : Finset Vec5) (c : Vec5) (hc : c ∉ R) (t : Fin 5 →₀ ℕ) :
    (factorsPoly5 (insert c R)).coeff t =
      ∑ i : Fin 5, c i * (if i ∈ t.support then
        (factorsPoly5 R).coeff (t - Finsupp.single i 1) else 0) := by
  unfold factorsPoly5
  rw [prod_insert hc, Finset.sum_mul, coeff_sum]
  apply sum_congr rfl; intro i _
  rw [mul_assoc, coeff_C_mul, coeff_X_mul']

theorem polyCase5 {A : Finset ℕ} (u : ℤ) (R : Finset Vec5) (r : Vec5)
    (S : Fin 5 → Finset ℤ)
    (grid : ∀ i, ∀ z ∈ S i, (∃ a ∈ A, liftOdd32 u a = z) ∧ z % 32 = r i % 32)
    (cover : Covers5 R r) (t : Fin 5 →₀ ℕ)
    (coef : (factorsPoly5 R).coeff t ≠ 0)
    (degree : R.card = t.degree)
    (bounds : ∀ i, t i < (S i).card) : Goal5 A := by
  have deg : (factorsPoly5 R).totalDegree = t.degree :=
    le_antisymm ((degreeBound5 R).trans degree.le) (le_totalDegree (mem_support_iff.mpr coef))
  obtain ⟨x, hx, hn⟩ := combinatorial_nullstellensatz_exists_eval_nonzero _ t coef deg S bounds
  have H := factorSound5 cover (x := x) (fun i => (grid i _ (hx i)).2) hn
  have ex : ∀ i, ∃ a ∈ A, liftOdd32 u a = x i := fun i => (grid i _ (hx i)).1
  choose b hb eb using ex
  have inj : Function.Injective b := by
    intro i j e
    by_contra h
    let c : Vec5 := fun k => (if i = k then 1 else 0) - (if j = k then 1 else 0)
    have bound : ∀ k, -1 ≤ c k ∧ c k ≤ 1 := by intro k; dsimp [c]; split <;> split <;> decide
    have s : (∑ k, c k * x k) = 0 := by simp [c, sub_mul, ite_mul, sum_sub_distrib, ← eb, e]
    have := H c bound s i
    simp [c, Ne.symm h] at this
  have sub : univ.image b ⊆ A := by
    intro a ha; obtain ⟨i, _, rfl⟩ := mem_image.mp ha; exact hb i
  apply back5 sub (by rw [card_image_of_injective _ inj]; simp)
  apply scaleTransfer u
  apply signTransfer (g := liftOdd32 u) _ (fun i _ => liftSigns32 u i)
  rw [free_iff]
  intro c hc he a ha
  rw [sum_image inj.injOn] at he
  simp only [eb] at he
  obtain ⟨i, _, rfl⟩ := mem_image.mp ha
  exact H (fun k => c (b k)) (fun k => hc _ (mem_image_of_mem _ (mem_univ k))) he i

def recCoeff5 : List Vec5 → (Fin 5 → ℕ) → ℤ
  | [], e => if ∀ i, e i = 0 then 1 else 0
  | c :: cs, e => ∑ i : Fin 5, c i * (if e i = 0 then 0 else
      recCoeff5 cs (fun j => e j - if i = j then 1 else 0))

theorem recCoeff5_correct (L : List Vec5) (h : L.Nodup) (t : Fin 5 →₀ ℕ) :
    recCoeff5 L t = (factorsPoly5 L.toFinset).coeff t := by
  induction L generalizing t with
  | nil =>
    simp only [recCoeff5, List.toFinset_nil, factorsPoly5, prod_empty, coeff_one]
    have : (∀ i : Fin 5, t i = 0) ↔ 0 = t := by
      constructor
      · intro h0; ext i; exact (h0 i).symm
      · intro h0 i; rw [← h0]; rfl
    split <;> split <;> simp_all
  | cons c cs ih =>
    have hnd := List.nodup_cons.mp h
    rw [List.toFinset_cons, coeffStep5 _ _ (by simpa using hnd.1)]
    simp only [recCoeff5]
    apply sum_congr rfl; intro i _
    by_cases h0 : t i = 0
    · have hi : i ∉ t.support := by simp [h0]
      simp [h0, hi]
    · have hi : i ∈ t.support := by simp [h0]
      simp only [h0, ↓reduceIte, hi]
      congr 1
      have heq : (fun j : Fin 5 => t j - if i = j then 1 else 0) =
          ⇑(t - Finsupp.single i (1 : ℕ)) := by
        funext j
        simp only [Finsupp.tsub_apply]
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij, Finsupp.single_eq_of_ne (Ne.symm hij)]
      rw [heq, ih hnd.2]

def fastCoeff5 : List Vec5 → ℕ → ℕ → ℕ → ℕ → ℕ → ℤ
  | [], a, b, c, d, e => if a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 then 1 else 0
  | v :: vs, a, b, c, d, e =>
    (if v 0 = 0 ∨ a = 0 then 0 else v 0 * fastCoeff5 vs (a-1) b c d e) +
    (if v 1 = 0 ∨ b = 0 then 0 else v 1 * fastCoeff5 vs a (b-1) c d e) +
    (if v 2 = 0 ∨ c = 0 then 0 else v 2 * fastCoeff5 vs a b (c-1) d e) +
    (if v 3 = 0 ∨ d = 0 then 0 else v 3 * fastCoeff5 vs a b c (d-1) e) +
    (if v 4 = 0 ∨ e = 0 then 0 else v 4 * fastCoeff5 vs a b c d (e-1))

theorem fastCoeff5_eq (L : List Vec5) (e : Fin 5 → ℕ) :
    fastCoeff5 L (e 0) (e 1) (e 2) (e 3) (e 4) = recCoeff5 L e := by
  induction L generalizing e with
  | nil =>
    simp only [fastCoeff5, recCoeff5]
    have hiff : (e 0 = 0 ∧ e 1 = 0 ∧ e 2 = 0 ∧ e 3 = 0 ∧ e 4 = 0) ↔ ∀ i : Fin 5, e i = 0 := by
      constructor
      · intro h i; fin_cases i <;> tauto
      · intro h; exact ⟨h 0, h 1, h 2, h 3, h 4⟩
    split <;> split <;> simp_all
  | cons v vs ih =>
    simp only [fastCoeff5, recCoeff5, Fin.sum_univ_five]
    have step (k : Fin 5) :
        (if v k = 0 ∨ e k = 0 then 0 else v k * recCoeff5 vs (fun j => e j - if k = j then 1 else 0)) =
        v k * (if e k = 0 then 0 else recCoeff5 vs (fun j => e j - if k = j then 1 else 0)) := by
      by_cases hv : v k = 0 <;> by_cases he : e k = 0 <;> simp [hv, he]
    have h0 : fastCoeff5 vs (e 0 - 1) (e 1) (e 2) (e 3) (e 4) =
        recCoeff5 vs (fun j => e j - if (0 : Fin 5) = j then 1 else 0) := by
      simpa using ih (fun j => e j - if (0 : Fin 5) = j then 1 else 0)
    have h1 : fastCoeff5 vs (e 0) (e 1 - 1) (e 2) (e 3) (e 4) =
        recCoeff5 vs (fun j => e j - if (1 : Fin 5) = j then 1 else 0) := by
      simpa using ih (fun j => e j - if (1 : Fin 5) = j then 1 else 0)
    have h2 : fastCoeff5 vs (e 0) (e 1) (e 2 - 1) (e 3) (e 4) =
        recCoeff5 vs (fun j => e j - if (2 : Fin 5) = j then 1 else 0) := by
      simpa using ih (fun j => e j - if (2 : Fin 5) = j then 1 else 0)
    have h3 : fastCoeff5 vs (e 0) (e 1) (e 2) (e 3 - 1) (e 4) =
        recCoeff5 vs (fun j => e j - if (3 : Fin 5) = j then 1 else 0) := by
      simpa using ih (fun j => e j - if (3 : Fin 5) = j then 1 else 0)
    have h4 : fastCoeff5 vs (e 0) (e 1) (e 2) (e 3) (e 4 - 1) =
        recCoeff5 vs (fun j => e j - if (4 : Fin 5) = j then 1 else 0) := by
      simpa using ih (fun j => e j - if (4 : Fin 5) = j then 1 else 0)
    rw [h0, h1, h2, h3, h4, step 0, step 1, step 2, step 3, step 4]

def Sufficient5 (r : Vec5) (e : Five) :=
  ∀ (A : Finset ℕ) (u : ℤ), (∀ i, e i < (bucket32 A u (r i)).card) → Goal5 A

def digits5 : List ℕ := [0, 1, 2]
def decode5 (a : ℕ) : ℤ := (a : ℤ) - 1

def natTest5 (L : List Vec5) (r : Five) : Bool :=
  digits5.all fun a => digits5.all fun b => digits5.all fun c =>
  digits5.all fun d => digits5.all fun e =>
    if (a*r 0 + (b*r 1 + (c*r 2 + (d*r 3 + e*r 4)))) % 32 =
        (r 0 + (r 1 + (r 2 + (r 3 + r 4)))) % 32 then
      let v : Vec5 := ![decode5 a, decode5 b, decode5 c, decode5 d, decode5 e]
      decide (∀ i, v i = 0) || L.any fun w =>
        decide (∀ i, v i = w i) || decide (∀ i, -v i = w i)
    else true

theorem natSound5 {L : List Vec5} {r : Five} (ok : natTest5 L r = true) :
    Covers5 L.toFinset (asInt5 r) := by
  intro v hv nz h
  let a : Five := fun i => (v i + 1).toNat
  have m (i : Fin 5) : a i ∈ digits5 := by
    have := hv i; simp only [a, digits5, List.mem_cons, List.not_mem_nil, or_false]; omega
  have av (i : Fin 5) : decode5 (a i) = v i := by have := hv i; unfold decode5 a; omega
  have prod (i : Fin 5) : v i * asInt5 r i = ((a i * r i : ℕ) : ℤ) - (r i : ℤ) := by
    rw [← av i]; simp [decode5, asInt5, sub_mul]
  simp_rw [prod] at h
  rw [sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum] at h
  have he : (∑ i, a i * r i) % 32 = (∑ i, r i) % 32 := by omega
  simp [Fin.sum_univ_succ] at he
  unfold natTest5 at ok
  simp only [List.all_eq_true] at ok
  specialize ok _ (m 0) _ (m 1) _ (m 2) _ (m 3) _ (m 4)
  have eq : (![v 0, v 1, v 2, v 3, v 4] : Vec5) = v := by funext i; fin_cases i <;> rfl
  simp only [av, eq, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at ok
  split at ok
  · simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at ok
    rcases ok with z | ⟨w, hw, p | p⟩
    · obtain ⟨i, hi⟩ := nz; exact (hi (z i)).elim
    · exact Or.inl (List.mem_toFinset.mpr ((funext p : v = w).symm ▸ hw))
    · exact Or.inr (List.mem_toFinset.mpr ((funext p : -v = w).symm ▸ hw))
  · rename_i hn; exact (hn (by simpa using he)).elim

theorem useNat5 {r : Five} {L : List Vec5} (cover : Covers5 L.toFinset (asInt5 r))
    (nd : L.Nodup) (e : Five)
    (len : L.length = ∑ i, e i) (nc : fastCoeff5 L (e 0) (e 1) (e 2) (e 3) (e 4) ≠ 0) :
    Sufficient5 (asInt5 r) e := by
  intro A u bounds
  let t : Fin 5 →₀ ℕ := Finsupp.equivFunOnFinite.symm e
  have et : ⇑t = e := Finsupp.equivFunOnFinite.apply_symm_apply e
  apply polyCase5 u L.toFinset (asInt5 r) (fun i => bucket32 A u (asInt5 r i)) _ cover t
  · rw [← recCoeff5_correct L nd, et, ← fastCoeff5_eq]; exact nc
  · rw [List.toFinset_card_of_nodup nd, len, Finsupp.degree, ← et]
    exact (sum_subset (subset_univ _) (fun i _ hi => Finsupp.not_mem_support_iff.mp hi)).symm
  · rw [et]; exact bounds
  · intro i z hz
    obtain ⟨hm, he⟩ := mem_filter.mp hz
    exact ⟨mem_image.mp hm, he⟩

#print axioms oneClass9
#print axioms useNat5
end H17Proof
