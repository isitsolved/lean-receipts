import B26.Fischer

/-!
Matrix coefficients of tensor powers. The letters are colors and the slots
are tensor factors. The two closure rules used for building the global
kernel are addition and pointwise multiplication.
-/
namespace B26.Color
open Finset MvPolynomial
open scoped ComplexConjugate
noncomputable section

variable {σ α β γ ι κ : Type} [DecidableEq σ]
variable [Fintype β] [Fintype γ] [Fintype ι] [Fintype κ]

abbrev Form (σ α : Type) := α → α → Poly σ

def words (f : α → β → ι → σ) (a : α → β → ℂ) : Form σ α :=
  fun u v => ∑ i, ∑ j, monomial (counts fun t => (f u i t, f v j t))
    (conj (a u i) * a v j)

inductive Represented : Form σ α → Prop where
  | atom {β ι : Type} [Fintype β] [Fintype ι]
      (f : α → β → ι → σ) (a : α → β → ℂ) : Represented (words f a)
  | add {K L : Form σ α} : Represented K → Represented L → Represented (K + L)

omit [DecidableEq σ] in
lemma Represented.pull {δ : Type} {K : Form σ α} (h : Represented K) (g : δ → α) :
    Represented (fun i j => K (g i) (g j)) := by
  induction h with
  | atom f a => exact .atom (fun i => f (g i)) (fun i => a (g i))
  | add _ _ p q => exact .add p q

lemma counts_cases {τ : Type} [DecidableEq τ] (f : ι → τ) (g : κ → τ) :
    counts (Sum.elim f g) = counts f + counts g := by
  simp [counts,Fintype.sum_sum_type]

lemma words_mul (f : α → β → ι → σ) (a : α → β → ℂ)
    (g : α → γ → κ → σ) (b : α → γ → ℂ) :
    words f a * words g b =
      words (fun x (i : β × γ) => Sum.elim (f x i.1) (g x i.2))
        (fun x i => a x i.1 * b x i.2) := by
  funext u v
  simp only [Pi.mul_apply, words, Fintype.sum_prod_type, sum_mul]
  simp only [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun j _ =>
    sum_congr rfl fun l _ => ?_
  have h : (fun s => (Sum.elim (f u i) (g u k) s, Sum.elim (f v j) (g v l) s)) =
      Sum.elim (fun t => (f u i t, f v j t)) (fun r => (g u k r, g v l r)) := by
    funext s; cases s <;> rfl
  rw [monomial_mul, h, counts_cases,map_mul (starRingEnd ℂ),mul_mul_mul_comm]

lemma Represented.mul {K L : Form σ α} (h : Represented K) (i : Represented L) :
    Represented (K * L) := by
  induction h with
  | atom f a =>
    induction i with
    | atom g b => rw [words_mul]; exact .atom _ _
    | add _ _ p q => rw [mul_add]; exact .add p q
  | add _ _ p q => rw [add_mul]; exact .add p q

omit [DecidableEq σ] in
lemma represented_one : Represented (1 : Form σ α) := by
  let f := fun (_ : α) (_ : Unit) (i : Empty) => (nomatch i : σ)
  suffices (1 : Form σ α) = words f (fun _ _ => 1) by rw [this]; exact .atom _ _
  funext u v; simp [words,counts]

lemma represented_prod {δ : Type} (s : Finset δ) (K : δ → Form σ α)
    (h : ∀ i ∈ s, Represented (K i)) :
    Represented (∏ i ∈ s, K i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty]; exact represented_one
  | @insert i s hi ih =>
    rw [prod_insert hi]
    exact (h i (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

def applyForm [Fintype α] (K : Form σ α) (a : α → ℂ) : Poly σ :=
  ∑ i, ∑ j, (conj (a i) * a j) • K i j

omit [DecidableEq σ] in
lemma applyForm_add [Fintype α] (K L : Form σ α) (a : α → ℂ) :
    applyForm (K+L) a = applyForm K a + applyForm L a := by
  simp [applyForm,smul_add,sum_add_distrib]

omit [DecidableEq σ] in
lemma applyForm_words [Fintype α] (f : α → β → ι → σ)
    (a : α → β → ℂ) (b : α → ℂ) :
    applyForm (words f a) b =
      kernel (fun x : α × β => f x.1 x.2) (fun x => b x.1 * a x.1 x.2) := by
  simp only [applyForm,words,kernel,smul_sum,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun j _ =>
    sum_congr rfl fun l _ => ?_
  rw [smul_monomial, smul_eq_mul,map_mul (starRingEnd ℂ),mul_mul_mul_comm]

theorem Represented.nonneg [Fintype σ] {δ : Type} [Fintype α] [Fintype δ]
    {K : Form σ α} {L : Form σ δ} (h : Represented K) (i : Represented L)
    (x : α → ℂ) (y : δ → ℂ) :
    0 ≤ (fischer (applyForm K x) (applyForm L y)).re := by
  classical
  induction h with
  | atom f a =>
    induction i with
    | atom g b =>
      rw [applyForm_words,applyForm_words]
      exact fischer_kernel_nonneg ..
    | add _ _ p q =>
      rw [applyForm_add,fischer_comm, fischer_add,fischer_comm _ (applyForm _ x),
        fischer_comm _ (applyForm _ x),Complex.add_re]
      exact add_nonneg p q
  | add _ _ p q =>
    rw [applyForm_add,fischer_add,Complex.add_re]
    exact add_nonneg p q

end
end B26.Color
