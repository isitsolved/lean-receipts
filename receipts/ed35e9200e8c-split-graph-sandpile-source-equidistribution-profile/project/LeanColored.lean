import LeanProfile

/-! The summands of the wave-profile identity, indexed without multiplicity
by all two-colour refinements of the given wave profile. -/
noncomputable section
open Finset SandpileAlgebra
open scoped BigOperators

namespace SplitSandpile

def refinements : List ℕ → Finset (List (ℕ × ℕ))
  | [] => {[]}
  | w :: ws => (range (w+1)).biUnion fun p =>
      (refinements ws).image (List.cons (p,w-p))

theorem mem_refinements (cs : List (ℕ × ℕ)) (ws : List ℕ) :
    cs ∈ refinements ws ↔ cs.map (fun c => c.1+c.2) = ws := by
  induction ws generalizing cs with
  | nil => simp [refinements]
  | cons w ws ih =>
    cases cs with
    | nil => simp [refinements]
    | cons c cs =>
      obtain ⟨p,b⟩ := c
      constructor
      · intro h
        obtain ⟨k,hk,r,hr,he⟩ := by simpa only [refinements, Finset.mem_biUnion,
          Finset.mem_image] using h
        obtain ⟨hpair,hr'⟩ := List.cons.inj he
        obtain ⟨hk',hb⟩ := Prod.mk.inj hpair
        subst k
        subst r
        have hle : p ≤ w := by simpa using hk
        simp [ih cs |>.mp hr, show p+b=w by omega]
      · intro h
        obtain ⟨hs,ht⟩ := List.cons.inj h
        change p+b=w at hs
        refine mem_biUnion.mpr ⟨p, mem_range.mpr (by omega), mem_image.mpr ⟨cs, (ih cs).mpr ht, ?_⟩⟩
        simp [show w-p=b by omega]

lemma sum_refinements (w : ℕ) (ws : List ℕ) (f : List (ℕ × ℕ) → ℝ) :
    (∑ c ∈ refinements (w::ws), f c) =
      ∑ p ∈ range (w+1), ∑ c ∈ refinements ws, f ((p,w-p)::c) := by
  rw [refinements, sum_biUnion]
  · apply sum_congr rfl
    intro p _
    apply sum_image
    exact fun _ _ _ _ h => (List.cons.inj h).2
  · intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro c hi hj
    obtain ⟨s, _, hsi⟩ := mem_image.mp hi
    obtain ⟨t, _, htj⟩ := mem_image.mp hj
    exact hij (congrArg Prod.fst (List.cons.inj (hsi.trans htj.symm)).1)

def fixedCT (q x : ℝ) (first : Bool) (u : ℕ) : List (ℕ × ℕ) → ℝ
  | [] => 1
  | (p,b)::cs => ctIntervals q x first u p b * fixedCT q x false (p+b) cs

def fixedIT (q x : ℝ) (h : ℕ) : List (ℕ × ℕ) → ℝ
  | [] => 1
  | (p,b)::cs => itIntervals q x h p b * fixedIT q x p cs

theorem ctFrom_eq_sum (q x : ℝ) (first : Bool) (u : ℕ) (ws : List ℕ) :
    ctFrom q x first u ws = ∑ c ∈ refinements ws, fixedCT q x first u c := by
  induction ws generalizing first u with
  | nil => simp [ctFrom, refinements, fixedCT]
  | cons w ws ih =>
    rw [ctFrom, sum_refinements]
    apply sum_congr rfl
    intro p hp
    have he : p + (w-p) = w := by have := mem_range.mp hp; omega
    simp only [fixedCT, he, ←mul_sum, ih false w]

theorem itFrom_eq_sum (q x : ℝ) (h : ℕ) (ws : List ℕ) :
    itFrom q x h ws = ∑ c ∈ refinements ws, fixedIT q x h c := by
  induction ws generalizing h with
  | nil => simp [itFrom, refinements, fixedIT]
  | cons w ws ih =>
    rw [itFrom, sum_refinements]
    apply sum_congr rfl
    intro p _
    simp only [fixedIT, ←mul_sum, ih p]

theorem colored_profile_identity {q : ℝ} (hq : 1 < q) (x : ℝ)
    (ws : List ℕ) (hw : ∀ j ∈ ws, 0 < j) :
    (∑ c ∈ refinements ws, fixedCT q x true 1 c) =
      ∑ c ∈ refinements ws, fixedIT q x 1 c := by
  rw [←ctFrom_eq_sum, ←itFrom_eq_sum]
  exact fixed_profile_identity hq x ws hw



def cliqueCount (c : List (ℕ × ℕ)) : ℕ := (c.map Prod.fst).sum

lemma fixedCT_x (q x : ℝ) (first : Bool) (u : ℕ) (cs : List (ℕ × ℕ)) :
    fixedCT q x first u cs = x^(cliqueCount cs) * fixedCT q 1 first u cs := by
  induction cs generalizing first u with
  | nil => simp [fixedCT, cliqueCount]
  | cons c cs ih =>
    obtain ⟨p,b⟩ := c
    simp only [fixedCT, ctIntervals, activeWeight, one_pow, one_mul, ih false (p+b),
      cliqueCount, List.map_cons, List.sum_cons, pow_add]
    ring

lemma fixedIT_x (q x : ℝ) (h : ℕ) (cs : List (ℕ × ℕ)) :
    fixedIT q x h cs = x^(cliqueCount cs) * fixedIT q 1 h cs := by
  induction cs generalizing h with
  | nil => simp [fixedIT, cliqueCount]
  | cons c cs ih =>
    obtain ⟨p,b⟩ := c
    simp only [fixedIT, itIntervals, activeWeight, one_pow, one_mul, ih p,
      cliqueCount, List.map_cons, List.sum_cons, pow_add]
    ring

/-- Extract one homogeneous component from an identity of weighted finite sums. -/
theorem homogeneous_sum_eq {ι : Type*} (S : Finset ι) (deg : ι → ℕ)
    (f g : ι → ℝ) (he : ∀ x : ℝ, ∑ i ∈ S, x^(deg i)*f i = ∑ i ∈ S, x^(deg i)*g i)
    (n : ℕ) : (∑ i ∈ S.filter (fun i => deg i = n), f i) =
      (∑ i ∈ S.filter (fun i => deg i = n), g i) := by
  classical
  let pol := fun (a : ι → ℝ) => ∑ i ∈ S, Polynomial.monomial (deg i) (a i)
  have hp : pol f = pol g := by
    apply Polynomial.funext
    intro x
    simpa [pol, Polynomial.eval_finsetSum, Polynomial.eval_monomial, mul_comm] using he x
  have hc := congrArg (fun p : Polynomial ℝ => p.coeff n) hp
  simpa [pol, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_filter,
    eq_comm] using hc

theorem colored_profile_clique_count {q : ℝ} (hq : 1 < q)
    (ws : List ℕ) (hw : ∀ j ∈ ws, 0 < j) (n : ℕ) :
    (∑ c ∈ (refinements ws).filter (fun c => cliqueCount c = n), fixedCT q 1 true 1 c) =
      ∑ c ∈ (refinements ws).filter (fun c => cliqueCount c = n), fixedIT q 1 1 c := by
  apply homogeneous_sum_eq
  intro x
  simpa only [fixedCT_x q x, fixedIT_x q x] using colored_profile_identity hq x ws hw

end SplitSandpile

