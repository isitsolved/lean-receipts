import CutBudget
import NoMiddle

/-!
Eliminating every candidate containing the middle degree R.
The cases distinguish the unique high degree, whose existence and
uniqueness are proved from the budget and the order bound.
-/
noncomputable section
namespace Prizmic.Candidate

variable (G : Candidate)

theorem unique_high (hm : G.has G.R) {y : ℕ} (hy : G.has y) (hy' : G.R < y) :
    ∀ b, G.has b → G.R < b → b=y := by
  intro b hb hb'
  obtain ⟨a,ha,ha',hne⟩ := G.near_low
  have h₀ := G.basic
  rcases lt_trichotomy b y with h|h|h
  · have := G.four_classes ha hm hb hy ha' hb' h
    omega
  · exact h
  · have := G.four_classes ha hm hy hb ha' hy' h
    omega

theorem impossible_high_two (hm : G.has G.R) (hy : G.has (G.R+2)) : False := by
  have hh := G.unique_high hm hy (by omega)
  have hr := G.basic
  have hn : ¬G.has (G.R+1) := fun h => by have := hh _ h (by omega); omega
  have hl := G.even_low_outside (by
    intro d hd hd'
    rcases hd'.eq_or_lt with h|h
    · omega
    · have := hh d hd h; omega)
  have hu := G.even_high_inside (fun d hd h => by have := hh d hd h; omega)
  have hc := G.cut_budget (u:=1/8) (v:=2/5) (.inr hn)
    (fun a ha h => low_one_cost G.large (by have := G.size ha; omega) h)
    (fun b hb h => high_two_cost G.large (by have := hh b hb h; omega))
  have hl' : (2:ℝ) ≤ boundary G.LS G.E := by exact_mod_cast hl
  have hu' : (2:ℝ) ≤ boundary G.HS G.E := by exact_mod_cast hu
  linarith only [hl',hu',hc]

theorem impossible_high_many (hm : G.has G.R) {y : ℕ}
    (hy : G.has y) (hy' : G.R+3 ≤ y) : False := by
  have hh := G.unique_high hm hy (by omega)
  have h₀ := G.basic
  have hr := G.large
  have hn : ¬G.has (G.R+1) := fun h => by have := hh _ h (by omega); omega
  have hl : G.has (G.R-1) := by
    by_contra hneg
    have hc := G.cut_budget (u:=1/2) (v:=4/5) (.inr hn)
      (fun a ha h => (low_two_cost G.large (by have := G.size ha; omega)
        (by have hne : a ≠ G.R-1 := fun e => hneg (e ▸ ha); omega)).le)
      (fun b hb h => high_three_cost G.large (by have := hh b hb h; omega))
    have hl' : (1:ℝ) ≤ boundary G.LS G.E := by exact_mod_cast G.cuts_pos.1
    have hu' : (1:ℝ) ≤ boundary G.HS G.E := by exact_mod_cast G.cuts_pos.2
    linarith only [hl',hu',hc]
  have hf : ∀ d, G.has d → (0:ℤ) ≤ (d:ℤ)+1-G.R := by
    intro d hd
    by_contra! hn
    obtain ⟨a,ha,ha',hnear⟩ := G.second_low hd (by omega)
    have := G.four_classes ha hl hm hy ha' (by omega) (by omega)
    omega
  have hs := G.two_classes hf hm hy (by omega)

  rw [G.mass_plus, show (G.R:ℤ)+1-G.R = 1 by omega] at hs
  have ht : (4:ℤ) ≤ (y:ℤ)+1-G.R := by omega
  have := mul_le_mul_of_nonneg_right ht (show (0:ℤ) ≤ (y:ℤ)+1 by omega)
  omega

theorem low_penalty {a : ℕ} (ha : G.has a) (ha' : a < G.R) :
    2*(G.R:ℤ) ≤ ((G.R:ℤ)+1-a)*(a+1) := by
  have hp : (0:ℤ) ≤ (a:ℤ)-1 := by have := G.size ha; omega
  have hq : (0:ℤ) ≤ (G.R:ℤ)-1-a := by omega
  linarith only [mul_nonneg hp hq]

theorem second_penalty {a : ℕ} (ha : G.has a) (ha' : a < G.R-1) :
    3*((G.R:ℤ)-1) ≤ ((G.R:ℤ)+1-a)*(a+1) := by
  have hp : (0:ℤ) ≤ (a:ℤ)-2 := by have := G.size ha; omega
  have hq : (0:ℤ) ≤ (G.R:ℤ)-2-a := by omega
  linarith only [mul_nonneg hp hq]

theorem impossible_high_one (hm : G.has G.R) (hy : G.has (G.R+1)) : False := by
  have hh := G.unique_high hm hy (by omega)
  have h₀ := G.basic
  have hr := G.large
  have hf : ∀ d, G.has d → (0:ℤ) ≤ (G.R:ℤ)+1-d := by
    intro d hd
    by_cases h : G.R < d
    · have := hh d hd h; omega
    · omega
  obtain ⟨a,ha,ha',hnear⟩ := G.near_low
  have h₁ := G.two_classes hf hm ha (by omega)

  rw [G.mass_minus, show (G.R:ℤ)+1-G.R = 1 by omega] at h₁
  have hp := G.low_penalty ha ha'
  have h₂ : (G.n:ℤ)+G.sigma ≤ 3*G.R+4 := by have := G.domain_data; omega
  have hu : ∀ d, G.has d → d < G.R → d=a := by
    intro d hd hd'
    by_contra! hne
    have hs := G.three_classes hf hm ha hd (by omega) (by omega) (by omega)

    rw [G.mass_minus,show (G.R:ℤ)+1-G.R = 1 by omega] at hs
    rcases lt_or_gt_of_ne hne with h|h
    · have := G.second_penalty hd (by omega)
      omega
    · have := G.second_penalty ha (by omega)
      have := G.low_penalty hd hd'
      omega
  by_cases h : a=G.R-1
  · have hf' : ∀ d, G.has d → (0:ℤ) ≤ (d:ℤ)+1-G.R := by
      intro d hd
      by_cases h' : d < G.R
      · have := hu d hd h'; omega
      · omega
    have hs := G.two_classes hf' hm hy (by omega)

    rw [G.mass_plus,show (G.R:ℤ)+1-G.R = 1 by omega,
      show ((G.R+1:ℕ):ℤ)+1-G.R = 2 by omega] at hs
    omega
  · have hn : ¬G.has (G.R-1) := fun h' => by have := hu _ h' (by omega); omega
    have hl := G.even_low_inside (fun d hd h' => by have := hu d hd h'; omega)
    have hc := G.cut_budget (u:=cost G.R a G.R) (v:=0) (.inl hn)
      (fun x hx h' => by rw [hu x hx h'])
      (fun y hy' h' => cost_nonneg _ (by omega) (by omega))
    have hl' : (2:ℝ) ≤ boundary G.LS G.E := by exact_mod_cast hl
    have hprice := low_two_cost G.large (by have := G.size ha; omega : 0 < a) (by omega)
    have hpos : 0 ≤ cost G.R a G.R := by linarith only [hprice]
    linarith only [hc,hprice,mul_le_mul_of_nonneg_right hl' hpos]

theorem middle_impossible : ¬G.has G.R := by
  intro hm
  obtain ⟨y,hy,hy'⟩ := G.has_high
  by_cases h : y=G.R+1
  · exact G.impossible_high_one hm (h ▸ hy)
  by_cases h' : y=G.R+2
  · exact G.impossible_high_two hm (h' ▸ hy)
  exact G.impossible_high_many hm hy (by omega)

end Prizmic.Candidate

namespace Prizmic
/-- In the full parameter ranges of Conjecture 35, for R ≥ 10,
every valid graph has at least the predicted index. Equality occurs
exactly in the specified two-degree family with two mixed edges. -/
theorem large_optimality {n m r s R : ℕ} {E : Edges}
    (h : (EvenRange n m r s ∧ R=r) ∨ (OddRange n m r s ∧ R=r+1))
    (hR : 10 ≤ R) (hv : Valid n m E) :
    predicted m R ≤ dso E ∧ (dso E = predicted m R ↔
      TwoClass n R E ∧ boundary (low R E (List.range n)) E = 2) := by
  have h₀ : dso E ≤ predicted m R → TwoClass n R E ∧ dso E = predicted m R := by
    intro hc
    let G : Candidate := ⟨n,m,r,s,R,E,h,hR,hv,hc⟩
    exact G.no_middle_optimality G.middle_impossible
  constructor
  · rcases le_total (predicted m R) (dso E) with hl|hl
    · exact hl
    · exact (h₀ hl).2.ge
  · constructor
    · intro he
      have ht := (h₀ he.le).1
      exact ⟨ht,(two_class_optimality h hv ht).2.mp he⟩
    · rintro ⟨ht,hb⟩
      exact (two_class_optimality h hv ht).2.mpr hb

end Prizmic
end

#print axioms Prizmic.large_optimality

