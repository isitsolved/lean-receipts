import DegreeGap
import SpanRigidity

/-! Classification when the degree R itself does not occur. -/

noncomputable section
namespace Prizmic.Candidate

variable (G : Candidate)

theorem no_middle_max (hm : ¬G.has G.R) : ∀ d, G.has d → d ≤ G.R+1 := by
  intro d hd
  by_contra! h
  obtain ⟨hl,hh⟩ := G.no_middle_near hm
  have hr := G.large
  have h₀ := G.basic
  have hf : ∀ a, G.has a → (0:ℤ) ≤ (a:ℤ)+1-G.R := by
    intro a ha
    by_contra! hneg
    obtain ⟨b,hb,hb',hnear⟩ := G.second_low ha (by omega)
    have := G.four_classes hb hl hh hd (by omega) (by omega) (by omega)
    omega
  have h₁ := G.two_classes hf hh hd (by omega)
  rw [G.mass_plus] at h₁
  have h₂ : (3:ℤ) ≤ (d:ℤ)+1-G.R := by omega
  have h₃ := mul_le_mul_of_nonneg_right h₂ (show (0:ℤ) ≤ (d:ℤ)+1 by omega)
  rw [show (((G.R+1:ℕ):ℤ)+1-G.R) = 2 by omega] at h₁
  omega

theorem no_middle_degrees (hm : ¬G.has G.R) :
    ∀ d, G.has d → d=G.R-2 ∨ d=G.R-1 ∨ d=G.R+1 := by
  intro d hd
  have hd' := G.no_middle_max hm d hd
  have hne : d ≠ G.R := fun h => hm (h ▸ hd)
  have hr := G.large
  by_contra! h
  have h₀ := G.basic
  have hf : ∀ a, G.has a → (0:ℤ) ≤ (G.R:ℤ)+1-a :=
    fun a ha => by have := G.no_middle_max hm a ha; omega
  have h₁ := G.two_classes hf (G.no_middle_near hm).1 hd (by omega)
  rw [G.mass_minus, show (G.R:ℤ)+1-((G.R-1:ℕ):ℤ) = 2 by omega] at h₁
  have h₃ : (0:ℤ) ≤ (d:ℤ)-3 := by have := G.size hd; omega
  have h₄ : (0:ℤ) ≤ (G.R:ℤ)-d-3 := by omega
  have h₅ : 4*((G.R:ℤ)-2) ≤ ((G.R:ℤ)+1-d)*(d+1) := by
    linarith only [mul_nonneg h₃ h₄]
  omega

theorem no_middle_sums (hm : ¬G.has G.R) :
    (G.n:ℤ)-G.sigma = 2*G.count (G.R-1) + 3*G.count (G.R-2) ∧
    (G.n:ℤ)+G.sigma = 2*G.count (G.R+1) + (-1)*G.count (G.R-2) := by
  have hr := G.large
  constructor
  · rw [← G.mass_minus,← G.mass_class,← G.mass_class,← G.mass_sum]
    apply G.mass_congr
    intro d hd
    have h := G.no_middle_degrees hm d hd
    split_ifs <;> omega
  · rw [← G.mass_plus,← G.mass_class,← G.mass_class,← G.mass_sum]
    apply G.mass_congr
    intro d hd
    have h := G.no_middle_degrees hm d hd
    split_ifs <;> omega

theorem no_middle_cut (hm : ¬G.has G.R) :
    boundary (degreeClass G.n (G.R+1) G.E) G.E = spans G.R G.E := by
  have hh : ∀ v < G.n, degree G.E v = G.R+1 ↔ G.R < degree G.E v := by
    intro v hv
    have := G.no_middle_max hm _ (G.occurs hv)
    omega
  have hn : ∀ v < G.n, degree G.E v ≠ G.R := by
    intro v hv e
    exact hm ⟨v,hv,e⟩
  have h : ∀ es : Edges, (∀ p ∈ es, p.1 < p.2 ∧ p.2 < G.n) →
      boundary (degreeClass G.n (G.R+1) G.E) es =
       (es.map fun p => straddles G.R (degree G.E p.1) (degree G.E p.2)).sum := by
    intro es
    induction es with
    | nil => exact fun _ => rfl
    | cons p es ih =>
      intro he
      obtain ⟨x,y⟩ := p
      obtain ⟨hxy,hy⟩ : x < y ∧ y < G.n := he (x,y) (by simp)
      have hx := Nat.lt_trans hxy hy
      specialize ih (fun p hp => he p (by simp [hp]))
      simp only [boundary,List.map_cons,List.sum_cons,ih,degreeClass_mem hx,
        degreeClass_mem hy,hh x hx,hh y hy,straddles]
      have h₁ := hn x hx
      have h₂ := hn y hy
      split_ifs <;> omega
  unfold spans ends
  rw [List.map_map]
  exact h G.E G.valid.2.2.1

theorem no_middle_two_spans (hm : ¬G.has G.R) : 2 ≤ spans G.R G.E := by
  rw [← G.no_middle_cut hm]
  let S := degreeClass G.n (G.R+1) G.E
  have hs : S.Nodup := List.Pairwise.filter _ List.nodup_range
  have hb : 0 < boundary S G.E := by
    apply Nat.pos_of_ne_zero
    intro h
    obtain ⟨hl,hh⟩ := G.no_middle_near hm
    obtain ⟨x,hx,hx'⟩ := hl
    obtain ⟨y,hy,hy'⟩ := hh
    have hxy := no_boundary_walk h (G.valid.2.2.2 x hx y hy)
    have hr := G.large
    change x ∈ degreeClass G.n (G.R+1) G.E ↔ y ∈ degreeClass G.n (G.R+1) G.E at hxy
    rw [degreeClass_mem hx,degreeClass_mem hy,hx',hy'] at hxy
    omega
  change 2 ≤ boundary S G.E
  by_contra! hlt
  have hp := boundary_parity hs G.valid.2.2.1
  have he : volume S G.E = (G.R+1)*G.count (G.R+1) := degreeClass_volume _ _ _
  rw [he,Nat.mul_mod,show (G.R+1)%2=1 by have := G.basic; omega,Nat.one_mul,
    Nat.mod_mod] at hp
  obtain ⟨h₁,h₂⟩ := G.no_middle_sums hm
  have hr := G.large
  have h₀ := G.basic
  have hl := (G.size (G.no_middle_near hm).1).2
  by_cases h₂' : G.has (G.R-2)
  · have hk := (G.size h₂').2
    omega
  · have hk := G.count_zero h₂'
    omega

theorem no_middle_optimality (hm : ¬G.has G.R) :
    TwoClass G.n G.R G.E ∧ dso G.E = predicted G.m G.R :=
  span_rigidity G.large G.valid G.budget (G.no_middle_two_spans hm)

end Prizmic.Candidate
end

#print axioms Prizmic.Candidate.no_middle_optimality

