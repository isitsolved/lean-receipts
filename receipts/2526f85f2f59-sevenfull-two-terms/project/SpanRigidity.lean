import LargeJump

/-!
Rigidity when a candidate has at least two strict low-to-high edges.
The two edges exhaust the budget. Every other edge joins equal degrees,
and connectivity forces all vertices into the two standard classes.
-/
noncomputable section
namespace Prizmic

private def allowance (R : ℕ) (p : Edge) : ℝ :=
  1 / Real.sqrt 2 + (straddles R p.1 p.2 : ℝ) * g (R-1) (R+1)

private theorem sum_allowance (R : ℕ) (es : Edges) :
    (es.map (allowance R)).sum = (es.length:ℝ)/Real.sqrt 2 +
      ((es.map fun p => straddles R p.1 p.2).sum:ℝ) * g (R-1) (R+1) := by
  induction es with
  | nil => simp
  | cons p es ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    rw [ih,add_div]
    unfold allowance
    ring

private theorem tight_allowance (R : ℕ) (es : Edges)
    (hpos : ∀ p ∈ es, 0 < p.1 ∧ 0 < p.2) :
    (es.map (allowance R)).sum ≤ (es.map fun p => weight p.1 p.2).sum ∧
    ((es.map fun p => weight p.1 p.2).sum ≤ (es.map (allowance R)).sum →
      ∀ p ∈ es, weight p.1 p.2 = allowance R p) := by
  induction es with
  | nil => simp
  | cons p es ih =>
    obtain ⟨h₁,h₂⟩ := ih (fun q hq => hpos q (by simp [hq]))
    obtain ⟨ha,hb⟩ := hpos p (by simp)
    have h₃ : allowance R p ≤ weight p.1 p.2 := edge_lower R _ _ ha hb
    simp only [List.map_cons,List.sum_cons]
    refine ⟨add_le_add h₃ h₁, ?_⟩
    intro h q hq
    rcases List.mem_cons.mp hq with rfl|ht
    · linarith only [h,h₁,h₃]
    · exact h₂ (by linarith only [h,h₃]) q ht

private theorem edge_dichotomy {R n m : ℕ} {E : Edges} (hR : 10 ≤ R)
    (hv : Valid n m E) (hc : dso E ≤ predicted m R) (hs : 2 ≤ spans R E)
    {p : Edge} (hp : p ∈ ends E) :
    p.1 = p.2 ∨ (p.1 = R-1 ∧ p.2 = R+1) ∨ (p.2 = R-1 ∧ p.1 = R+1) := by
  by_cases he : straddles R p.1 p.2 = 1
  · exact .inr (permitted_span hR hv hc hp he)
  have hz : straddles R p.1 p.2 = 0 := by
    unfold straddles at he ⊢
    split <;> simp_all
  have h₁ : dso E ≤ ((ends E).map (allowance R)).sum := by
    rw [sum_allowance, show (ends E).length = m by simp [ends,hv.1]]
    have hg : 0 ≤ g (R-1) (R+1) := (g_strict (by omega)).le
    exact le_trans hc (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (by exact_mod_cast hs : (2:ℝ) ≤ spans R E) hg))
  have h₂ := (tight_allowance R (ends E) (fun _ h => ends_positive h)).2 h₁ p hp
  simp only [allowance,hz,Nat.cast_zero,zero_mul,add_zero] at h₂
  left
  rcases lt_trichotomy p.1 p.2 with h|h|h
  · have hh := g_strict h
    unfold g at hh
    linarith only [hh,h₂]
  · exact h
  · have hh := g_strict h
    unfold g at hh
    rw [weight_symm] at hh
    linarith only [hh,h₂]

theorem span_rigidity {R n m : ℕ} {E : Edges} (hR : 10 ≤ R)
    (hv : Valid n m E) (hc : dso E ≤ predicted m R) (hs : 2 ≤ spans R E) :
    TwoClass n R E ∧ dso E = predicted m R := by
  have hR' : 2 ≤ R := by omega
  refine ⟨?_, le_antisymm hc (at_least_two_spans hR' hv hs)⟩
  have hex : ∃ p ∈ ends E, straddles R p.1 p.2 = 1 := by
    by_contra! h
    have hz : spans R E = 0 := by
      unfold spans
      generalize ends E = es at h ⊢
      induction es with
      | nil => rfl
      | cons p es ih =>
        specialize ih (fun q hq => h q (by simp [hq]))
        have h' := h p (by simp)
        have hp : straddles R p.1 p.2 = 0 := by
          unfold straddles at h' ⊢
          split <;> simp_all
        simp [ih,hp]
    omega
  obtain ⟨p,hp,hjump⟩ := hex
  have hp' := permitted_span hR hv hc hp hjump
  obtain ⟨⟨x,y⟩,hxy,rfl⟩ := List.mem_map.mp hp
  dsimp only at hp'
  have hx : x < n := Nat.lt_trans (hv.2.2.1 _ hxy).1 (hv.2.2.1 _ hxy).2
  have hw : ∀ {u v : ℕ}, Walk E u v →
      ((degree E u = R-1 ∨ degree E u = R+1) ↔
       (degree E v = R-1 ∨ degree E v = R+1)) := by
    intro u v w
    induction w with
    | refl => exact Iff.rfl
    | rev _ ih => exact ih.symm
    | join _ _ ih jh => exact ih.trans jh
    | @edge a b he =>
      have hmem : (degree E a, degree E b) ∈ ends E :=
        List.mem_map.mpr ⟨(a,b),he,rfl⟩
      have hh := edge_dichotomy hR hv hc hs hmem
      dsimp only at hh
      omega
  intro v hv'
  exact (hw (hv.2.2.2 x hx v hv')).mp (by omega)

theorem span_optimality {n m R r s : ℕ} {E : Edges}
    (h : (EvenRange n m r s ∧ R=r) ∨ (OddRange n m r s ∧ R=r+1))
    (hR : 10 ≤ R) (hv : Valid n m E) (hs : 2 ≤ spans R E) :
    predicted m R ≤ dso E ∧ (dso E = predicted m R ↔
      TwoClass n R E ∧ boundary (low R E (List.range n)) E = 2) := by
  refine ⟨at_least_two_spans (by omega) hv hs,?_,?_⟩
  · intro he
    have ht := (span_rigidity hR hv he.le hs).1
    exact ⟨ht,(two_class_optimality h hv ht).2.mp he⟩
  · rintro ⟨ht,hb⟩
    exact (two_class_optimality h hv ht).2.mpr hb

end Prizmic
end

#print axioms Prizmic.span_optimality

