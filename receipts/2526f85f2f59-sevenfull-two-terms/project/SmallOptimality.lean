import ScanSound
import ThreeProfile
import SmallTarget

/-! Sharpness and all equality cases for the finite parameter table. -/

noncomputable section
namespace Prizmic.Small

def Spec.wins (s : Spec) (E : Edges) :=
  if s.M=0 then TwoClass s.n s.R E ∧ boundary (low s.R E (List.range s.n)) E = 2
  else Profile s E

theorem Instance.exceptional_profile (G : Instance) (ht : G.s ∈ table) (hm : G.s.M ≠ 0)
    (hc : dso G.E ≤ G.s.value)
    (h : ∀ i, 1 ≤ i → i ≤ G.s.n →
       (G.mult i,G.cut (i+1)) = G.s.expected i) : Profile G.s G.E := by
  obtain ⟨_,_,hr,hn,hR,_⟩ := spec_facts ht
  have h₃ : Three G.s.n G.s.R G.E := by
    intro v hv
    have he := h _ (G.degree_pos hv) (G.degree_le v)
    have hp := G.mult_pos hv
    unfold Spec.expected at he
    split_ifs at he
    · omega
    · omega
    · omega
    · simp only [Prod.mk.injEq] at he; omega
  have hl := h (G.s.R-1) (by omega) (by omega)
  have hc' := h G.s.R (by omega) (by omega)
  have hh := h (G.s.R+1) (by omega) (by omega)
  rw [Spec.expected,if_pos (by omega : G.s.R-1+1 = G.s.R),Nat.sub_add_cancel (by omega)] at hl
  rw [Spec.expected,if_neg (by omega : ¬G.s.R+1=G.s.R),if_pos rfl] at hc'
  rw [Spec.expected,if_neg (by omega : ¬G.s.R+1+1=G.s.R),
    if_neg (by omega : ¬G.s.R+1=G.s.R),if_pos rfl] at hh
  simp only [Prod.mk.injEq] at hl hc' hh
  have ha : cutSize G.s.n G.E G.s.R = G.s.a := hl.2
  have hb : cutSize G.s.n G.E (G.s.R+1) = G.s.b := hc'.2
  refine ⟨h₃,hl.1,hc'.1,hh.1,ha,hb,?_⟩
  rw [Spec.value,if_neg hm,three_index (by omega : 2 ≤ G.s.R) G.valid h₃,ha,hb] at hc
  by_contra! hne
  have hp : (0:ℝ) < spans G.s.R G.E := by exact_mod_cast Nat.pos_of_ne_zero hne
  exact (not_lt_of_ge hc) (lt_add_of_pos_right _ (mul_pos hp (correction_pos hR)))

theorem wins_value {s : Spec} {r u : ℕ}
    (h : (EvenRange s.n s.m r u ∧ s.R=r) ∨ (OddRange s.n s.m r u ∧ s.R=r+1))
    {E : Edges} (hv : Valid s.n s.m E) (hw : s.wins E) : dso E = s.value := by
  unfold Spec.wins at hw
  unfold Spec.value
  split
  · next hm =>
    rw [if_pos hm] at hw
    exact (two_class_optimality h hv hw.1).2.mpr hw.2
  · next hm =>
    rw [if_neg hm] at hw
    have hr : 2 ≤ s.R := by unfold EvenRange OddRange at h; omega
    exact profile_value hr hv hw

theorem competitive {s : Spec} {r u : ℕ} (ht : s ∈ table)
    (h : (EvenRange s.n s.m r u ∧ s.R=r) ∨ (OddRange s.n s.m r u ∧ s.R=r+1))
    {E : Edges} (hv : Valid s.n s.m E) (hc : dso E ≤ s.value) : s.wins E := by
  obtain ⟨hn,hn',hr,_,_,_⟩ := spec_facts ht
  let G : Instance := ⟨s,E,hv,hn,hn',hr,value_budget ht hv hc⟩
  rcases G.alternatives ht with htwo|⟨hm,hprofile⟩
  · have h₂ := two_class_optimality h hv htwo
    by_cases hm : s.M=0
    · rw [Spec.wins,if_pos hm]
      rw [Spec.value,if_pos hm] at hc
      exact ⟨htwo,h₂.2.mp (le_antisymm hc h₂.1)⟩
    · exact False.elim ((value_strict ht hm).not_ge (h₂.1.trans hc))
  · have hn : s.M ≠ 0 := hm
    rw [Spec.wins,if_neg hn]
    exact G.exceptional_profile ht hm hc hprofile

theorem small_optimality {s : Spec} {r u : ℕ} (ht : s ∈ table)
    (h : (EvenRange s.n s.m r u ∧ s.R=r) ∨ (OddRange s.n s.m r u ∧ s.R=r+1)) :
    IsMinimum s.n s.m s.value ∧
      ∀ E, Valid s.n s.m E → (dso E = s.value ↔ s.wins E) := by
  have heq : ∀ E, Valid s.n s.m E → (dso E = s.value ↔ s.wins E) := by
    intro E hv
    exact ⟨fun he => competitive ht h hv he.le, wins_value h hv⟩
  refine ⟨⟨?_,?_⟩,heq⟩
  · intro E hv
    rcases le_total s.value (dso E) with hl|hl
    · exact hl
    · exact ((heq E hv).mpr (competitive ht h hv hl)).ge
  · unfold Spec.value
    split
    · obtain ⟨E,hv,_,_,he⟩ := standard_construction h
      exact ⟨E,hv,he⟩
    · next hm =>
      obtain ⟨E,hv,he,_⟩ := exceptional_exists ht hm
      exact ⟨E,hv,he⟩

end Prizmic.Small
end

#print axioms Prizmic.Small.small_optimality

