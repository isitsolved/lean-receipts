import CapChosen101
import CapMajority101
/-!
# Uniform escape from sparse mixed-mark tests

Everything before the two small-mixed-mark hypotheses is obtained from
a genuine connected finite sample. The hypotheses are kept explicit;
they are arithmetic, not supplied by stationarity. The characteristic
cutoff in residue escape is independent of the window radius.
-/
namespace CapEscape101
open CapAD101 CapVal101 CapBits101 CapRef101 CapEntry101 CapCluster101
  CapChart101 CapQuad101 CapDensity101 CapChosen101 CapMajority101 Filter
noncomputable section
open Classical
universe w
variable {ν:Code} {L M χ:Ref→Prop} {q d D e k r g K:ℕ} {a b p u:Ref}

/-- The conversion constant between radius and inner population. -/
def c (d q:ℕ) := 2*d*q

variable (H:Sample ν L M d q K)

include H in
theorem lower :
    ∀ᶠ D:ℕ in atTop, D≤c d q*(A ν L D).length := by
  obtain ⟨p,hp⟩ := H.nonempty
  filter_upwards [H.core.roles H.large hp .A] with D h
  rw [A,Finset.length_toList]
  exact h.trans (Nat.mul_le_mul_left _ (Finset.card_filter_le _ _))

include H in
theorem actual_outside :
    ∀ᶠ D:ℕ in atTop, ∀χ:Ref→Prop,Actual ν L M χ →
      D≤c d q*pop (A ν L D) (fun x => ¬χ x) := by
  obtain ⟨s,_,hs,hg⟩ := H.generated
  exact outside H.core H.large hs hg

include H in
/-- The quantitative implication is useful even when a sparse estimate
is only available on a chosen subsequence. -/
theorem majority_bound (g:ℕ) :
    ∃k:ℕ,∀ᶠ D:ℕ in atTop,
      ∀(ι:Type w) (f:Ref→ι),
      k*pop (quads ν L M d D) (fun e => ¬agrees f e)<D^2 →
        ∃i:ι,g*pop (A ν L D) (fun x => f x≠i)<D := by
  obtain ⟨k,hk⟩ := H.quad_robust (3*c d q+g)
  refine ⟨k,?_⟩
  filter_upwards [lower H,hk,eventually_ge_atTop 1] with D hl hcut hd ι f hbad
  have h3 : 3*D ≤ (3*c d q+g)*(A ν L D).length := by
    rw [Nat.add_mul,Nat.mul_assoc]
    exact le_trans (Nat.mul_le_mul_left _ hl) (Nat.le_add_right _ _)
  obtain ⟨i,hi⟩ := finite_majority hd h3 hcut hbad
  exact ⟨i,lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_add_left g _)) hi⟩

include H in
theorem after_drop (g:ℕ) :
    ∃k:ℕ,∀ᶠ D:ℕ in atTop,
      ∀(drop:Quad Ref→Prop),k*pop (quads ν L M d D) drop<D^2 →
      ∀(ι:Type w) (f:Ref→ι),
        (∀e∈quads ν L M d D,¬drop e → agrees f e) →
          ∃i:ι,g*pop (A ν L D) (fun x => f x≠i)<D := by
  obtain ⟨k,hk⟩ := majority_bound.{w} H g
  refine ⟨k,?_⟩
  filter_upwards [hk] with D hD drop hf ι f h
  apply hD ι f
  apply lt_of_le_of_lt _ hf
  apply Nat.mul_le_mul_left
  apply pop_mono
  intro e he hne
  by_contra h'
  exact hne (h e he h')

/-- Numeric form of the single-place mixed-mark hypothesis. A family
may include *all* transformed tests; no diagonal enumeration is used. -/
def Quiet (ν:Code) (L M:Ref→Prop) (d:ℕ) (P:ℕ→(Ref→Prop)→Prop) :=
  ∀h:ℕ,∀ᶠ D:ℕ in atTop,∀χ:Ref→Prop,P D χ →
    h*pop (quads ν L M d D) (fun e => mixed e χ) < D^2

def Joint (ν:Code) (L M:Ref→Prop) (d:ℕ) (P:ℕ→ℕ→(Ref→Prop)→Prop) :=
  ∀h:ℕ,∃D₀ p₀:ℕ,∀D≥D₀,∀p≥p₀,∀χ:Ref→Prop,P D p χ →
    h*pop (quads ν L M d D) (fun e => mixed e χ) < D^2

include H in
theorem threshold (g r:ℕ) :
    ∃k:ℕ,∀ᶠ D:ℕ in atTop,∀χ:Ref→Prop,
      D≤r*pop (A ν L D) (fun x => ¬χ x) →
      k*pop (quads ν L M d D) (fun e => mixed e χ) < D^2 →
      g*pop (A ν L D) χ < (A ν L D).length := by
  obtain ⟨k,hk⟩ := H.quad_robust (c d q*g+r)
  refine ⟨k,?_⟩
  filter_upwards [lower H,hk] with D hl hcut χ hout hbad
  by_contra! h
  have h₁ := hl.trans (Nat.mul_le_mul_left (c d q) h)
  rw [←Nat.mul_assoc] at h₁
  exact not_le_of_gt hbad (hcut χ
    (h₁.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
    (hout.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))))

include H in
theorem actual_escape {P:ℕ→(Ref→Prop)→Prop}
    (few:Quiet ν L M d P) (g:ℕ) :
    ∀ᶠ D:ℕ in atTop, ∀χ:Ref→Prop,P D χ → Actual ν L M χ →
      g*pop (A ν L D) χ < (A ν L D).length := by
  obtain ⟨k,hk⟩ := threshold H g (c d q)
  filter_upwards [hk,actual_outside H,few k] with D hcut ho hsmall χ hp hχ
  exact hcut χ (ho χ hχ) (hsmall χ hp)

include H in
theorem residue_escape {P:ℕ→ℕ→(Ref→Prop)→Prop}
    (few:Joint ν L M d P) (g r:ℕ) :
    ∃D₀ p₀:ℕ,∀D≥D₀,∀p≥p₀,∀χ:Ref→Prop,P D p χ →
      (A ν L D).length ≤ r*pop (A ν L D) (fun x => ¬χ x) →
      g*pop (A ν L D) χ < (A ν L D).length := by
  obtain ⟨k,hk⟩ := threshold H g (c d q*r)
  obtain ⟨D₀,p₀,h₀⟩ := few k
  obtain ⟨D₁,h₁⟩ := eventually_atTop.1 (hk.and (lower H))
  refine ⟨D₀+D₁,p₀,?_⟩
  intro D hD p hp χ hx ho
  obtain ⟨hcut,hl⟩ := h₁ D (by omega)
  apply hcut χ _ (h₀ D (by omega) p hp χ hx)
  rw [Nat.mul_assoc]
  exact hl.trans (Nat.mul_le_mul_left _ ho)

include H in
theorem actual_subspaces {F W:Type*} [Field F] [AddCommGroup W] [Module F W]
    {X:Ref→W} (hs:Supported F ν M X)
    (hspan:Submodule.span F (X '' {a | L a ∧ col a=0})=⊤)
    (few:Quiet ν L M d (fun _ χ =>
      ∃U:Submodule F W, U≠⊤ ∧ χ=(fun a => X a∈U))) (g:ℕ) :
    ∀ᶠ D:ℕ in atTop, ∀U:Submodule F W,U≠⊤ →
      g*pop (A ν L D) (fun a => X a∈U) < (A ν L D).length := by
  filter_upwards [actual_escape H few g] with D hD U hU
  exact hD _ ⟨U,hU,rfl⟩ (actual_submodule hs hspan hU)

include H in
theorem actual_span {F W:Type*} [Field F] [AddCommGroup W] [Module F W]
    {X:Ref→W} (hs:Supported F ν M X)
    (hspan:Submodule.span F (X '' {a | L a ∧ col a=0})=⊤)
    (few:Quiet ν L M d (fun _ χ =>
      ∃U:Submodule F W, U≠⊤ ∧ χ=(fun a => X a∈U))) (g:ℕ) :
    ∀ᶠ D:ℕ in atTop, ∀s:List Ref, s.Nodup → s⊆A ν L D →
      (A ν L D).length≤g*s.length → Submodule.span F (X '' {a | a∈s})=⊤ := by
  filter_upwards [actual_subspaces H hs hspan few g] with D hD s hn hsub hlarge
  by_contra h
  let U := Submodule.span F (X '' {a | a∈s})
  have hce : s.length≤pop (A ν L D) (fun a => X a∈U) := by
    have he : pop s (fun a => X a∈U) = s.length :=
      pop_all (fun a ha => Submodule.subset_span ⟨a,ha,rfl⟩)
    rw [←he]
    exact mass_subset hn (fun _ ha => hsub ha) _
  exact not_le_of_gt (hD U h) (hlarge.trans (Nat.mul_le_mul_left _ hce))

end
end CapEscape101

