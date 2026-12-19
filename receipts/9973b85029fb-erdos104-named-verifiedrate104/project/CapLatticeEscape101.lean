import CapDiscrete101
import CapEscape101
/-!
# Uniform balanced lattices on actual connected windows
The tests here are precisely the two arithmetic small-mixed-mark inputs.
In the residue input the matrix, form and valuation are arbitrary after
the radius and characteristic cutoffs have been fixed.
-/
namespace CapLattice101
open CapVal101 Matrix CapBits101 CapRef101 CapDensity101 CapCluster101
  CapChosen101 CapMajority101 CapQuad101 CapEscape101 CapAD101 CapEntry101 Filter
noncomputable section
open Classical
variable {F ι:Type} [Field F] [Fintype ι]
  {ν:Code} {L M:Ref→Prop} {d D q K g:ℕ} {X:Ref→ι→F}
  {P:ℕ→Place F→Prop}

def SubTests (X:Ref→ι→F) (_D:ℕ) (χ:Ref→Prop) :=
  ∃U:Submodule F (ι→F),U≠⊤ ∧ χ=(fun a => X a∈U)

variable (H:Sample ν L M d q K)

include H in
theorem large_spanning (hs:Supported F ν M X)
    (hspan:Submodule.span F (X '' {a | L a ∧ col a=0})=⊤)
    (few:Quiet ν L M d (SubTests X)) :
    ∀ᶠ D:ℕ in atTop, (carriers ν L D).Nonempty ∧ Spanning X (carriers ν L D) := by
  filter_upwards [lower H,eventually_ge_atTop 1,actual_span H hs hspan few (Fintype.card ι)]
    with D hl hD hu
  rw [A,Finset.length_toList] at hl
  constructor
  · apply Finset.card_pos.mp
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,mul_zero] at hl
    omega
  intro S hsub hc
  have h₁ : S.toList ⊆ A ν L D :=
    fun _ hi => Finset.mem_toList.mpr (hsub (Finset.mem_toList.mp hi))
  have h₂ := hu S.toList (Finset.nodup_toList _) h₁ (by
    rw [A,Finset.length_toList,Finset.length_toList]; exact hc)
  simpa only [Finset.mem_toList,Finset.setOfPred_mem] using h₂

variable [DecidableEq ι]

def ResidueTests (P:ℕ→Place F→Prop) (X:Ref→ι→F) (_D p:ℕ) (χ:Ref→Prop) :=
  ∃v,P p v ∧ ∃(T:Matrix ι ι F) (f:ι→F),T.det≠0 ∧ primitive v f ∧ χ=inside v (act T X) f

include H in
theorem all_balanced_good (few:Joint ν L M d (ResidueTests P X)) (g:ℕ) :
    ∃D₀ p₀:ℕ,∀D≥D₀,∀p≥p₀,∀v,P p v → ∀T:Matrix ι ι F,T.det≠0 →
      Balanced v (act T X) (carriers ν L D) → Good v (act T X) (carriers ν L D) g := by
  obtain ⟨D₀,p₀,h⟩ := residue_escape H few g (Fintype.card ι)
  refine ⟨D₀,p₀,?_⟩
  intro D hD p hp v hv T hT hb f hf
  have h' := h D hD p hp (inside v (act T X) f) ⟨v,hv,T,f,hT,hf,rfl⟩
  rw [A,Finset.length_toList,pop_eq,pop_eq] at h'
  exact h' (hb f hf)

/-- Simultaneous smallness over all good-window comparisons uses only
one residue bound, and does not require jointly optimizing over places. -/
def RegularWindow (v:Place F) (X:Ref→ι→F) (ν:Code) (L:Ref→Prop) (D g:ℕ) :=
  (∃ T:Matrix ι ι F,T.det≠0 ∧ Balanced v (act T X) (carriers ν L D)) ∧
  (∀ T:Matrix ι ι F,T.det≠0 → Balanced v (act T X) (carriers ν L D) →
    Good v (act T X) (carriers ν L D) g)

include H in
theorem uniform [Nonempty ι] (hn:∀a,ID L a → X a≠0) (hs:Supported F ν M X)
    (hspan:Submodule.span F (X '' {a | L a ∧ col a=0})=⊤)
    (few:Quiet ν L M d (SubTests X)) (few':Joint ν L M d (ResidueTests P X))
    (hp:∀p v,P p v → ∃a:F,a≠0 ∧ 0<v.ord a) (g:ℕ) :
    ∃D₀ p₀:ℕ,∀D≥D₀,∀p≥p₀,∀v,P p v → RegularWindow v X ν L D g := by
  obtain ⟨D₁,h₁⟩ := eventually_atTop.mp (large_spanning H hs hspan few)
  obtain ⟨D₂,p₀,h₂⟩ := all_balanced_good H few' g
  refine ⟨max D₁ D₂,p₀,?_⟩
  intro D hD p hP v hv
  obtain ⟨hA,hS⟩ := h₁ D (le_of_max_le_left hD)
  exact ⟨discrete_balance (hp p v hv) hA (fun a ha =>
    hn a (A_mem H.core.lim (Finset.mem_toList.mpr ha))) hS,
    h₂ D (le_of_max_le_right hD) p hP v hv⟩

theorem RegularWindow.exists_good {v:Place F} (h:RegularWindow v X ν L D g) :
    ∃ T:Matrix ι ι F,T.det≠0 ∧ Good v (act T X) (carriers ν L D) g := by
  obtain ⟨T,hT,hb⟩ := h.1
  exact ⟨T,hT,h.2 T hT hb⟩

theorem joined_size {a b l t K:ℕ} (ha:D≤l*a) (hb:b≤K*(t*D)) :
    a+b≤(1+K*t*l)*a := by
  rw [Nat.add_mul,one_mul,Nat.mul_assoc (K*t),Nat.mul_assoc K]
  exact Nat.add_le_add_left (hb.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ha))) _

include H in
theorem upper_inner {D:ℕ} (hd:d≤D) : (carriers ν L D).card ≤ K*D := by
  have h : (A ν L D).length≤(B ν L d D).length :=
    A_nodup.length_le_of_subset (subset H.core.lim)
  rw [A,Finset.length_toList] at h
  exact h.trans (H.upper D hd)

include H in
theorem doubling :
    ∀ᶠ D:ℕ in atTop,∀m:ℕ,D≤m → m≤2*D →
      (carriers ν L D).card+(carriers ν L m).card ≤
        (1+K*2*CapEscape101.c d q)*(carriers ν L D).card := by
  filter_upwards [lower H,eventually_ge_atTop d] with D hl hd
  rw [A,Finset.length_toList] at hl
  intro m h₁ h₂
  exact joined_size hl ((upper_inner H (hd.trans h₁)).trans (Nat.mul_le_mul_left _ h₂))

variable [Nonempty ι]

def StableRange (v:Place F) (X:Ref→ι→F) (ν:Code) (L:Ref→Prop) (D₀ g:ℕ) :=
  (∀D≥D₀,RegularWindow v X ν L D g) ∧
  (∀D≥D₀,∀m≥D₀,∀T U:Matrix ι ι F,T.det≠0 → U.det≠0 →
    Good v (act T X) (carriers ν L D) g → Good v (act U X) (carriers ν L m) g →
    Compatible v T U)

theorem stable_of_local {v:Place F} {D₀:ℕ} (hν:Limit ν) (hn:∀a,ID L a → X a≠0)
    (hr:∀D≥D₀,RegularWindow v X ν L D g)
    (hc:∀D≥D₀,∀m:ℕ,D≤m → m≤D+1 →
      (carriers ν L D).card+(carriers ν L m).card ≤ g*(carriers ν L D).card) :
    StableRange v X ν L D₀ g := by
  have hstep : ∀D≥D₀,∀m:ℕ,D≤m → m≤D+1 → ∀T U:Matrix ι ι F,T.det≠0 → U.det≠0 →
      Good v (act T X) (carriers ν L D) g → Good v (act U X) (carriers ν L m) g →
      Compatible v T U := by
    intro D hd m hm hm' T U hT hU hA hB
    exact compatible hT hU (fun a ha => hn a (A_mem hν (Finset.mem_toList.mpr ha)))
      hA hB (carriers_mono hν hm) (hc D hd m hm hm')
  obtain ⟨T₀,ht₀,hg₀⟩ := (hr D₀ (le_refl _)).exists_good
  have base : ∀D≥D₀,∀T:Matrix ι ι F,T.det≠0 → Good v (act T X) (carriers ν L D) g →
      Compatible v T₀ T := by
    intro D hd
    induction D,hd using Nat.le_induction with
    | base =>
      intro T hT hA
      exact hstep D₀ (le_refl _) D₀ (le_refl _) (by omega) T₀ T ht₀ hT hg₀ hA
    | succ n hn ih =>
      intro T hT hA
      obtain ⟨U,hU,hB⟩ := (hr n hn).exists_good
      exact (ih U hU hB).trans (hstep n hn (n+1) (by omega) (le_refl _) U T hU hT hB hA)
  refine ⟨hr,?_⟩
  intro D hd m hm T U hT hU hA hB
  exact (base D hd T hT hA).symm.trans (base m hm U hU hB)

include H in
/-- Any two sufficiently large windows, however disparate, give
compatible valuations simultaneously for all sufficiently large p. -/
theorem uniform_stable (hn:∀a,ID L a → X a≠0) (hs:Supported F ν M X)
    (hspan:Submodule.span F (X '' {a | L a ∧ col a=0})=⊤)
    (few:Quiet ν L M d (SubTests X)) (few':Joint ν L M d (ResidueTests P X))
    (hp:∀p v,P p v → ∃a:F,a≠0 ∧ 0<v.ord a) (g:ℕ)
    (hg:1+K*2*CapEscape101.c d q≤g) :
    ∃D₀ p₀:ℕ,∀p≥p₀,∀v,P p v → StableRange v X ν L D₀ g := by
  obtain ⟨D₁,p₀,h₁⟩ := uniform H hn hs hspan few few' hp g
  obtain ⟨D₂,h₂⟩ := eventually_atTop.mp (doubling H)
  refine ⟨max (max D₁ D₂) 1,p₀,?_⟩
  intro p hP v hv
  apply stable_of_local H.core.lim hn (fun D hD => h₁ D (by omega) p hP v hv)
  intro D hD m hm hm'
  exact (h₂ D (by omega) m hm (by omega)).trans (Nat.mul_le_mul_right _ hg)

end
end CapLattice101
