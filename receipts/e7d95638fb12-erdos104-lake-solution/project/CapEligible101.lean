import CapClear101
import CapFixedPlace101
/-!
# Every retained mark has some finite eligibility cutoff

Fix a configuration rather than its equivalence class. After fixing one
sufficiently large radius, the identity reduction is good at this radius
for all sufficiently large primes, and separates the given mark. The same
conclusion at all larger radii follows through compatible normalizations.
Only the two integers in the resulting event need to recur.
-/
namespace CapLattice101
open CapVal101 Matrix CapBits101 CapRef101 CapDensity101 CapCluster101
  CapChosen101 CapMajority101 CapQuad101 CapEscape101 CapAD101 CapEntry101 Filter
  CapFoot101 CapSquare101 CapRoutes101 CapChart101
noncomputable section
open Classical
variable {F ι:Type} [Field F] [Fintype ι]
  {ν:Code} {L M:Ref→Prop} {d D q K g c m p₀:ℕ} {P:ℕ→Place F→Prop}
  {p:Ref} {v:Place F} {X:Ref→ι→F}

def DistinctDiagram (L:Ref→Prop) (X:Ref→ι→F) :=
  ∀a,ID L a → ∀b,ID L b → a≠b → ∃i j,X a i*X b j-X a j*X b i≠0

variable (H:Sample ν L M d q K)

omit [Fintype ι] in
include H in
theorem eventual_rich (hs:Supported F ν M X)
    (hspan:Submodule.span F (X '' {a | L a ∧ col a=0})=⊤)
    (few:Quiet ν L M d (SubTests X)) (g:ℕ) :
    ∀ᶠ D:ℕ in atTop, RichSpan X (carriers ν L D) g := by
  filter_upwards [actual_span H hs hspan few g] with D h
  intro S hsub hc
  have h₁ : S.toList ⊆ A ν L D :=
    fun _ hi => Finset.mem_toList.mpr (hsub (Finset.mem_toList.mp hi))
  have h₂ := h S.toList (Finset.nodup_toList _) h₁ (by
    rw [A,Finset.length_toList,Finset.length_toList]; exact hc)
  simpa only [Finset.mem_toList,Finset.setOfPred_mem] using h₂

include H in
theorem fixed_diagram (hu:AlmostUnit P) (hd:DistinctDiagram L X)
    (hp:M p) (hD:∀i,corner ν p i∈carriers ν L D) (hr:RichSpan X (carriers ν L D) g) :
    ∀ᶠ l:ℕ in atTop,∀v,P l v → Good v X (carriers ν L D) g ∧ SplitFour v X (corner ν p) := by
  have hID : ∀a∈carriers ν L D,ID L a :=
    fun a ha => A_mem H.core.lim (Finset.mem_toList.mpr ha)
  have hh := hu.pairs (I:=carriers ν L D) (X:=X)
    (fun a ha b hb => hd a (hID a ha) b (hID b hb))
  filter_upwards [hu.good hr,hh] with l hg hm
  intro v hv
  refine ⟨hg v hv,?_⟩
  intro i j hij
  exact hm _ (hD i) _ (hD j)
    (fun h => hij (corner_inj H.core.lim (H.core.mark p hp) h)) v hv

variable [DecidableEq ι]

include H in
theorem stable_clear {D₀:ℕ} (hn:∀a,ID L a → X a≠0)
    (hr:StableRange v X ν L D₀ g) (hm:D₀≤m) (hd:m≤D)
    (h₀:Good v X (carriers ν L m) g) (hs:SplitFour v X (corner ν p)) (hp:M p) :
    Clear v X (carriers ν L D) g (corner ν p) := by
  obtain ⟨T,hT,hG⟩ := (hr.1 D (hm.trans hd)).exists_good
  have hI : (1:Matrix ι ι F).det≠0 := by rw [Matrix.det_one];exact one_ne_zero
  have he : act (1:Matrix ι ι F) X=X := funext fun a => one_mulVec (X a)
  have hc := hr.2 m hm D (hm.trans hd) 1 T hI hT (by rw [he];exact h₀) hG
  have hNZ : ∀i,X (corner ν p i)≠0 := fun i => hn _ ⟨(H.core.edge hp i).1,(H.core.edge hp i).2.1⟩
  refine ⟨T,hT,hG,?_⟩
  intro i j hij
  have hsep := hc.separated hI hT (hNZ i) (hNZ j)
  rw [one_mulVec,one_mulVec] at hsep
  exact hsep.mp (hs i j hij)

variable [Nonempty ι]

include H in
/-- Arithmetic hypotheses are exactly the two sparse mixed-test inputs,
plus the ordinary nontriviality and finite support of the family of places. -/
theorem eligible (hn:∀a,ID L a → X a≠0) (hd:DistinctDiagram L X)
    (hs:Supported F ν M X)
    (hspan:Submodule.span F (X '' {a | L a ∧ col a=0})=⊤)
    (few:Quiet ν L M d (SubTests X)) (few':Joint ν L M d (ResidueTests P X))
    (hv:∀l v,P l v → ∃a:F,a≠0 ∧ 0<v.ord a) (hu:AlmostUnit P)
    (hp:M p) (g:ℕ) : ∃m p₀:ℕ,Eligible P X ν L g (CapEscape101.c d q) m p₀ p := by
  let g' := max g (1+K*2*CapEscape101.c d q)
  obtain ⟨D₀,l₀,h₀⟩ := uniform_stable H hn hs hspan few few' hv g' (le_max_right _ _)
  obtain ⟨D₁,h₁⟩ := eventually_atTop.mp (eventual_rich H hs hspan few g')
  obtain ⟨D₂,h₂⟩ := eventually_atTop.mp (lower H)
  obtain ⟨D₃,h₃⟩ := eventually_atTop.mp (H.core.eventual_mark H.large hp)
  let m := max (max D₀ D₁) (max D₂ D₃)
  have hm₀ : D₀≤m := by unfold m;omega
  have hm₁ : D₁≤m := by unfold m;omega
  have hm₂ : D₂≤m := by unfold m;omega
  have hm₃ : D₃≤m := by unfold m;omega
  have hall := (H.core.mem_inner.mp (h₃ m hm₃)).2.2
  obtain ⟨l₁,hf⟩ := eventually_atTop.mp (fixed_diagram H hu hd hp hall (h₁ _ hm₁))
  refine ⟨m,max l₀ l₁,?_⟩
  intro D hD
  refine ⟨h₂ _ (hm₂.trans hD),fun i => Finset.mem_toList.mpr (carriers_mono H.core.lim hD (hall i)),?_⟩
  intro l hl v hP
  obtain ⟨hG,hS⟩ := hf l (le_of_max_le_right hl) v hP
  have hR := h₀ l (le_of_max_le_left hl) v hP
  exact (stable_clear H hn hR hm₀ hD hG hS hp).weaken (le_max_left _ _)

end
end CapLattice101
