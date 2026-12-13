import CapCompatible101
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Finite
/-!
# A fixed configuration reduces well at all large places

Actual spanning of each large subfamily and distinctness of pairs give
simultaneous residue conclusions. The integrality check is only on a finite
number of constants; there is no uniform integrality assumption on a field.
-/
namespace CapLattice101
open CapVal101 Matrix Filter
noncomputable section
open Classical
variable {F ι α:Type} [Field F] [Fintype ι]
  {P:ℕ→Place F→Prop} {X:α→ι→F} {a b:α} {x y:ι→F}
  {I S:Finset α} {g:ℕ}

def AlmostUnit (P:ℕ→Place F→Prop) :=
  ∀a:F,a≠0 → ∀ᶠ p:ℕ in atTop,∀v,P p v → v.ord a=0

theorem AlmostUnit.integral (h:AlmostUnit P) (a:F) :
    ∀ᶠ p:ℕ in atTop,∀v,P p v → At v a 0 := by
  by_cases ha:a=0
  · exact Eventually.of_forall fun _ _ _ => .inl ha
  filter_upwards [h _ ha] with p hp
  exact fun v hv => .inr (hp v hv).ge

theorem AlmostUnit.nonneg (h:AlmostUnit P) (x:ι→F) :
    ∀ᶠ p:ℕ in atTop,∀v,P p v → 0≤height v x := by
  by_cases hx:x=0
  · exact Eventually.of_forall fun _ _ _ => by simp [height,hx]
  have hh : ∀ᶠ p:ℕ in atTop,∀i,∀v,P p v → At v (x i) 0 :=
    eventually_all.mpr (fun i => h.integral (x i))
  filter_upwards [hh] with p hp
  exact fun v hv => height_ge hx (fun i => hp i v hv)

theorem AlmostUnit.span (h:AlmostUnit P) (hx:x∈Submodule.span F (X '' (S:Set α))) :
    ∀ᶠ p:ℕ in atTop,∀v,P p v → ∀f:ι→F,(∀i∈S,inside v X f i) → At v (f ⬝ᵥ x) 1 := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i,hi,rfl⟩ := hy
    filter_upwards [h.nonneg (X i)] with p hp
    intro v hv f hf
    exact (show At v (f ⬝ᵥ X i) (height v (X i)+1) from hf i hi).lower
      (by have := hp v hv;omega)
  | zero =>
    apply Eventually.of_forall
    intro _ v _ f _
    rw [dotProduct_zero]
    exact At.zero _ _
  | add x y _ _ ih ih' =>
    filter_upwards [ih,ih'] with p hp hp'
    intro v hv f hf
    rw [dotProduct_add]
    exact (hp v hv f hf).add (hp' v hv f hf)
  | smul a x _ ih =>
    filter_upwards [ih,h.integral a] with p hp hp'
    intro v hv f hf
    rw [dotProduct_smul,smul_eq_mul]
    exact ((hp' v hv).mul (hp v hv f hf)).lower (by omega)

theorem AlmostUnit.outside (h:AlmostUnit P) (hx:Submodule.span F (X '' (S:Set α))=⊤) :
    ∀ᶠ p:ℕ in atTop,∀v,P p v → ∀f:ι→F,primitive v f → ¬∀i∈S,inside v X f i := by
  have hh : ∀ᶠ p:ℕ in atTop,∀j:ι,∀v,P p v → ∀f:ι→F,(∀i∈S,inside v X f i) →
      At v (f ⬝ᵥ Pi.single j 1) 1 :=
    eventually_all.mpr fun j => h.span (x:=Pi.single j 1) (by rw [hx];exact Submodule.mem_top)
  filter_upwards [hh] with p hp
  intro v hv f hf hAll
  obtain ⟨j,hj,he⟩ := hf.2
  have h₁ := hp j v hv f hAll
  rw [dotProduct_single_one] at h₁
  have := h₁.resolve_left hj
  omega

def RichSpan (X:α→ι→F) (I:Finset α) (g:ℕ) :=
  ∀S:Finset α,S⊆I → I.card≤g*S.card → Submodule.span F (X '' (S:Set α))=⊤

theorem AlmostUnit.good (h:AlmostUnit P) (hx:RichSpan X I g) :
    ∀ᶠ p:ℕ in atTop,∀v,P p v → Good v X I g := by
  have hh : ∀ᶠ p:ℕ in atTop,∀S∈I.powerset,I.card≤g*S.card →
      ∀v,P p v → ∀f:ι→F,primitive v f → ¬∀i∈S,inside v X f i := by
    apply (eventually_all_finset I.powerset).mpr
    intro S hs
    by_cases ht:I.card≤g*S.card
    · filter_upwards [h.outside (hx S (Finset.mem_powerset.mp hs) ht)] with p hp
      exact fun _ => hp
    exact Eventually.of_forall fun _ h' => False.elim (ht h')
  filter_upwards [hh] with p hp
  intro v hv f hf
  by_contra! hc
  let S := I.filter (inside v X f)
  have hs : S∈I.powerset := Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  exact hp S hs hc v hv f hf (fun _ hi => (Finset.mem_filter.mp hi).2)

theorem AlmostUnit.separated (h:AlmostUnit P)
    (hxy:∃i j,x i*y j-x j*y i≠0) :
    ∀ᶠ p:ℕ in atTop,∀v,P p v → Separated v x y := by
  obtain ⟨i,j,hij⟩ := hxy
  filter_upwards [h.nonneg x,h.nonneg y,h _ hij] with p h₁ h₂ h₃
  intro v hv ha
  have hb := (ha i j).resolve_left hij
  have hc := h₁ v hv
  have hd := h₂ v hv
  have he := h₃ v hv
  omega

theorem AlmostUnit.pairs (h:AlmostUnit P)
    (hx:∀a∈I,∀b∈I,a≠b → ∃i j,X a i*X b j-X a j*X b i≠0) :
    ∀ᶠ p:ℕ in atTop,∀a∈I,∀b∈I,a≠b → ∀v,P p v → Separated v (X a) (X b) := by
  apply (eventually_all_finset I).mpr
  intro a ha
  apply (eventually_all_finset I).mpr
  intro b hb
  by_cases he:a=b
  · exact Eventually.of_forall fun _ h' => False.elim (h' he)
  filter_upwards [h.separated (hx a ha b hb he)] with p hp
  exact fun _ => hp

end
end CapLattice101
