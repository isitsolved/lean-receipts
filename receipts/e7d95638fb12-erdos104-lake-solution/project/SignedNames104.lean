import SignedActive104

/-! Discrete labels on a live vertex set. The codomain is finite even when
the ambient label and position types are infinite. A center may be outside
all vertex classes. Equality against any active vertex is nevertheless exact. -/
namespace Erdos104.Anchor.Frame
open A0 A1 CapScaleVal101 CapVal101 Finset Erdos104Valuation
open Erdos104C4.Link (meters)
open scoped Classical
noncomputable section
variable {α E : Type} {V:Finset α} {A:Finset E} {s:E→Finset α}
  {P:α→ℂ × ℂ} {C:E→ℂ × ℂ} {k h:ℕ} {γ:ℝ}
  (d:Frame V A s P C k h γ)

abbrev Name (V:Finset α) := V → Bool

def color {β:Type} (V:Finset α) (f:α⊕E→β) (a:α⊕E) : Name V :=
  fun i=>decide (f (.inl i.val)=f a)

theorem color_eq {β:Type} (f:α⊕E→β) {i:α} (hi:i∈V) (x:α⊕E) :
    color V f (.inl i)=color V f x ↔ f (.inl i)=f x := by
  constructor
  · intro e
    have q:=congrFun e (⟨i,hi⟩:V)
    simpa [color] using q
  intro e
  funext u
  simp only [color,e]

def left (t:d.Site) : α⊕E→Name V :=
  color V (placeName (toFamily (functionPlaces d.K))
    (Sum.elim (Prod.fst ∘ d.p) (Prod.fst ∘ d.c))
    (fun a=> d.m a.1+a.2) t)

def right (t:d.Site) : α⊕E→Name V :=
  color V (placeName (toFamily (functionPlaces d.K))
    (Sum.elim (Prod.snd ∘ d.p) (Prod.snd ∘ d.c))
    (fun a=> -d.m a.1-a.2-1) t)

def major (t:d.Site) := if 0≤t.2 then d.right t else d.left t
def minorLabel (t:d.Site) := if 0≤t.2 then d.left t else d.right t

theorem incidence_names (t:d.Site) {e:E} (he:e∈A) {i:α} (hi:i∈V) (hie:i∈s e) :
    (d.major t (.inl i)=d.major t (.inr e) ↔
      d.minorLabel t (.inl i)≠d.minorLabel t (.inr e)) ∧
    (d.minorLabel t (.inl i)=d.minorLabel t (.inr e) ↔
      nonprimary (functionPlaces d.K) d.m d.p d.c t ⟨e,i⟩) := by
  obtain ⟨x,y,_⟩:=axis_rules d.phys (functionPlaces d.K) d.m t ⟨e,i⟩
    (mem_sigma.mpr ⟨he,hie⟩)
  by_cases j:0≤t.2
  · simp only [major,minorLabel,if_pos j,right,left,ne_eq,color_eq _ hi,x,y,nonprimary,A0.minor]
    omega
  simp only [major,minorLabel,if_neg j,right,left,ne_eq,color_eq _ hi,x,y,nonprimary,A0.minor]
  omega

private theorem interior (x z:ℤ) (r:ℝ) (low:(z:ℝ)<r) (high:r<(z:ℝ)+1) :
    (z < x ↔ r<(x:ℝ)) := by
  constructor
  · intro a
    have b:(z:ℝ)+1≤(x:ℝ):=by exact_mod_cast (show z+1≤x by omega)
    exact high.trans_le b
  intro a
  exact_mod_cast low.trans a

theorem pair_raw (t:d.Site) {i:α} (hi:i∈V) (j:α) :
    (d.left t (.inl i)=d.left t (.inl j) ↔ d.dx i j=0 ∨ t.2 < d.a i j t.1) ∧
    (d.right t (.inl i)=d.right t (.inl j) ↔ d.dy i j=0 ∨ -d.b i j t.1 ≤ t.2) := by
  constructor
  · unfold left
    rw [color_eq _ hi]
    by_cases e:d.dx i j=0
    · refine iff_of_true ?_ (.inl e)
      unfold placeName
      rw [valName_eq]
      change ((d.m t.1+t.2:ℤ):WithTop ℤ) <
        (toFamily (functionPlaces d.K)).value t.1 (d.dx i j)
      rw [e,(toFamily (functionPlaces d.K)).zero_top]
      exact WithTop.coe_lt_top _
    unfold placeName
    rw [valName_eq]
    change ((d.m t.1+t.2:ℤ):WithTop ℤ) <
      (toFamily (functionPlaces d.K)).value t.1 (d.dx i j) ↔ _
    rw [family_at_nonzero _ _ e,WithTop.coe_lt_coe,or_iff_right e]
    change d.m t.1+t.2 < (ordAt t.1).ord (d.dx i j) ↔ _
    unfold a
    omega
  unfold right
  rw [color_eq _ hi]
  by_cases e:d.dy i j=0
  · refine iff_of_true ?_ (.inl e)
    unfold placeName
    rw [valName_eq]
    change ((-d.m t.1-t.2-1:ℤ):WithTop ℤ) <
      (toFamily (functionPlaces d.K)).value t.1 (d.dy i j)
    rw [e,(toFamily (functionPlaces d.K)).zero_top]
    exact WithTop.coe_lt_top _
  unfold placeName
  rw [valName_eq]
  change ((-d.m t.1-t.2-1:ℤ):WithTop ℤ) <
    (toFamily (functionPlaces d.K)).value t.1 (d.dy i j) ↔ _
  rw [family_at_nonzero _ _ e,WithTop.coe_lt_coe,or_iff_right e]
  change -d.m t.1-t.2-1 < (ordAt t.1).ord (d.dy i j) ↔ _
  unfold b
  omega

/-- Arbitrary strict interior, not only the midpoint. -/
theorem disks (t:d.Site) {i:α} (hi:i∈V) (j:α) {r:ℝ}
    (lo:(t.2:ℝ)<r) (up:r<(t.2:ℝ)+1) :
    (d.left t (.inl i)=d.left t (.inl j) ↔
      (meters d.K t.1).inside ((d.m t.1:ℝ)+r) (d.dx i j)) ∧
    (d.right t (.inl i)=d.right t (.inl j) ↔
      (meters d.K t.1).inside (-((d.m t.1:ℝ)+r)) (d.dy i j)) := by
  obtain ⟨a₀,b₀⟩:=d.pair_raw t hi j
  rw [a₀,b₀]
  constructor
  · refine or_congr Iff.rfl ?_
    have e:=interior (d.a i j t.1) t.2 r lo up
    rw [e,a,Int.cast_sub]
    change r < _ ↔ (d.m t.1:ℝ)+r < ((ordAt t.1).ord (d.dx i j):ℝ)
    constructor <;> intro h <;> linarith only [h]
  refine or_congr Iff.rfl ?_
  have e:=interior (d.b i j t.1) (-t.2-1) (-r)
    (by push_cast; linarith only [up]) (by push_cast; linarith only [lo])
  rw [show -d.b i j t.1≤t.2 ↔ -t.2-1 < d.b i j t.1 by omega,e,b,Int.cast_add]
  change -r < _ ↔ -((d.m t.1:ℝ)+r) < ((ordAt t.1).ord (d.dy i j):ℝ)
  constructor <;> intro h <;> linarith only [h]

theorem overlap (t:d.Site) {i:α} (hi:i∈V) (j:α) {r:ℝ}
    (lo:(t.2:ℝ)<r) (up:r<(t.2:ℝ)+1) :
    d.major t (.inl i)=d.major t (.inl j) ∧ d.minorLabel t (.inl i)=d.minorLabel t (.inl j)
      ↔ d.activeAt t.1 r i j := by
  have z:=d.disks t hi j lo up
  unfold activeAt
  by_cases h:0≤t.2
  · simp only [major,minorLabel,if_pos h]
    rw [and_comm]
    exact and_congr z.1 z.2
  simp only [major,minorLabel,if_neg h]
  exact and_congr z.1 z.2

theorem middle (t:d.Site) {i:α} (hi:i∈V) (j:α) :
    d.major t (.inl i)=d.major t (.inl j) ∧ d.minorLabel t (.inl i)=d.minorLabel t (.inl j)
      ↔ d.active t i j :=
  d.overlap t hi j (r:=(t.2:ℝ)+1/2) (by linarith) (by linarith)
end
end Erdos104.Anchor.Frame
#print axioms Erdos104.Anchor.Frame.incidence_names
#print axioms Erdos104.Anchor.Frame.disks
