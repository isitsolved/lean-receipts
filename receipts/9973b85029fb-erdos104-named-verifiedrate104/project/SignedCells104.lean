import Anchor104

/-! Signed cells of a single final frame. This support includes the two
differences and the separate discriminant, not only the incidence jumps. -/
namespace Erdos104.Anchor.Frame
open A0 A1 CapScaleVal101 CapVal101 Finset Erdos104Valuation
open scoped Classical
noncomputable section
variable {α E : Type} {V:Finset α} {A:Finset E} {s:E→Finset α}
  {P:α→ℂ × ℂ} {C:E→ℂ × ℂ} {k h:ℕ} {γ:ℝ}
  (d:Frame V A s P C k h γ)

def dx (i j:α) := (d.p i).1 - (d.p j).1
def dy (i j:α) := (d.p i).2 - (d.p j).2

theorem separate {i j:α} (hi:i∈V) (hj:j∈V) (ne:i≠j) :
    d.dx i j ≠ 0 ∧ d.dy i j ≠ 0 := by
  have ri:=d.match_.rv _ hi
  have rj:=d.match_.rv _ hj
  unfold A2.RealAt at ri rj
  have ab : (d.p i).1 = (d.p j).1 → False := by
    intro e
    exact ne (d.phys.vertices hi hj (Prod.ext e (d.v.injective (by rw [ri,rj,e]))))
  refine ⟨sub_ne_zero.mpr ab,sub_ne_zero.mpr ?_⟩
  intro e
  have q : Star.star (d.v (d.p i).1) = Star.star (d.v (d.p j).1) := by
    rw [←ri,←rj,e]
  exact ab (d.v.injective (star_injective q))

def bundle (x:α×α) : Finset (Spot d.K) :=
  let u := d.dx x.1 x.2
  let v := d.dy x.1 x.2
  let pr := functionPrincipal d.K
  (pr.domain u ∪ pr.domain v) ∪ (pr.domain (u*v) ∪ pr.domain (u*v-4))

def places : Finset (Spot d.K) := d.Z ∪ (V ×ˢ V).biUnion d.bundle

def a (i j:α) (p:Spot d.K) := (ordAt p).ord (d.dx i j) - d.m p
def b (i j:α) (p:Spot d.K) := (ordAt p).ord (d.dy i j) + d.m p

def extent : Spot d.K → ℤ :=
  reach (functionPlaces d.K) d.m d.p d.c A s V

abbrev Site := (_ : Spot d.K) × ℤ

variable {d} {Z:Finset (Spot d.K)} {lo hi:Spot d.K→ℤ}

structure Window (d:Frame V A s P C k h γ)
    (Z:Finset (Spot d.K)) (lo hi:Spot d.K→ℤ) : Prop where
  covers : d.places ⊆ Z
  calls : Ranges (functionPlaces d.K) d.m d.p d.c A s Z lo hi
  first : ∀i∈V,∀j∈V,∀p∈Z, lo p ≤ d.a i j p ∧ d.a i j p ≤ hi p
  second : ∀i∈V,∀j∈V,∀p∈Z, lo p ≤ -d.b i j p ∧ -d.b i j p ≤ hi p

variable (d)
theorem symmetric (inc:d.places ⊆ Z) :
    Window d Z (fun p=> -d.extent p) d.extent := by
  obtain ⟨rng,rad⟩:=reach_cover (functionPlaces d.K) d.m d.p d.c A s V Z
  have both (i:α) (hi:i∈V) (j:α) (hj:j∈V) (p:Spot d.K) :
      |d.a i j p| + |d.b i j p| ≤ d.extent p := by
    refine le_trans ?_ (rad p)
    unfold Erdos104Valuation.radius
    have bound := single_le_sum (f := fun q : α × α => |d.a q.1 q.2 p| + |d.b q.1 q.2 p|)
      (fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _))
      (mem_product.mpr ⟨hi,hj⟩ : (i,j) ∈ V ×ˢ V)
    dsimp only [a, b, dx, dy, ordAt] at bound ⊢
    exact bound
  refine ⟨inc,rng,?_,?_⟩
  · intro i hi j hj p _
    exact abs_le.mp ((le_add_of_nonneg_right (abs_nonneg _)).trans (both i hi j hj p))
  intro i hi j hj p _
  apply abs_le.mp
  rw [abs_neg]
  exact (le_add_of_nonneg_left (abs_nonneg _)).trans (both i hi j hj p)

variable {d}
theorem Window.more (w:Window d Z lo hi) : d.Z ⊆ Z :=
  fun _ hp=>w.covers (mem_union_left _ hp)

theorem Window.bill (w:Window d Z lo hi) {i j:α} (iV:i∈V) (jV:j∈V) :
    let pr:=functionPrincipal d.K
    pr.domain (d.dx i j) ⊆ Z ∧ pr.domain (d.dy i j) ⊆ Z ∧
    pr.domain (d.dx i j*d.dy i j) ⊆ Z ∧ pr.domain (d.dx i j*d.dy i j-4) ⊆ Z := by
  intro pr
  have t : d.bundle (i,j) ⊆ Z :=
    fun _ hp=>w.covers (mem_union_right _ (mem_biUnion.mpr
      ⟨(i,j),mem_product.mpr ⟨iV,jV⟩,hp⟩))
  exact ⟨fun _ hp=>t (mem_union_left _ (mem_union_left _ hp)),
    fun _ hp=>t (mem_union_left _ (mem_union_right _ hp)),
    fun _ hp=>t (mem_union_right _ (mem_union_left _ hp)),
    fun _ hp=>t (mem_union_right _ (mem_union_right _ hp))⟩

variable [DecidableEq α] (D:Design A s V γ)
include D

theorem agree (d:Frame V A s P C k h γ) {m':Spot d.K→ℤ}
    (yes:∀p∈d.Z,m' p=d.m p) (no:∀p∉d.Z,m' p=0) : m'=d.m := by
  funext p
  by_cases hp:p∈d.Z
  · exact yes p hp
  exact (no p hp).trans (d.med.off d.cov D p hp).symm

theorem Window.volume (w:Window d Z lo hi) :
    (∑ t∈cells Z lo hi, freq (functionPlaces d.K) d.m d.p d.c A s t) = d.S ∧
    (∑ p∈Z, |(d.m p:ℝ)|) ≤ d.S := by
  obtain ⟨e,u⟩:=d.med.extend d.cov D w.more
  exact ⟨(A0.integral D w.calls).trans (e.trans d.scale),u.trans_le d.shift⟩

theorem Window.normalized (w:Window d Z lo hi) {m':Spot d.K→ℤ}
    (yes:∀p∈d.Z,m' p=d.m p) (no:∀p∉d.Z,m' p=0) :
    (∑ t∈cells Z lo hi, freq (functionPlaces d.K) m' d.p d.c A s t) = d.S ∧
    (∑ p∈Z, |(m' p:ℝ)|) ≤ d.S := by
  rw [agree D d yes no]
  exact w.volume D

theorem quiet (d:Frame V A s P C k h γ) (t:d.Site) (hp:t.1∉d.Z) :
    freq (functionPlaces d.K) d.m d.p d.c A s t = 0 := by
  have no (y) (hy:y∈use A s) : ¬nonprimary (functionPlaces d.K) d.m d.p d.c t y := by
    obtain ⟨e,x⟩:=mem_sigma.mp hy
    unfold nonprimary A0.minor A0.axis
    rw [d.cov _ e _ x t.1 hp,d.med.off d.cov D t.1 hp]
    omega
  unfold freq
  rw [filter_eq_empty_iff.mpr no,card_empty,Nat.cast_zero,zero_div]

end
end Erdos104.Anchor.Frame
#print axioms Erdos104.Anchor.Frame.Window.normalized
#print axioms Erdos104.Anchor.Frame.symmetric
