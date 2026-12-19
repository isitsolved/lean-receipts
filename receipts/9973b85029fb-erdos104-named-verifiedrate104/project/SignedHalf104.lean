import SignedFlag104

/-! Both integer-cell and half-depth hits are billed to the same
coordinate heights on the enlarged place support. -/
namespace Erdos104.Anchor.Frame
open A0 A1 CapScaleVal101 CapVal101 Finset Erdos104Valuation
open scoped Classical
noncomputable section

variable {α E : Type} {V:Finset α} {A:Finset E} {s:E→Finset α}
  {P:α→ℂ × ℂ} {C:E→ℂ × ℂ} {k h:ℕ} {γ:ℝ}
  (d:Frame V A s P C k h γ)
  {i j:α}

def halfActive (t:d.Site) := d.activeAt t.1 (((t.2:ℝ)+1/2)/2)

theorem half_interval (iV:i∈V) (jV:j∈V) (ne:i≠j) (t:d.Site)
    (act:d.halfActive t i j) :
    t.2∈Ico (-(2*d.b i j t.1)) (2*d.a i j t.1) := by
  obtain ⟨x,y⟩:=d.separate iV jV ne
  have f : (d.m t.1:ℝ)+((t.2:ℝ)+1/2)/2 < ((ordAt t.1).ord (d.dx i j):ℝ) :=
    act.1.resolve_left x
  have g : -((d.m t.1:ℝ)+((t.2:ℝ)+1/2)/2) < ((ordAt t.1).ord (d.dy i j):ℝ) :=
    act.2.resolve_left y
  rw [mem_Ico]
  constructor
  · by_contra! e
    have q : (t.2:ℝ)+1≤-(2*(d.b i j t.1:ℝ)):=by
      exact_mod_cast (show t.2+1≤-(2*d.b i j t.1) by omega)
    rw [b,Int.cast_add] at q
    linarith only [q,g]
  have q:(t.2:ℝ)<2*(d.a i j t.1:ℝ):=by
    rw [a,Int.cast_sub];linarith only [f]
  exact_mod_cast q

variable {d} {T:Finset (Spot d.K)} {lo hi:Spot d.K→ℤ}
theorem Window.unit_price (w:Window d T lo hi) (iV:i∈V) (jV:j∈V) :
    ∑ p∈T,max (((ordAt p).ord (chord (d.p i) (d.p j))):ℝ) 0 ≤ 2*(d.B:ℝ) := by
  let pr:=functionPrincipal d.K
  let x:=chord (d.p i) (d.p j)
  have u : pr.domain x ⊆ T := (w.bill iV jV).2.2.1
  have v : ∀ p∉T,(ordAt p).ord x⁻¹=0 := by
    intro p hp
    have a : ν (functionPlaces d.K) p x=0 := by
      unfold ν
      rw [ord_keep pr x p (fun e=>hp (u e)),Int.cast_zero]
    have e := ν_inv (U:=functionPlaces d.K) p x
    rw [a,neg_zero] at e
    change ((ordAt p).ord x⁻¹:ℝ)=0 at e
    exact_mod_cast e
  have bound (m:α) (hm:m∈V) : A0.mass (budget pr) (d.p m) ≤ d.B := by
    change hh pr _+hh pr _≤_
    rw [hh_nat,hh_nat]
    exact_mod_cast d.vp _ hm
  calc
    _ = hh pr x⁻¹ := by
      rw [hh_support pr _ v]
      apply sum_congr rfl
      intro p _
      rw [localPole,ν_inv,neg_neg]
      rfl
    _ = hh pr x := hh_inv pr x
    _ ≤ A0.mass (budget pr) (d.p i)+A0.mass (budget pr) (d.p j) :=
      chord_bound (budget pr) _ _
    _ ≤ _ := by rw [two_mul];exact add_le_add (bound _ iV) (bound _ jV)

private theorem half_clip (a b:ℤ) :
    ((Ico (-(2*b)) (2*a)).card:ℝ) ≤ 2*max ((a:ℝ)+b) 0 := by
  rcases le_total (-(2*b)) (2*a) with h|h
  · have q:=congrArg (fun t:ℤ=>(t:ℝ)) (Int.card_Ico_of_le _ _ h)
    push_cast at q
    linarith only [q,le_max_left ((a:ℝ)+b) 0]
  rw [Ico_eq_empty_of_le h,card_empty,Nat.cast_zero]
  exact mul_nonneg (by norm_num) (le_max_right _ _)

theorem Window.half_price (w:Window d T lo hi)
    (iV:i∈V) (jV:j∈V) (ne:i≠j) :
    ∑t∈cells T lo hi,D3.bit (d.halfActive t i j) ≤ 4*(d.B:ℝ) := by
  obtain ⟨x,y⟩:=d.separate iV jV ne
  calc
    _ ≤ 2*∑ p∈T,max (((ordAt p).ord (chord (d.p i) (d.p j))):ℝ) 0 := by
      rw [cells,sum_sigma,mul_sum]
      apply sum_le_sum
      intro p _
      have e : (ordAt p).ord (chord (d.p i) (d.p j))=d.a i j p+d.b i j p := by
        change (ordAt p).ord (d.dx i j*d.dy i j)=_
        rw [(ordAt p).prod _ _ x y,a,b];ring
      rw [e,Int.cast_add]
      unfold D3.bit
      rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
      apply le_trans _ (half_clip _ _)
      exact Nat.cast_le.mpr (card_le_card fun t ht=>
        d.half_interval iV jV ne ⟨p,t⟩ (mem_filter.mp ht).2)
    _ ≤ _ := by linarith only [w.unit_price iV jV]

def pairSet (V:Finset α) := (V ×ˢ V).filter (fun a=>a.1≠a.2)
variable (d)
def burst (t:d.Site) :=
  ∑ i∈pairSet V,(D3.bit (d.active t i.1 i.2)+D3.bit (d.halfActive t i.1 i.2))
variable {d}

theorem Window.burst_sum (w:Window d T lo hi) :
    ∑t∈cells T lo hi,d.burst t ≤ (V.card:ℝ)^2*(6*d.B) := by
  unfold burst
  rw [sum_comm]
  calc
    _ ≤ ∑ _∈pairSet V,(6:ℝ)*d.B := by
      apply sum_le_sum
      intro p hp
      obtain ⟨l,ne⟩:=mem_filter.mp hp
      obtain ⟨m,n⟩:=mem_product.mp l
      rw [sum_add_distrib,w.both m n ne]
      linarith only [w.unit_price m n,w.half_price m n ne]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have c : (pairSet V).card ≤ V.card^2 :=
        (card_le_card (filter_subset _ _)).trans_eq (by rw [card_product,pow_two])
      exact_mod_cast c

end
end Erdos104.Anchor.Frame
#print axioms Erdos104.Anchor.Frame.Window.burst_sum
