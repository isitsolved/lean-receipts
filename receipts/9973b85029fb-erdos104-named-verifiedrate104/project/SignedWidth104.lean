import SignedHalf104

/-! Positive-width retained set for sparse/large frequency and dense
full- or half-depth classes. No C4 hypothesis enters this width estimate. -/
namespace Erdos104.Anchor.Frame
open A0 A1 Finset Erdos104Valuation Erdos104.OrderDet
open Erdos104C4.Link (meters)
open scoped Classical
noncomputable section

private theorem inside_tri {K:Type} [Field K] (v:LocalOrder K) (h:ℝ) (x y z:K)
    (i:v.inside h (x-y)) (j:v.inside h (x-z)) : v.inside h (y-z) := by
  rcases i with i|i
  · rwa [←sub_eq_zero.mp i]
  rcases j with j|j
  · rw [←sub_eq_zero.mp j,←neg_sub x y]
    exact .inr (by rw [v.neg];exact i)
  by_cases yz:y-z=0
  · exact .inl yz
  by_cases a:x-y=0
  · rw [←sub_eq_zero.mp a]
    exact .inr j
  by_cases b:x-z=0
  · rw [←sub_eq_zero.mp b,←neg_sub x y]
    exact .inr (by rw [v.neg];exact i)
  have nz:-(x-y)+(x-z)≠0 := by rwa [show -(x-y)+(x-z)=y-z by ring]
  have q:=v.add (neg_ne_zero.mpr a) b nz
  rw [v.neg,show -(x-y)+(x-z)=y-z by ring] at q
  right
  apply lt_of_lt_of_le (lt_min i j)
  exact_mod_cast q

private theorem room {n e q:ℕ} (hn:e^2≤n) (big:n<e^2*q) :
    n^2 ≤ 2*e^4*(q*(q-1)) := by
  have p : 2≤q := by
    by_contra! h
    have u:=Nat.mul_le_mul_left (e^2) (show q≤1 by omega)
    simp only [mul_one] at u
    omega
  calc
    _ ≤ (e^2*q)^2 := Nat.pow_le_pow_left big.le _
    _ = e^4*q*q := by ring
    _ ≤ e^4*q*(2*(q-1)) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

variable {α E : Type} {V:Finset α} {A:Finset E} {s:E→Finset α}
  {P:α→ℂ × ℂ} {C:E→ℂ × ℂ} {k h:ℕ} {γ:ℝ}
  (d:Frame V A s P C k h γ)

def smallAt (e:ℕ) (t:d.Site) :=
  ∀x∈V,e^2*(V.filter (fun y=>d.active t x y)).card ≤ V.card ∧
    e^2*(V.filter (fun y=>d.halfActive t x y)).card ≤ V.card

def retain (e:ℕ) (ρ:ℝ) (t:d.Site) := decide (¬ (d.share t≤ρ ∧ d.smallAt e t))
def widthFee (γ ρ:ℝ) (e:ℕ) := 1/ρ+2400*(e:ℝ)^4*factor γ

theorem absent {e:ℕ} {ρ:ℝ} {t:d.Site} :
    d.retain e ρ t=false ↔ d.share t≤ρ ∧ d.smallAt e t := by simp [retain]

theorem burst_pos (t:d.Site) : 0≤d.burst t :=
  sum_nonneg fun _ _=>add_nonneg (G1.pos _) (G1.pos _)

private theorem largeSet {t:d.Site} (x:α) (r:ℝ)
    (eq:r=((t.2:ℝ)+1/2) ∨ r=((t.2:ℝ)+1/2)/2)
    {e:ℕ} (n:e^2≤V.card)
    (huge:V.card<e^2*(V.filter fun y=>d.activeAt t.1 r x y).card) :
    (V.card:ℝ)^2 ≤ 2*(e:ℝ)^4*d.burst t := by
  let W:=V.filter fun y=>d.activeAt t.1 r x y
  have h:W.offDiag ⊆ pairSet V := by
    intro a ha
    obtain ⟨i,j,u⟩:=mem_offDiag.mp ha
    exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp i).1,(mem_filter.mp j).1⟩,u⟩
  let f:=fun i:α×α=>D3.bit (d.active t i.1 i.2)+D3.bit (d.halfActive t i.1 i.2)
  have u:(W.offDiag.card:ℝ)≤d.burst t := by
    calc
      _ = ∑ _∈W.offDiag,(1:ℝ) := by rw [sum_const,nsmul_eq_mul,mul_one]
      _ ≤ ∑ i∈W.offDiag, f i := by
        apply sum_le_sum
        intro i hi
        obtain ⟨p,q,_⟩:=mem_offDiag.mp hi
        have a:= (mem_filter.mp p).2
        have b:= (mem_filter.mp q).2
        have c:d.activeAt t.1 r i.1 i.2 :=
          ⟨inside_tri (meters d.K t.1) _ (d.p x).1 (d.p i.1).1 (d.p i.2).1 a.1 b.1,
           inside_tri (meters d.K t.1) _ (d.p x).2 (d.p i.1).2 (d.p i.2).2 a.2 b.2⟩
        rcases eq with rfl|rfl
        · apply le_add_of_le_of_nonneg _ (G1.pos _)
          exact le_of_eq (if_pos c).symm
        apply le_add_of_nonneg_of_le (G1.pos _)
        exact le_of_eq (if_pos c).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg h (fun _ _ _=>add_nonneg (G1.pos _) (G1.pos _))
  have k : V.card^2≤2*e^4*W.offDiag.card := by
    rw [offDiag_card,show W.card*W.card-W.card=W.card*(W.card-1) by rw [Nat.mul_sub,mul_one]]
    exact room n huge
  exact (show (V.card:ℝ)^2≤2*(e:ℝ)^4*(W.offDiag.card:ℝ) by exact_mod_cast k).trans
    (mul_le_mul_of_nonneg_left u (by positivity))

variable [DecidableEq α] (D:Design A s V γ)
include D

theorem cell_size {e:ℕ} {ρ:ℝ} (n:e^2≤V.card) (p:0<ρ) (t:d.Site) :
    D3.bit (d.retain e ρ t=true)*(V.card:ℝ)^2 ≤
      ((V.card:ℝ)^2/ρ)*d.share t + 2*(e:ℝ)^4*d.burst t := by
  have pos : 0 ≤ d.share t := (d.med.range D t).1
  have left : 0 ≤ ((V.card:ℝ)^2/ρ)*d.share t := by positivity
  have right := mul_nonneg (show 0≤2*(e:ℝ)^4 by positivity) (d.burst_pos t)
  by_cases q:d.retain e ρ t=true
  · rw [D3.bit,if_pos q,one_mul]
    by_cases h:d.share t≤ρ
    · have w:¬d.smallAt e t := fun g=>Bool.false_ne_true (((d.absent).mpr ⟨h,g⟩).symm.trans q)
      unfold smallAt at w
      obtain ⟨x,hh⟩:=not_forall.mp w
      obtain ⟨_,z⟩:=Classical.not_imp.mp hh
      apply le_add_of_nonneg_of_le left
      rcases not_and_or.mp z with q|q
      · exact d.largeSet (t:=t) x _ (.inl rfl) n (lt_of_not_ge q)
      exact d.largeSet (t:=t) x _ (.inr rfl) n (lt_of_not_ge q)
    apply le_add_of_le_of_nonneg _ right
    calc
      _ = ((V.card:ℝ)^2/ρ)*ρ := (div_mul_cancel₀ _ p.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_of_not_ge h) (by positivity)
  rw [D3.bit,if_neg q,zero_mul]
  exact add_nonneg left right

variable {d} {T:Finset (Spot d.K)} {lo hi:Spot d.K→ℤ}
theorem Window.width (w:Window d T lo hi) {e:ℕ} {ρ:ℝ} (n:e^2≤V.card) (p:0<ρ) :
    ∑t∈cells T lo hi,D3.bit (d.retain e ρ t=true) ≤ widthFee γ ρ e*d.S := by
  have q:=sum_le_sum (s:=cells T lo hi) (fun i _=>d.cell_size D n p i)
  unfold share at q
  rw [←sum_mul,sum_add_distrib,←mul_sum,←mul_sum,(w.volume D).1] at q
  apply le_of_mul_le_mul_right _ (pow_pos D.size 2)
  calc
    _ ≤ _ := q
    _ ≤ ((V.card:ℝ)^2/ρ)*d.S +
        2*(e:ℝ)^4*((V.card:ℝ)^2*(6*(200*(factor γ*d.S)))) := by
      refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (w.burst_sum.trans ?_) (by positivity))
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left d.bound (by norm_num)) (sq_nonneg _)
    _ = _ := by unfold widthFee;ring

end
end Erdos104.Anchor.Frame
#print axioms Erdos104.Anchor.Frame.Window.width
