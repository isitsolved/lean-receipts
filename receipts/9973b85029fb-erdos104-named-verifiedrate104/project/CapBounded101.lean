import CapStripMass101

/-!
# No boundary concentration estimate is assumed

Take both opposite roles together. Their product at the inward common
anchor cancels the two mixed denominators, leaving a uniform O(area)
bound for each actual tile anywhere in the closed normalized square.
-/
namespace CapBounded101
open Lean.Grind CapChart101 CapRoles101 CapRank101 CapBinary101 CapWide101
  CapAnchors101 CapProjection101 CapGaps101 CapRecords101 CapTrace101
  CapShell101 CapRich101 CapPairs101 CapCDF101 CapShift101 CapPlaced101
  CapSupport101 CapSplit101 CapSupply101 CapBarrier101 CapFuture101
  CapRoot101 CapRound101 CapUI101 CapTest101 CapProduct101 CapSlice101
  CapSlide101 CapJet101 CapHats101 CapPhysical101 CapApproach101
  CapAverage101 CapStrip101 CapRows101
noncomputable section
open Classical
set_option maxHeartbeats 1000000
variable {V I R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R] {η A δ : R} {D d m m₀ k : Nat}
  {v : View V I R η A D d m₀} {p : Prepared v}
  {a b root : Tag} {C E B J r : R} {f g : Fn R} {μ Z : State R}
open CapBoxArea101 CapCellMean101 CapDiscrepancy101 CapCut101 CapCollar101
  CapSigned101 CapWindow101 CapScalar101 CapBump101 CapActive101 
variable {P : Batch V I R η A D m m₀} {S : Nat → Batch V I R η A D m m₀}
  {i j l : Role} {s t x y u v' h w τ ρ ε : R} {z c q : R×R}
open CapInward101 CapCrossPair101 CapCover101
variable {M γ : R} {i₀ j₀ n : Nat}

open CapInteriorGrid101 CapAnchorFloor101 CapStripMass101
variable {K H x₁ x₂ y₁ y₂ : R}
def ratio (K B τ : R) := (K*K+B)/(16*τ*B)

theorem ratio_id (hB : 0<B) (hτ : 0<τ) (K : R) : ratio K B τ*(16*τ*B)=K*K+B := by
  have := OrderedRing.mul_pos (by grind : 0<16*τ) hB
  exact Field.div_mul_cancel (by grind)

theorem ratio_pos (hB : 0<B) (hτ : 0<τ) (K : R) : 0<ratio K B τ := by
  have hh := ratio_id hB hτ K
  have := OrderedRing.mul_pos (by grind : 0<16*τ) hB
  apply Classical.byContradiction
  intro hn
  have := OrderedRing.mul_le_mul_of_nonneg_right (by grind : ratio K B τ≤0) (by grind : 0≤16*τ*B)
  have := sq_nonneg K
  grind

theorem eliminate (hh : 0<h) (hH : 0<H) (hB : 0<B) (hτ : 0<τ)
    (hx₁ : 0≤x₁) (hx₂ : 0≤x₂) (hy₁ : 0≤y₁) (hy₂ : 0≤y₂)
    (h₁ : x₁*y₁≤K*h*H) (h₂ : x₂*y₂≤K*h*H)
    (h₃ : B*H≤y₁*y₂) (h₄ : 16*h*τ*u ≤ x₁*x₂+h*h*H) :
    u≤ratio K B τ*h*H := by
  have h₅ := mul_le (OrderedRing.mul_nonneg hx₁ hy₁) (OrderedRing.mul_nonneg hx₂ hy₂) h₁ h₂
  have h₆ := OrderedRing.mul_le_mul_of_nonneg_left h₃ (OrderedRing.mul_nonneg hx₁ hx₂)
  have h₇ := OrderedRing.mul_le_mul_of_nonneg_right h₄
    (OrderedRing.mul_nonneg (by grind : 0≤B) (by grind : 0≤H))
  have h₈ : h*H*(16*τ*B)*u≤(K*K+B)*(h*H*(h*H)) := by grind
  have h₉ : h*H*(16*τ*B)*(ratio K B τ*h*H)=(K*K+B)*(h*H*(h*H)) := by
    rw [←ratio_id hB hτ K];grind
  apply le_mul_cancel (OrderedRing.mul_pos (OrderedRing.mul_pos hh hH)
    (OrderedRing.mul_pos (by grind : 0<16*τ) hB))
  rw [h₉]
  exact h₈

theorem corner_lower (ha : Accumulates R)
    (hf : CapUI101.Full P.p τ P.root) (hb : Before i j)
    (hz : CapApproach101.unit z.1 z.2) (hh : 0<h)
    (hs : Reserve P (CapCrossPair101.cost h+CapCrossPair101.cost h) (h*h*(h*h))) :
    16*(h*h)*τ*localCount P.p P.root z h ≤
      coeff P i z h*coeff P j z h + (h*h)*(h*h)*counts P.p P.root := by
  have h₁ := (baseline_bounds P.p P.root i j z hh).1
  change _ ≤ counts P.p P.root*mix P i j z z h h at h₁
  have hp := P.populated
  have hc : 0≤localCount P.p P.root z h := cnt_nonneg _
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_left (coverage hf hp hb)
    (OrderedRing.mul_nonneg (by have := sq_nonneg h;grind : 0≤16*h*h) hc)
  have h₃ : 16*(h*h)*τ*localCount P.p P.root z h ≤ mix P i j z z h h := by
    apply le_mul_cancel hp
    grind
  have h₄ := (pair_receipt P hb z z hh hh (by grind : 9*h≤9*h) (by grind : 9*h≤9*h)).1
  have ht := OrderedRing.mul_pos hh hh
  have h₅ := (gap ha hb hh hh hz hz (OrderedRing.mul_pos ht ht) hs).1
  grind

def Every (P : Batch V I R η A D m m₀) (k : Nat) (K : R) :=
  ∀ a∈rows k P.root, Price P k K a

theorem bounded_all (ha : Accumulates R) (hs : Signed η P.v.z)
    (hτ : 0<τ) (hf : CapUI101.Full P.p τ P.root)
    (hw : Step η w) (hr : 0<r) (hd : 9*r≤w*w) (ht : 9*step R k≤w*w)
    (hB : 0<B) (hb : Bottom P r (w*w) B) (hM : 0<M) (hp : Prices P k M (w*w))
    (hm : Reserve P (CapCrossPair101.cost (step R k)+CapCrossPair101.cost r)
      (step R k*step R k))
    (hh : Reserve P (CapCrossPair101.cost (step R k)+CapCrossPair101.cost (step R k))
      (step R k*step R k*(step R k*step R k))) :
    Every P k (ratio (price M r+1) B τ) := by
  intro a hₐ
  obtain ⟨x,hx,y,hy,hxy⟩ := cell_pin hₐ P.p.gauge.pos
  have hz := pin_unit (R:=R) hx hy
  obtain ⟨c,hc,i,j,u,l,hij,hul,hiu,hjl,h₁,h₂⟩ := cross_pair hw hz hs
  have h₃ := across ha hp hM hiu hz hc h₁ hr ht hd hm
  have h₄ := across ha hp hM hjl hz hc h₂ hr ht hd hm
  have h₅ := hb c hc _ _ hul
  have hpos := CapCover101.step_pos R k
  have h₆ := corner_lower ha hf hij hz hpos hh
  have h₇ := eliminate (OrderedRing.mul_pos hpos hpos) P.populated hB hτ
    (coeff_pos P i _ hpos) (coeff_pos P j _ hpos)
    (coeff_pos P u c hr) (coeff_pos P l c hr)
    h₃ h₄ h₅ h₆
  exact Std.IsPreorder.le_trans _ _ _ (cell_le P.p (nest hₐ).1 hxy) h₇

theorem partner_size (hw : Step η w) : ∃r:R, 0<r ∧ 9*r≤w*w ∧ 9*r≤η*(w*w) := by
  have hh := hw.square.1
  have hη : 0<η := by have := hw.small;have := hw.pos;grind
  obtain ⟨q,hq,h₁,h₂⟩ := CapPropagation101.common hh (OrderedRing.mul_pos hη hh)
  have he := Field.div_mul_cancel (x:=q) (by grind : (9:R)≠0)
  exact ⟨q/9,by grind,by grind,by grind⟩

def Bounded (S : Nat → Batch V I R η A D m m₀) (K : R) :=
  ∃ k₀, ∀k, k₀≤k → ∃ N, ∀ n, N≤n → Every (S n) k K

theorem no_boundary (ha : Accumulates R) (hm : Law μ) (hγ : 0<γ)
    (hA : CapInteriorArea101.Area Z μ γ) (hz : limit_sample S Z)
    (hg : Quiet S) (hτ : 0<τ) (hf : ∀ n, CapUI101.Full (S n).p τ (S n).root)
    (hs : ∀ n, Signed η (S n).v.z) :
    ∃ K:R, 0<K ∧ Bounded S K := by
  obtain ⟨w,hw⟩ := step_exists (S 0).v.frame.width
  obtain ⟨r,hr,hd,hr'⟩ := partner_size hw
  obtain ⟨B,hB,N,hN⟩ := bottom_late ha hm hγ hA hz hg hτ hf hw.square.1 hr hr'
  have he := Field.div_mul_cancel (x:=w*w) (by grind : (9:R)≠0)
  obtain ⟨k₀,hk₀⟩ := late_step ha (by have := hw.square.1;grind : 0<w*w/9)
  refine ⟨_,ratio_pos hB hτ (price (amount γ) r+1),k₀,?_⟩
  intro k hk
  have hpos := CapCover101.step_pos R k
  have hpos' := OrderedRing.mul_pos hpos hpos
  have ht : 9*step R k≤w*w := by have := hk₀ k hk;grind
  obtain ⟨N₁,h₁⟩ := prices_late hm hγ hA hz (by grind : 4*step R k≤w*w)
  obtain ⟨N₂,h₂⟩ := reserve_late hg
    (CapCrossPair101.cost (step R k)+CapCrossPair101.cost r) hpos'
  obtain ⟨N₃,h₃⟩ := reserve_late hg
    (CapCrossPair101.cost (step R k)+CapCrossPair101.cost (step R k)) (OrderedRing.mul_pos hpos' hpos')
  exact ⟨N+N₁+N₂+N₃,fun n hn => bounded_all ha (hs n) hτ (hf n) hw hr hd ht hB
    (hN n (by omega)) (amount_pos hγ) (h₁ n (by omega)) (h₂ n (by omega)) (h₃ n (by omega))⟩

end
end CapBounded101

#print axioms CapBounded101.eliminate
#print axioms CapBounded101.no_boundary
