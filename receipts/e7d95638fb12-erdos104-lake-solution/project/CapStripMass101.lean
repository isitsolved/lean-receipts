import CapAnchorFloor101

/-!
# Uniform upper bound for inward mixed-pair responses

Sweep the actual compact-interior dyadic cells met by a mixed kernel.
Use the CDF angular discrepancy once, not once per slope bin.
-/
namespace CapStripMass101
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

open CapInteriorGrid101 CapAnchorFloor101
variable {F : R×R→R} {B₀ h₁ h₂ : R}

def Point (P : Batch V I R η A D m m₀) (e : V×V) :=
  norm (tile P.p.J 0 P.root) (P.v.pt e)

def price (B r : R) := cnt R 21*100*r*B

theorem price_pos (hb : 0<B) (hr : 0<r) : 0<price B r :=
  OrderedRing.mul_pos (OrderedRing.mul_pos
    (OrderedRing.mul_pos (cnt_pos (by decide)) (by grind)) hr) hb
theorem strip_sum (hp : Prices P k B δ) (hb : 0<B)
    (ht : Box 1 t) (hr : 0<r)
    (hh : ∀ q, F q≤100*step R k*r)
    (hg : ∀ q, F q≠0 → Inside δ q ∧ Box (9*step R k) (proj t q-s)) :
    mean (tileAtoms P.p P.root) (fun e => F (Point P e)) ≤ price B r*(step R k*step R k) := by
  let H := counts P.p P.root
  let h := step R k
  let U := 100*h*r
  let T := tile P.p.J 0 P.root
  let active := fun a => ∃ z, Closed (tile P.p.J 0 a) z ∧ F (norm T z)≠0
  let W := fun a => mass (tileAtoms P.p a) (fun e => F (Point P e))
  have hs : 2*(9:R)+2<cnt R 21 := by
    simp only [cnt_succ,cnt_zero]
    grind
  have hc := strip_count (root:=P.root) (k:=k) (s:=s) P.p.gauge.pos false ht
    (by decide : 0<21) hs active (by
      rintro a _ ⟨z,hz,hn⟩
      refine ⟨z,hz,?_⟩
      have h₀ := (hg _ hn).2
      change Box _ (t*(norm T z).1 + (norm T z).2-s)
      unfold proj Box at *
      grind)
  have hH : 0<H := P.populated
  have h₀ : 0<h := CapCover101.step_pos R k
  have hU : 0<U := OrderedRing.mul_pos (by grind) hr
  have hq : 0<B*(h*h)*H := OrderedRing.mul_pos (OrderedRing.mul_pos hb
    (OrderedRing.mul_pos h₀ h₀)) hH
  have hi : 0≤B*(h*h)*H*U := by have := OrderedRing.mul_pos hq hU;grind
  have h₁ (a : Tag) (ha : a∈rows k P.root) (he : active a) : W a≤B*(h*h)*H*U := by
    obtain ⟨z,hz,hn⟩ := he
    have h₁ := hp a ha z hz (hg _ hn).1
    have h₂ := mass_le (tileAtoms P.p a) (f:=fun e => F (Point P e)) (g:=fun _ => U)
      (fun _ _ => hh _)
    rw [mass_const] at h₂
    exact Std.IsPreorder.le_trans _ _ _ h₂
      (OrderedRing.mul_le_mul_of_nonneg_right h₁ (by grind : 0≤U))
  have h₂ (a : Tag) (_ha : a∈rows k P.root) (he : ¬active a) : W a ≤ 0 := by
    have hz (e : V×V) (hu : e∈tileAtoms P.p a) : F (Point P e)=0 :=
      Classical.byContradiction (fun hn => he ⟨P.v.pt e,(mem_atTag.mp hu).2.closed,hn⟩)
    unfold W
    rw [mass_congr _ hz,mass_zero]
    grind
  have hv := scarce _ _ hi hc h₁ h₂
  unfold W at hv
  rw [level_mass,cnt_mul] at hv
  apply le_mul_cancel hH
  change cnt R (tileAtoms P.p P.root).length*_ ≤ H*_
  rw [expand_mean]
  have h₃ : cnt R 21*cnt R (2^k)*(B*(h*h)*H*U) = H*(price B r*(h*h)) := by
    have h₄ := congrArg (fun x : R => x*(H*(price B r*(h*h)))) (two_id (R:=R) k)
    unfold price U h at *
    grind
  rw [h₃] at hv
  exact hv

theorem mix_bound (hp : Prices P k B δ) (hb : 0<B)
    (hs : SafeMix P.v i j z c δ) (hr : 0<r) (hh : 9*step R k≤δ) (hr' : 9*r≤δ)
    (hw : (h₁=step R k ∧ h₂=r) ∨ (h₂=step R k ∧ h₁=r)) :
    mix P i j z c h₁ h₂ ≤ price B r*(step R k*step R k)*counts P.p P.root := by
  let K := kernel (spot z h₁) (spot c h₂) (tile P.p.J 0 P.root)
  let U := price B r*(step R k*step R k)
  have hpos := CapCover101.step_pos R k
  have hp₁ : 0<h₁ := by grind
  have hp₂ : 0<h₂ := by grind
  have hu (e : V×V) (he : e∈P.ids i j) :
      mean (tileAtoms P.p P.root) (fun u => K (P.v.pt u) (P.v.X e.1) (P.v.X e.2)) ≤ U := by
    obtain ⟨hx,hy⟩ : Family η P.v.z P.v.X i j e := ((mem_choose _ _).mp he).2
    let x := P.v.X e.1
    let y := P.v.X e.2
    let F := fun q => spot z h₁ x (proj x q)*spot c h₂ y (proj y q)
    have hF (q : R×R) : F q≤100*step R k*r := by
      have hu := mul_le (anchor_nonneg hp₁ (proj x q-proj x z))
        (anchor_nonneg hp₂ (proj y q-proj y c)) (anchor_size hp₁ _) (anchor_size hp₂ _)
      unfold F spot tube CapWindow101.full
      rw [mask_true (show Box 1 x from hx.1),mask_true (show Box 1 y from hy.1)]
      rcases hw with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> grind
    have hg (q : R×R) (hne : F q≠0) :
        Inside δ q ∧ Box (9*h₁) (proj x q-proj x z) ∧ Box (9*h₂) (proj y q-proj y c) := by
      unfold F at hne
      have h₁' := cut_position (z:=z) (q:=q) hp₁ (by grind : 9*h₁≤9*h₁)
        (show Box 1 x from hx.1) (by grind)
      have h₂' := cut_position (z:=c) (q:=q) hp₂ (by grind : 9*h₂≤9*h₂)
        (show Box 1 y from hy.1) (by grind)
      refine ⟨hs e.1 e.2 hx hy q ?_ ?_,h₁',h₂'⟩
      · change Box δ (proj x q-proj x z)
        unfold Box at *
        grind
      · change Box δ (proj y q-proj y c)
        unfold Box at *
        grind
    rcases hw with h|h
    · exact strip_sum hp hb (show Box 1 x from hx.1) (s:=proj x z) hr hF (by
        intro q hn
        rw [←h.1]
        exact ⟨(hg q hn).1,(hg q hn).2.1⟩)
    · exact strip_sum hp hb (show Box 1 y from hy.1) (s:=proj y c) hr hF (by
        intro q hn
        rw [←h.1]
        exact ⟨(hg q hn).1,(hg q hn).2.2⟩)
  have h₃ := mass_le (P.ids i j) hu
  rw [mass_const] at h₃
  have h₄ : (P.ids i j).length ≤ (tileAtoms P.p P.root).length :=
    (sub_choose (tileAtoms P.p P.root) (Family η P.v.z P.v.X i j)).length_le
  have h₅ : 0≤U := OrderedRing.mul_nonneg (by have := price_pos hb hr;grind) (sq_nonneg _)
  have h₆ := OrderedRing.mul_le_mul_of_nonneg_right (cnt_mono h₄) h₅
  change mix P i j z c h₁ h₂ ≤ _ at h₃
  change _ ≤ counts P.p P.root*U at h₆
  change _ ≤ U*counts P.p P.root
  grind

theorem ordered_bound (ha : Accumulates R) (hp : Prices P k B δ) (hb : 0<B)
    (hij : Before i j)
    (hz : CapApproach101.unit z.1 z.2) (hc : CapApproach101.unit c.1 c.2)
    (hs : SafeMix P.v i j z c δ) (hr : 0<r) (hh : 9*step R k≤δ) (hr' : 9*r≤δ)
    (hw : (h₁=step R k ∧ h₂=r) ∨ (h₂=step R k ∧ h₁=r))
    (hg : Reserve P (CapCrossPair101.cost h₁+CapCrossPair101.cost h₂)
      (step R k*step R k)) :
    coeff P i z h₁ * coeff P j c h₂ ≤
      (price B r + 1)*(step R k*step R k)*counts P.p P.root := by
  have hpos := CapCover101.step_pos R k
  have hp₁ : 0<h₁ := by grind
  have hp₂ : 0<h₂ := by grind
  have h₃ := (gap ha hij hp₁ hp₂ hz hc (OrderedRing.mul_pos hpos hpos) hg).2
  have h₄ := mix_bound hp hb hs hr hh hr' hw
  have h₅ := (pair_receipt P hij z c hp₁ hp₂ (by grind : 9*h₁≤δ) (by grind : 9*h₂≤δ)).2 hs
  rw [h₅] at h₃
  grind

theorem across (ha : Accumulates R) (hp : Prices P k B δ) (hb : 0<B)
    (hij : i≠j) (hz : CapApproach101.unit z.1 z.2) (hc : Inside δ c)
    (hs : SafeMix P.v i j z c δ) (hr : 0<r) (hh : 9*step R k≤δ) (hr' : 9*r≤δ)
    (hg : Reserve P (CapCrossPair101.cost (step R k)+CapCrossPair101.cost r)
      (step R k*step R k)) :
    coeff P i z (step R k) * coeff P j c r ≤
      (price B r + 1)*(step R k*step R k)*counts P.p P.root := by
  have hu : CapApproach101.unit c.1 c.2 := by
    unfold Inside at hc
    unfold CapApproach101.unit
    grind
  rcases CapInward101.sort hij with ho|ho
  · exact ordered_bound ha hp hb ho hz hu hs hr hh hr' (Or.inl ⟨rfl,rfl⟩) hg
  have hg' : Reserve P (CapCrossPair101.cost r+CapCrossPair101.cost (step R k))
      (step R k*step R k) := by
    rw [AddCommMonoid.add_comm]
    exact hg
  have := ordered_bound ha hp hb ho hu hz hs.symm hr hh hr' (Or.inr ⟨rfl,rfl⟩) hg'
  grind

end
end CapStripMass101

#print axioms CapStripMass101.strip_sum
#print axioms CapStripMass101.across
