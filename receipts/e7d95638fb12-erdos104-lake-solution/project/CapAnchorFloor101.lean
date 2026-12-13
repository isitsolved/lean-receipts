import CapInteriorGrid101
/-!
# Uniform interior lower mass for a common partner pair

An interior law of positive intensity gives one positive floor for all
anchors in a fixed compact sub-square, by a finite dyadic net.
-/
namespace CapAnchorFloor101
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

open CapInteriorGrid101
theorem halo_upper (P : Batch V I R η A D m m₀) (hh : 0<h)
    (hr : 3*h≤r) (hc : CapScalar101.Near h c z) :
    counts P.p P.root*CapApproach101.sample P (halo z h) ≤
      4*h*h*localCount P.p P.root c r := by
  rw [batch_id]
  have he : 4*h*h*localCount P.p P.root c r =
      mass (tileAtoms P.p P.root) (fun u => mask (localTest P.p P.root c r u) (4*h*h)) := by
    rw [←mass_choose,mass_const]
    unfold localCount
    grind
  rw [he]
  apply mass_le
  intro u _
  by_cases hm : localTest P.p P.root c r u
  · rw [mask_true hm]
    exact (halo_bounds hh z _ _).2
  rw [mask_false hm]
  let q := norm (tile P.p.J 0 P.root) (P.v.pt u)
  change halo z h q.1 q.2≤0
  change ¬CapScalar101.Near r q c at hm
  apply Classical.byContradiction
  intro hn
  have hv : CapScalar101.Near (2*h) q z := halo_mem (x:=q.1) (y:=q.2) (by grind)
  unfold CapScalar101.Near Box at *
  grind

def FloorAt (P : Batch V I R η A D m m₀) (ρ : R) (c : R×R) (r : R) :=
  ρ*counts P.p P.root ≤ localCount P.p P.root c r

theorem FloorAt.mono (hp : FloorAt P ρ c r) (he : ε≤ρ) :
    FloorAt P ε c r :=
  Std.IsPreorder.le_trans _ _ _
    (OrderedRing.mul_le_mul_of_nonneg_right he (by have := P.populated;grind)) hp

theorem local_floor (ha : Accumulates R) (hm : Law μ) (hγ : 0<γ)
    (hA : CapInteriorArea101.Area Z μ γ) (hz : limit_sample S Z)
    (hh : 0<h) (hi : 4*h≤δ) (hr : 3*h≤r) (z : R×R) :
    ∃ ρ : R, 0<ρ ∧ ∃ N, ∀ n, N≤n → ∀ c, CapScalar101.Near h c z → Inside δ c →
      FloorAt (S n) ρ c r := by
  by_cases hp : Inside (3*h) z
  · have hy : 0<μ (halo z h) := CapFollows101.full ha hm hp _ (by grind : 0<2*h)
    have h₁ := hA hh (halo_lip z hh) (halo_inside hh hp)
    have h₂ := OrderedRing.mul_pos hγ hy
    let b := Z (halo z h)/2
    have he : 2*b=Z (halo z h) := by unfold b;have := halve (Z (halo z h));grind
    have hb : 0<b := by grind
    have hq : 0<4*h*h := OrderedRing.mul_pos (by grind) hh
    let ρ := b/(4*h*h)
    have hd : ρ*(4*h*h)=b := Field.div_mul_cancel (by grind)
    have hρ : 0<ρ := by
      apply Classical.byContradiction
      intro hn
      have := OrderedRing.mul_le_mul_of_nonneg_right (by grind : ρ≤0) (by grind : 0≤4*h*h)
      grind
    obtain ⟨N,hN⟩ := CapFollows101.fixed hz (halo_lip z hh) b hb
    refine ⟨ρ,hρ,N,?_⟩
    intro n hn c hc _
    have hf := (hN n hn).1
    have hs : b≤CapApproach101.sample (S n) (halo z h) := by grind
    have hm := OrderedRing.mul_le_mul_of_nonneg_left hs (by
      have := (S n).populated;grind : 0≤counts (S n).p (S n).root)
    have hv := halo_upper (S n) hh hr hc
    unfold FloorAt
    apply le_mul_cancel hq
    have hw := congrArg (fun x => x*counts (S n).p (S n).root) hd
    grind
  exact ⟨1,by grind,0,fun _ _ _ hc hc' => False.elim (hp (by
    unfold CapScalar101.Near Box at hc
    unfold Inside at *
    grind))⟩

theorem finite_floor {Q : R → Nat → Nat → Prop} (n : Nat)
    (mono : ∀ t i, i<n → ∀ x y, x≤y → Q y t i → Q x t i)
    (hh : ∀ i<n, ∃ ρ:R, 0<ρ ∧ ∃ N, ∀ t, N≤t → Q ρ t i) :
    ∃ ρ:R, 0<ρ ∧ ∃ N, ∀ t, N≤t → ∀ i<n, Q ρ t i := by
  induction n with
  | zero => exact ⟨1,by grind,0,fun _ _ _ h => by omega⟩
  | succ n ih =>
    obtain ⟨x,hx,M,hM⟩ := ih (fun t i hi => mono t i (by omega)) (fun i hi => hh i (by omega))
    obtain ⟨y,hy,N,hN⟩ := hh n (by omega)
    obtain ⟨ρ,hρ,h₁,h₂⟩ := CapPropagation101.common hx hy
    refine ⟨ρ,hρ,M+N,fun t ht i hi => ?_⟩
    by_cases h : i=n
    · rw [h];exact mono t n (by omega) _ _ h₂ (hN t (by omega))
    exact mono t i hi _ _ h₁ (hM t (by omega) i (by omega))

def Solid (P : Batch V I R η A D m m₀) (r ρ δ : R) :=
  ∀ c, Inside δ c → FloorAt P ρ c r

theorem solid_late (ha : Accumulates R) (hm : Law μ) (hγ : 0<γ)
    (hA : CapInteriorArea101.Area Z μ γ) (hz : limit_sample S Z)
    (hd : 0<δ) (hr : 0<r) :
    ∃ ρ : R, 0<ρ ∧ ∃ N, ∀ n, N≤n → Solid (S n) r ρ δ := by
  obtain ⟨u,hu,h₁,h₂⟩ := CapPropagation101.common hd hr
  have he := Field.div_mul_cancel (x:=u) (by grind : (4:R)≠0)
  obtain ⟨k,hk⟩ := shrink (s:=1) ha (by grind : 0<u/4)
  let h := step R k
  have hh : 0<h := CapCover101.step_pos R k
  have hh₁ : 4*h≤δ := by unfold h step;grind
  have hh₂ : 3*h≤r := by unfold h step;grind
  let Q := fun ρ n a b => ∀ c, CapScalar101.Near h c (pin R k a b) → Inside δ c → FloorAt (S n) ρ c r
  have mono (a b n : Nat) (x y : R) (hxy : x≤y) (h : Q y n a b) : Q x n a b :=
    fun c hc hδ => (h c hc hδ).mono hxy
  have inner (a : Nat) : ∃ ρ:R, 0<ρ ∧ ∃ N, ∀ n, N≤n → ∀ b<2^k, Q ρ n a b :=
    finite_floor _ (Q:=fun ρ n b => Q ρ n a b) (fun n b _ => mono a b n)
      (fun b _ => local_floor ha hm hγ hA hz hh hh₁ hh₂ (pin R k a b))
  obtain ⟨ρ,hρ,N,hN⟩ := finite_floor (2^k) (Q:=fun ρ n a => ∀ b<2^k, Q ρ n a b)
    (fun n a _ x y hxy hg b hb => mono a b n x y hxy (hg b hb))
    (fun a _ => inner a)
  refine ⟨ρ,hρ,N,?_⟩
  intro n hn c hc
  have hu : CapApproach101.unit c.1 c.2 := by
    unfold CapApproach101.unit
    unfold Inside at hc
    grind
  obtain ⟨a,h₁,b,h₂,hb⟩ := pin_exists k hu
  exact hN n hn a h₁ b h₂ c hb hc

def Bottom (P : Batch V I R η A D m m₀) (r δ B : R) :=
  ∀ c, Inside δ c → ∀ i j, Before i j →
    B*counts P.p P.root ≤ coeff P i c r*coeff P j c r

theorem bottom_late (ha : Accumulates R) (hm : Law μ) (hγ : 0<γ)
    (hA : CapInteriorArea101.Area Z μ γ) (hz : limit_sample S Z)
    (hg : Quiet S) (hτ : 0<τ) (hf : ∀ n, CapUI101.Full (S n).p τ (S n).root)
    (hd : 0<δ) (hr : 0<r) (hr' : 9*r≤η*δ) :
    ∃ B:R, 0<B ∧ ∃ N, ∀ n, N≤n → Bottom (S n) r δ B := by
  obtain ⟨ρ,hρ,N,hN⟩ := solid_late ha hm hγ hA hz hd hr
  have hp := base_pos hr hρ hτ
  obtain ⟨M,hM⟩ := reserve_late hg (CapCrossPair101.cost r) hp
  refine ⟨_,hp,M+N,?_⟩
  intro n hn c hc i j hb
  exact active_pair ha (S n).future hb hc (S n).populated hr hr' hρ hτ
    (hN n (by omega) c hc) (hf n) (hM n (by omega))

end
end CapAnchorFloor101

#print axioms CapAnchorFloor101.solid_late
#print axioms CapAnchorFloor101.bottom_late
