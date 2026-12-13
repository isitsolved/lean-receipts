import CapSequential101

/-!
# Constructing the actual angular packet from weak positional limits

First fix the physical center and radii, use its positive bump to obtain
an eventual lower mass fraction, and only then choose a sequence of
angular widths and finite covering lists. Reindex far enough separately
for each prescribed finite cost. No rate of convergence of slopes enters.
-/
namespace CapPick101
open Lean.Grind CapChart101 CapRoles101 CapRank101 CapBinary101 CapWide101
  CapAnchors101 CapProjection101 CapGaps101 CapRecords101 CapTrace101
  CapShell101 CapRich101 CapPairs101 CapCDF101 CapShift101 CapPlaced101
  CapSupport101 CapSplit101 CapSupply101 CapBarrier101 CapFuture101
  CapRoot101 CapRound101 CapUI101 CapTest101 CapProduct101 CapSlice101
  CapSlide101 CapScalar101 CapBump101 CapWindow101 CapJet101 CapAverage101
  CapActive101 CapRegular101 CapHats101 CapPhysical101 CapApproach101
  CapIdent101 CapOrder101 CapBuffer101 CapSequential101
variable {V I R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
  {r b L η δ ρ τ A x y w N M : R} {μ Z : State R} {c : R×R}
  {D m m₀ : Nat} {P : Batch V I R η A D m m₀}
  {S : Nat → Batch V I R η A D m m₀}

theorem small_pos (x : R) (hx : 0 < x) (M : R) :
    ∃ e : R, 0 < e ∧ e*M ≤ x := by
  obtain ⟨e,he,_,he'⟩ := arbitrarily_small (by grind : (0:R)<1) x hx M
  exact ⟨e,he,by grind⟩

theorem tent_bound (P : Batch V I R η A D m m₀)
    (c : R×R) (hr : 0 < r) :
    counts P.p P.root * CapApproach101.sample P (xy c.1 r c.2 r)
      ≤ r*r*localCount P.p P.root c r := by
  have he : r*r*localCount P.p P.root c r = mass (tileAtoms P.p P.root)
      (fun u => mask (localTest P.p P.root c r u) (r*r)) := by
    rw [← mass_choose,mass_const]
    unfold localCount
    grind
  rw [he]
  unfold CapApproach101.sample
  change cnt R (tileAtoms P.p P.root).length * _ ≤ _
  rw [expand_mean]
  apply mass_le
  intro z _
  let t := norm (tile P.p.J 0 P.root) (P.v.pt z)
  have h₁ := tent_bounds (by grind : 0 ≤ r) c.1 t.1
  have h₂ := tent_bounds (by grind : 0 ≤ r) c.2 t.2
  change tent c.1 r t.1*tent c.2 r t.2 ≤ _
  by_cases hh : localTest P.p P.root c r z
  · rw [mask_true hh]
    exact mul_le h₁.1 h₂.1 h₁.2 h₂.2
  rw [mask_false hh]
  by_cases hx : tent c.1 r t.1=0
  · rw [hx]; grind
  by_cases hy : tent c.2 r t.2=0
  · rw [hy]; grind
  exact False.elim (hh ⟨tent_mem hx,tent_mem hy⟩)

theorem fraction (hy : Follows (fun n => CapApproach101.sample (S n)) Z)
    (hp : CapPropagation101.Spot Z c) (hr : 0 < r) :
    ∃ ρ : R, 0 < ρ ∧ ∃ N, ∀ n, N ≤ n →
      ρ*counts (S n).p (S n).root ≤ localCount (S n).p (S n).root c r := by
  let U := Z (xy c.1 r c.2 r)
  have hu : 0 < U := hp r hr
  have := halve U
  obtain ⟨ρ,hρ,hρ'⟩ := small_pos (U/2) (by grind) (r*r)
  have hl := lip_xy (by grind : 0 ≤ r) (by grind : 0 ≤ r) c.1 c.2
  obtain ⟨N,hN⟩ := CapFollows101.fixed hy hl (U/2) (by grind)
  refine ⟨ρ,hρ,N,?_⟩
  intro n hn
  have h₀ : Box (U/2) (CapApproach101.sample (S n) (xy c.1 r c.2 r)-U) := hN n hn
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_left
    (by unfold Box at *; grind : ρ*(r*r) ≤ CapApproach101.sample (S n) (xy c.1 r c.2 r))
    (by have := (S n).populated; grind : 0 ≤ counts (S n).p (S n).root)
  have := tent_bound (S n) c hr
  apply le_mul_cancel (OrderedRing.mul_pos hr hr)
  grind

noncomputable def rate (P : Batch V I R η A D m m₀) :=
  P.G P.root/(counts P.p P.root * P.scale * P.scale)

theorem rate_id (P : Batch V I R η A D m m₀) :
    rate P*(counts P.p P.root*P.scale*P.scale)=P.G P.root := by
  have hp := OrderedRing.mul_pos (OrderedRing.mul_pos P.populated P.positive) P.positive
  exact Field.div_mul_cancel (by grind)

theorem rate_bound (hg : Tends (fun n => rate (S n)) 0)
    {C K : R} (hc : 0 ≤ C) (hk : 0 < K) :
    ∃ n₀, ∀ n, n₀ ≤ n → C*rate (S n) ≤ K := by
  obtain ⟨e,he,hh⟩ := small_pos K hk C
  obtain ⟨n₀,h₀⟩ := hg e he
  refine ⟨n₀,?_⟩
  intro n hn
  have hs := h₀ n hn
  have := OrderedRing.mul_le_mul_of_nonneg_left (by unfold Box at *; grind : rate (S n) ≤ e) hc
  grind

theorem expense_nonneg (M : R) : 0 ≤ expense M := by
  let U := 2*(5*M)*(5*M)
  have := sq_nonneg U
  change 0 ≤ 18*U*U
  grind

theorem reserve_eventually (hg : Tends (fun n => rate (S n)) 0)
    (h : 0 < base r ρ τ) :
    ∃ K, ∀ n, K ≤ n →
      reserve r ρ τ (counts (S n).p (S n).root) ((S n).G (S n).root) := by
  let M := 8*r+2*r+8+6/r
  obtain ⟨K,hK⟩ := rate_bound hg (expense_nonneg M) (OrderedRing.mul_pos h h)
  refine ⟨K,?_⟩
  intro n hn
  let H := counts (S n).p (S n).root
  let t := (S n).scale
  have ht : 0 < t := (S n).positive
  have ht' : t ≤ 1 := (S n).bounded
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_right (hK n hn) (sq_nonneg (H*t))
  have h₂ := congrArg (fun x => expense M*H*x) (rate_id (S n))
  have h₃ := mul_le (by grind : 0 ≤ t) (by grind : 0 ≤ t) ht' ht'
  have h₄ := OrderedRing.mul_le_mul_of_nonneg_left h₃ (sq_nonneg (base r ρ τ*H))
  change expense M*H*(S n).G (S n).root ≤ (base r ρ τ*H)*(base r ρ τ*H)
  unfold H t at *
  grind

theorem budget_eventually (hg : Tends (fun n => rate (S n)) 0)
    (h : 0 < base r ρ τ) (hw : 0 < w) (M N : R) :
    ∃ K, ∀ n, K ≤ n →
      budget M (counts (S n).p (S n).root) ((S n).G (S n).root) w N r ρ τ (S n).scale w := by
  have h₀ := OrderedRing.mul_pos hw (OrderedRing.mul_pos (OrderedRing.mul_pos hw hw) h)
  have hp := OrderedRing.mul_nonneg (sq_nonneg (N*N)) (expense_nonneg M)
  obtain ⟨K,hK⟩ := rate_bound hg hp (OrderedRing.mul_pos h₀ h₀)
  refine ⟨K,?_⟩
  intro n hn
  let H := counts (S n).p (S n).root
  let t := (S n).scale
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_right (hK n hn) (sq_nonneg (H*t))
  have h₂ := congrArg (fun x => (N*N)*(N*N)*(expense M*H*x)) (rate_id (S n))
  unfold H t at *
  unfold budget
  grind

/-- Preserve the sample and the actual scaling, changing only the
probe center, tests and selected windows. -/
structure Same (P Q : Batch V I R η A D m m₀) : Prop where
  sample : CapApproach101.sample Q=CapApproach101.sample P
  scale : Q.scale=P.scale
  scaled : CapDiscrepancy101.Scaled P → CapDiscrepancy101.Scaled Q

structure Row (S : Nat → Batch V I R η A D m m₀)
    (c : R×R) (δ r b ρ τ w : R) (n : Nat) where
  index : Nat
  later : n ≤ index
  Q : Batch V I R η A D m m₀
  same : Same (S index) Q
  N : R
  picks : Role → R
  center : Q.c=c
  depth : Q.depth=δ
  anchors : ∀ i, Q.test i none=CapWindow101.anchor r
  inner : ρ*counts Q.p Q.root ≤ localCount Q.p Q.root c r
  chosen : Chosen Q w N r ρ τ picks
  budget : CapActive101.budget (allowance r (CapAxis101.scale (η/2)) b w)
    (counts Q.p Q.root) (Q.G Q.root) w N r ρ τ Q.scale w

theorem row (ha : Accumulates R) (hi : Inside δ c)
    (hs : Safe r (CapAxis101.scale (η/2)) b (η/2) δ)
    (hτ : 0 < τ) (hρ : 0 < ρ)
    (hf : ∀ n, Full (S n).p τ (S n).root)
    (hg : Tends (fun n => rate (S n)) 0)
    (hl : ∃ K, ∀ n, K ≤ n →
      ρ*counts (S n).p (S n).root ≤ localCount (S n).p (S n).root c r)
    (hw : 0 < w) (hw' : 2*w ≤ 1) (n : Nat) :
    Nonempty (Row S c δ r b ρ τ w n) := by
  obtain ⟨W,hW,hcover⟩ := grid_cover ha hw
  have h₀ := base_pos hs.1 hρ hτ
  obtain ⟨j,hj⟩ := hl
  obtain ⟨k,hk⟩ := reserve_eventually hg h₀
  obtain ⟨l,hl'⟩ := budget_eventually hg h₀ hw
    (allowance r (CapAxis101.scale (η/2)) b w) (cnt R W.length)
  let t := n+j+k+l
  have hr : 9*r ≤ η*δ := by
    have := hs.2.2.1
    have := congrArg (fun x => x*δ) (halve η)
    have := OrderedRing.mul_pos (S n).v.frame.width hi.1
    grind
  have H : Live (S t).p (S t).root (S t).L (S t).G c δ r ρ τ :=
    ⟨(S t).future,hi,(S t).populated,hs.1,hr,hρ,hτ,hj t (by unfold t;omega),
      hf t,hk t (by unfold t;omega)⟩
  obtain ⟨picks,hp,hc⟩ := assemble ha hw hw' hW hcover H
    (fun _ _ => CapWindow101.anchor r) (fun _ => rfl) (S t).positive (S t).bounded
  let Q := H.batch ha hw hw' hW hp (fun _ _ => CapWindow101.anchor r) (fun _ => rfl)
    (S t).positive (S t).bounded
  exact ⟨t,by unfold t;omega,Q,⟨rfl,rfl,fun h => h⟩,_,picks,rfl,rfl,
    fun _ => rfl,H.inner,hc,hl' t (by unfold t;omega)⟩

def edgeWidth (R : Type) [Field R] (n : Nat) := CapShift101.width (1/2:R) n

theorem edge_pos (R : Type) [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
    [Std.LawfulOrderLT R] [OrderedRing R] (n : Nat) :
    0 < edgeWidth R n ∧ 2*edgeWidth R n ≤ 1 := by
  have := halve (1:R)
  have hp : (0:R) < 1/2 := by grind
  have hh := width_antitone hp (Nat.zero_le n)
  change edgeWidth R n ≤ 1/2 at hh
  exact ⟨width_pos hp _,by grind⟩

theorem pick_bound (Q : Batch V I R η A D m m₀) {picks : Role → R}
    (hw : 2*w ≤ 1) (h : ∀ i, Q.H i=window (picks i) w) (i : Role) :
    Box 2 (picks i) := by
  obtain ⟨x,hx,hx'⟩ := CapAxis101.selected Q i
  rw [h] at hx'
  have := window_support (by grind : window (picks i) w (Q.v.X x) ≠ 0)
  have := hx.1
  unfold Box at *
  grind

structure Draw (S : Nat → Batch V I R η A D m m₀) (c : R×R) (δ r b : R) where
  Q : Nat → Batch V I R η A D m m₀
  φ : Nat → Nat
  later : After φ
  same : ∀ n, Same (S (φ n)) (Q n)
  windows : Windows Q c δ r b

theorem draw (ha : Accumulates R) (hc : Complete R) (hi : Inside δ c)
    (hs : Safe r (CapAxis101.scale (η/2)) b (η/2) δ)
    (hτ : 0 < τ) (hf : ∀ n, Full (S n).p τ (S n).root)
    (hg : Tends (fun n => rate (S n)) 0)
    (hy : Follows (fun n => CapApproach101.sample (S n)) Z)
    (hp : CapPropagation101.Spot Z c) :
    Nonempty (Draw S c δ r b) := by
  obtain ⟨ρ,hρ,hl⟩ := fraction hy hp hs.1
  let g := fun n => Classical.choice
    (row ha hi hs hτ hρ hf hg hl (edge_pos R n).1 (edge_pos R n).2 n)
  let f := fun i n => (g n).picks i
  have hb (i : Role) : Bounded (f i) :=
    ⟨2,0,fun n _ => pick_bound (g n).Q (edge_pos R n).2 (g n).chosen.windows i⟩
  let roles : List Role := [.A,.B,.C,.D]
  obtain ⟨ψ,hψ,hf'⟩ := CapSequential101.finite ha hc roles f (fun i _ => hb i)
  have hm (i : Role) : i∈roles := by cases i <;> simp [roles]
  let t := fun i => Classical.choose (hf' i (hm i))
  let w := fun n => edgeWidth R (ψ n)
  have hw (n : Nat) : 0 < w n := (edge_pos R _).1
  have ht : Tends w 0 := reindex (f := edgeWidth R)
    (widths ha (by have := halve (1:R); grind : (0:R) < 1/2)) hψ
  let q := fun n => g (ψ n)
  let Q := fun n => (q n).Q
  have hW : Windows Q c δ r b :=
    ⟨w,fun n => (q n).N,w,w,fun n => (q n).picks,t,ρ,τ,
      fun n => (q n).center,fun n => (q n).depth,fun n => (q n).anchors,
      hρ,fun n => (q n).inner,fun n => (q n).chosen,fun n => (q n).budget,
      hw,hw,ht,ht,ht,fun i => Classical.choose_spec (hf' i (hm i))⟩
  exact ⟨Q,fun n => (q n).index,fun n => Nat.le_trans (hψ n) (q n).later,
    fun n => (q n).same,hW⟩

theorem Draw.samples (d : Draw S c δ r b)
    (hy : Follows (fun n => CapApproach101.sample (S n)) Z) :
    Follows (fun n => CapApproach101.sample (d.Q n)) Z := by
  rw [show (fun n => CapApproach101.sample (d.Q n))=
      (fun n => CapApproach101.sample (S (d.φ n))) from funext (fun n => (d.same n).sample)]
  exact follow hy d.later

theorem Draw.signed (d : Draw S c δ r b) (hz : Follows (corrected S μ) Z) :
    Follows (corrected d.Q μ) Z := by
  have he : corrected d.Q μ=(fun n => corrected S μ (d.φ n)) := by
    funext n f
    unfold corrected
    rw [(d.same n).sample,(d.same n).scale]
  rw [he]
  exact follow hz d.later


end CapPick101

#print axioms CapPick101.tent_bound
#print axioms CapPick101.fraction
#print axioms CapPick101.reserve_eventually
#print axioms CapPick101.budget_eventually
#print axioms CapPick101.row
#print axioms CapPick101.draw
#print axioms CapPick101.Draw.samples
#print axioms CapPick101.Draw.signed
