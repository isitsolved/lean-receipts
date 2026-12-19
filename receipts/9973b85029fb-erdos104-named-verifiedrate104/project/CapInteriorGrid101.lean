import CapCover101

/-!
# Interior support implies uniform polynomial occupancy on fixed levels
-/
namespace CapInteriorGrid101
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

def pin (R : Type) [Field R] (k i j : Nat) : R×R :=
  (cnt R i*step R k,cnt R j*step R k)

theorem pin_unit (hi : i₀<2^k) (hj : j₀<2^k) :
    CapApproach101.unit (pin R k i₀ j₀).1 (pin R k i₀ j₀).2 := by
  have hh : 0≤step R k := by have := CapCover101.step_pos R k;grind
  have h (a : Nat) (ha : a<2^k) : 0≤cnt R a*step R k ∧ cnt R a*step R k≤1 := by
    have h₁ := OrderedRing.mul_le_mul_of_nonneg_right (cnt_mono (Nat.le_of_lt ha)) hh
    rw [two_id] at h₁
    exact ⟨OrderedRing.mul_nonneg (cnt_nonneg _) hh,h₁⟩
  exact ⟨(h _ hi).1,(h _ hi).2,h _ hj⟩

theorem interval_all (k : Nat) (hx : 0≤x) (hx' : x≤1) :
    ∃ i₀<2^k, Interval (step R k) i₀ x := by
  induction k with
  | zero =>
    refine ⟨0,by decide,?_⟩
    unfold Interval
    rw [cnt_zero]
    change 0*1≤x ∧ x≤0*1+1
    grind
  | succ k ih =>
    obtain ⟨i₀,hi,ha⟩ := ih
    have he : 2*step R (k+1)=step R k := by
      change 2*(step R k/2)=step R k
      have := halve (step R k)
      grind
    have hu : cnt R (i₀+i₀)*step R (k+1)=cnt R i₀*step R k := by
      rw [cnt_add,←he]
      grind
    unfold Interval at ha
    by_cases hlo : x≤cnt R i₀*step R k+step R (k+1)
    · refine ⟨i₀+i₀,by rw [Nat.pow_succ];omega,?_⟩
      unfold Interval
      rw [hu]
      exact ⟨ha.1,hlo⟩
    refine ⟨i₀+i₀+1,by rw [Nat.pow_succ];omega,?_⟩
    unfold Interval
    rw [cnt_succ]
    grind

theorem pin_exists (k : Nat) (hz : CapApproach101.unit z.1 z.2) :
    ∃ i₀<2^k, ∃j₀<2^k, CapScalar101.Near (step R k) z (pin R k i₀ j₀) := by
  obtain ⟨i₀,hi,h₁⟩ := interval_all k hz.1 hz.2.1
  obtain ⟨j₀,hj,h₂⟩ := interval_all k hz.2.2.1 hz.2.2.2
  refine ⟨i₀,hi,j₀,hj,?_⟩
  have := CapCover101.step_pos R k
  unfold Interval at h₁ h₂
  unfold CapScalar101.Near Box pin
  grind

theorem cell_pin (ha : a∈rows k root) (hJ : 0<J) :
    ∃ i₀<2^k, ∃ j₀<2^k, ∀ q, Closed (tile J 0 a) q →
      CapScalar101.Near (step R k) (norm (tile J 0 root) q) (pin R k i₀ j₀) := by
  obtain ⟨i₀,j₀,hg⟩ := grid J ha
  refine ⟨i₀,hg.mx,j₀,hg.my,?_⟩
  intro q hq
  have hh := hg.coord (tile_pos hJ _ _) hq
  have := CapCover101.step_pos R k
  unfold Interval at hh
  unfold CapScalar101.Near Box pin step at *
  grind

theorem cell_le (p : Prepared v) (hn : Nest root a)
    (h : ∀ q, Closed (tile p.J 0 a) q →
      CapScalar101.Near w (norm (tile p.J 0 root) q) z) :
    counts p a ≤ localCount p root z w := by
  have ht : (tileAtoms p a).Sublist (tileAtoms p root) :=
    atTag_sublist p.J v.all v.pt hn
  let F := fun e => decide (localTest p root z w e)
  have hs := ht.filter F
  have he : (tileAtoms p a).filter F=tileAtoms p a := by
    apply List.filter_eq_self.mpr
    intro e hu
    exact decide_eq_true (show localTest p root z w e from h _ (mem_atTag.mp hu).2.closed)
  rw [he] at hs
  exact cnt_mono hs.length_le

theorem halo_lower (P : Batch V I R η A D m m₀) (z : R×R) (hh : 0<h) :
    h*h*localCount P.p P.root z h ≤
      counts P.p P.root*CapApproach101.sample P (halo z h) := by
  rw [batch_id]
  have he : h*h*localCount P.p P.root z h =
      mass (tileAtoms P.p P.root) (fun u => mask (localTest P.p P.root z h u) (h*h)) := by
    rw [←mass_choose,mass_const]
    unfold localCount
    grind
  rw [he]
  apply mass_le
  intro u _
  by_cases hm : localTest P.p P.root z h u
  · rw [mask_true hm]
    exact halo_high hh hm
  rw [mask_false hm]
  exact (halo_bounds hh z _ _).1

theorem finite_late {Q : Nat → Nat → Prop} (n : Nat)
    (hh : ∀ i<n, ∃ N, ∀ t, N≤t → Q t i) :
    ∃ N, ∀ t, N≤t → ∀ i<n, Q t i := by
  induction n with
  | zero => exact ⟨0,fun _ _ _ h => by omega⟩
  | succ n ih =>
    obtain ⟨M,hM⟩ := ih (fun i hi => hh i (by omega))
    obtain ⟨N,hN⟩ := hh n (by omega)
    refine ⟨M+N,fun t ht i hi => ?_⟩
    by_cases h : i=n
    · rw [h];exact hN t (by omega)
    exact hM t (by omega) i (by omega)

theorem pins_late {Q : Nat → R×R → Prop} (k : Nat)
    (hh : ∀ z, CapApproach101.unit z.1 z.2 → ∃ N, ∀ t, N≤t → Q t z) :
    ∃ N, ∀ t, N≤t → ∀ i₀<2^k, ∀ j₀<2^k, Q t (pin R k i₀ j₀) :=
  finite_late _ (fun _ hi => finite_late _ (fun _ hj => hh _ (pin_unit hi hj)))

def limit_sample (S : Nat → Batch V I R η A D m m₀) (Z : State R) :=
  Follows (fun n => CapApproach101.sample (S n)) Z

def amount (γ : R) := γ*(cnt R 36*4)+1

theorem amount_pos (hγ : 0<γ) : 0<amount γ := by
  have := OrderedRing.mul_nonneg (by grind : 0≤γ) (cnt_nonneg (R:=R) 36)
  unfold amount
  grind

def Price (P : Batch V I R η A D m m₀) (k : Nat) (B : R) (a : Tag) :=
  counts P.p a ≤ B*(step R k*step R k)*counts P.p P.root

def Prices (P : Batch V I R η A D m m₀) (k : Nat) (B δ : R) :=
  ∀ a∈rows k P.root, ∀ q, Closed (tile P.p.J 0 a) q →
    Inside δ (norm (tile P.p.J 0 P.root) q) → Price P k B a

theorem inner_price (hm : Law μ) (hγ : 0<γ) (hA : CapInteriorArea101.Area Z μ γ)
    (hz : limit_sample S Z) (k : Nat) (z : R×R) :
    ∃ N, ∀ n, N≤n → Inside (3*step R k) z →
      localCount (S n).p (S n).root z (step R k) ≤
        amount γ*(step R k*step R k)*counts (S n).p (S n).root := by
  let h := step R k
  have hh : 0<h := CapCover101.step_pos R k
  have hh' := OrderedRing.mul_pos hh hh
  have hl := halo_lip z hh
  have ht := CapFollows101.fixed hz hl
  obtain ⟨N,hN⟩ := ht (h*h*(h*h)) (OrderedRing.mul_pos hh' hh')
  refine ⟨N,?_⟩
  intro n hn hi
  have hs := (hN n hn).2
  change CapApproach101.sample (S n) (halo z h)-Z (halo z h) ≤ h*h*(h*h) at hs
  rw [hA hh hl (halo_inside hh hi)] at hs
  have hv := OrderedRing.mul_le_mul_of_nonneg_left (halo_area hm (S n).p (S n).root k z)
    (by grind : 0≤γ)
  have hu : CapApproach101.sample (S n) (halo z h) ≤ amount γ*(h*h)*(h*h) := by
    unfold amount h at *
    grind
  have hp := (S n).populated
  have hw := OrderedRing.mul_le_mul_of_nonneg_left hu (by grind : 0≤counts (S n).p (S n).root)
  have := halo_lower (S n) z hh
  apply le_mul_cancel hh'
  unfold h at *
  grind

theorem prices_late (hm : Law μ) (hγ : 0<γ) (hA : CapInteriorArea101.Area Z μ γ)
    (hz : limit_sample S Z) (hw : 4*step R k ≤ δ) :
    ∃ N, ∀ n, N≤n → Prices (S n) k (amount γ) δ := by
  obtain ⟨N,hN⟩ := pins_late (Q:=fun n z => Inside (3*step R k) z →
      localCount (S n).p (S n).root z (step R k) ≤
        amount γ*(step R k*step R k)*counts (S n).p (S n).root)
    k (fun z _ => inner_price hm hγ hA hz k z)
  refine ⟨N,?_⟩
  intro n hn a ha q hq hi
  obtain ⟨x,hx,y,hy,hp⟩ := cell_pin ha (S n).p.gauge.pos
  have he := hp q hq
  have hh : Inside (3*step R k) (pin R k x y) := by
    have := CapCover101.step_pos R k
    unfold CapScalar101.Near Box at he
    unfold Inside at *
    grind
  exact Std.IsPreorder.le_trans _ _ _ (cell_le (S n).p (nest ha).1 hp) (hN n hn x hx y hy hh)

end
end CapInteriorGrid101

#print axioms CapInteriorGrid101.prices_late
