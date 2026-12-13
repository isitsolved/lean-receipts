import CapQuarterError101

/-!
# Corrected signed position limits control the genuine four child counts

For each width, the same physical mass identity holds on all four
interior cutoffs. The signed error from their collars is driven to zero
by (2/3)^k before taking the sequence limit at that fixed width.
-/
namespace CapFirst101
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
  CapQuarterError101
variable {i j : Digit} {h x y c ε : R} {z : R×R}
  {P : Batch V I R η A D m m₀} {S : Nat → Batch V I R η A D m m₀}
theorem four_late {Q : Nat → Digit → Prop}
    (h : ∀ i, ∃ N, ∀ n, N≤n → Q n i) :
    ∃ N, ∀ n, N≤n → ∀ i, Q n i := by
  obtain ⟨N₀,h₀⟩ := h (false,false)
  obtain ⟨N₁,h₁⟩ := h (false,true)
  obtain ⟨N₂,h₂⟩ := h (true,false)
  obtain ⟨N₃,h₃⟩ := h (true,true)
  refine ⟨N₀+N₁+N₂+N₃,?_⟩
  rintro n hn ⟨a,b⟩
  cases a <;> cases b
  · exact h₀ n (by omega)
  · exact h₁ n (by omega)
  · exact h₂ n (by omega)
  · exact h₃ n (by omega)

theorem fits_width (hk : 3≤k) : Fits (CapShift101.width (1:R) k) := by
  have hp : (0:R)<1 := by grind
  refine ⟨width_pos hp k,?_⟩
  have hb := width_antitone hp hk
  have he : 8*CapShift101.width (1:R) 3=1 := by
    have := halve (1:R)
    have := halve ((1:R)/2)
    have := halve ((1:R)/2/2)
    change 8*((1:R)/2/2/2)=1
    grind
  grind

theorem change_id (P : Batch V I R η A D m m₀) (i : Digit) :
    4*(counts P.p P.root*P.scale)*changeRate P i =
      4*counts P.p (extend P.root i)-counts P.p P.root := by
  have h₁ := P.positive
  have h₂ := P.populated
  have he := Field.div_mul_cancel
    (x:=counts P.p (extend P.root i)/counts P.p P.root-1/4) (by grind : P.scale≠0)
  have hf := Field.div_mul_cancel (x:=counts P.p (extend P.root i)) (by grind : counts P.p P.root≠0)
  have hc := Field.div_mul_cancel (x:=(1:R)) (by grind : (4:R)≠0)
  unfold changeRate
  grind

theorem zero_sum (P : Batch V I R η A D m m₀) : mass digits (changeRate P)=0 := by
  have hp := OrderedRing.mul_pos P.populated P.positive
  have ht : 4*(counts P.p P.root*P.scale)*mass digits (changeRate P)=0 := by
    have hg := P.future.conserved.2 P.root
    simp only [children,digits,List.map_cons,List.map_nil,mass_cons,mass_nil] at hg
    simp only [digits,mass_cons,mass_nil]
    have := change_id P (false,false)
    have := change_id P (false,true)
    have := change_id P (true,false)
    have := change_id P (true,true)
    grind
  have hi := Field.mul_inv_cancel (by grind : 4*(counts P.p P.root*P.scale)≠0)
  grind

theorem common (P : Batch V I R η A D m m₀)
    (hh : ∀ i, Box ε (changeRate P i - c)) (i : Digit) :
    Box (2*ε) (changeRate P i) := by
  have h₀ := hh (false,false)
  have h₁ := hh (false,true)
  have h₂ := hh (true,false)
  have h₃ := hh (true,true)
  have hi := hh i
  have hg := zero_sum P
  simp only [digits,mass_cons,mass_nil] at hg
  unfold Box at *
  grind

theorem all_small (ha : Accumulates R) (hm : Law μ) (hs : ∀ j, Scaled (S j))
    (ht : Tends (fun j => (S j).scale) 0) (hz : Follows (corrected S μ) Z)
    (hl : CapInteriorArea101.Area Z μ c) (he : 0<ε) :
    ∃ N, ∀ n, N≤n → ∀ i, Box ε (changeRate (S n) i) := by
  let δ := ε/2/2
  have hh : 4*δ=ε := by
    have := halve ε
    have := halve (ε/2)
    unfold δ
    grind
  have hd : 0<δ := by grind
  obtain ⟨k,hk⟩ := geometric ha (36*2*2*cnt R 28) (OrderedRing.mul_pos hd hd)
  let t := k+2
  let w := CapShift101.width (1:R) (t+1)
  have hw : Fits w := fits_width (by unfold t;omega)
  have hg := hk (t+1) (by unfold t;omega)
  obtain ⟨M,hM⟩ := eventually_tiny ht (t+1)
  let Q := fun n i => Box δ (signal (S n) μ (cut i w)-Z (cut i w))
  obtain ⟨L,hL⟩ := four_late (Q:=Q) (fun i =>
    CapFollows101.fixed hz (cut_lip hw i) _ hd)
  refine ⟨M+L,?_⟩
  intro n hn i
  have hd' (j : Digit) : Box δ (changeRate (S n) j - signal (S n) μ (cut j w)) := by
    have hx := sparse_shift ha hm (hs n) (hM n (by omega)) hw j
    dsimp only at hx
    apply box_of_sq (by grind)
    apply le_mul_cancel (cnt_pos (R:=R) (Nat.pow_pos (n:=t+1) (by omega : 0<3)))
    change cnt R (3^(t+1))*((changeRate (S n) j - signal (S n) μ (cut j w))*
      (changeRate (S n) j - signal (S n) μ (cut j w))) ≤ _ at hx
    grind
  have hu (j : Digit) : Box (2*δ) (changeRate (S n) j - Z (cut i w)) := by
    have h₁ := hd' j
    have h₂ := hL n (by omega) j
    unfold Q at h₂
    rw [interior_equal hm hw j i hl] at h₂
    unfold Box at *
    grind
  have hv := common (S n) hu i
  unfold Box at *
  grind

theorem first_ctrl (hs : Scaled P)
    (hh : ∀ i, Box (1/8) (changeRate P i)) :
    8*swing (counts P.p) P.root ≤ P.L P.root := by
  have hp := P.populated
  have hq := P.positive
  have he := Field.div_mul_cancel (x:=(1:R)) (by grind : (8:R)≠0)
  have hu (b : Tag) (hb : b∈children P.root) :
      32*stepCost (counts P.p P.root) (counts P.p b) ≤ P.L P.root := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb
    have hw := hh i
    have h₁ := change_id P i
    have h₂ := (step_pos hp (counts P.p (extend P.root i))).2
    have h₃ : Box (counts P.p P.root*P.scale/2)
        (4*counts P.p (extend P.root i)-counts P.p P.root) := by
      have hi := OrderedRing.mul_pos hp hq
      have := halve (counts P.p P.root*P.scale)
      have hj : Box (4*(counts P.p P.root*P.scale)) (4*(counts P.p P.root*P.scale)) := by
        unfold Box;grind
      have := box_mul hj hw
      unfold Box at *
      grind
    have h₄ := CapTest101.box_sq h₃
    have h₅ := halve (counts P.p P.root*P.scale)
    have h₆ := sq_nonneg (counts P.p P.root*P.scale)
    unfold Scaled at hs
    have h₇ : 4*((counts P.p P.root*P.scale/2)*(counts P.p P.root*P.scale/2))=
        counts P.p P.root*(P.L P.root) := by
      rw [hs]
      have h₈ := congrArg (fun t : R => t*t) h₅
      grind
    rw [h₂] at h₄
    apply le_mul_cancel hp
    grind
  have hg := mass_le (children P.root) hu
  rw [mass_mul,mass_four] at hg
  unfold swing
  grind

theorem first_limit (ha : Accumulates R) (hm : Law μ) (hs : ∀ j, Scaled (S j))
    (ht : Tends (fun j => (S j).scale) 0) (hz : Follows (corrected S μ) Z)
    (hl : CapInteriorArea101.Area Z μ c) :
    ∃ N, ∀ n, N≤n → 8*swing (counts (S n).p) (S n).root ≤ (S n).L (S n).root := by
  have he := Field.div_mul_cancel (x:=(1:R)) (by grind : (8:R)≠0)
  obtain ⟨N,hN⟩ := all_small ha hm hs ht hz hl (ε:=1/8) (by grind)
  exact ⟨N,fun n hn => first_ctrl (hs n) (hN n hn)⟩

end
end CapFirst101

#print axioms CapFirst101.all_small
#print axioms CapFirst101.first_limit
