import CapSmallCollar101
/-!
# Vanishing positive location energy of the physical batches
-/
namespace CapVacuum101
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
open CapInteriorGrid101 CapBounded101
variable {M K γ : R} {i₀ j₀ n : Nat} {T U : Tile R} {i j : Digit}

open CapSmallCollar101

theorem deviation {F : Tag → R} (hc : Conserved F)
    (he : ∀ b∈children a, Box B (F b-x)) (hb : b∈children a) :
    stepCost (F a) (F b) ≤ 3*B/2 := by
  have h₁ := sum_error (children a) (f:=fun b => F b-x) (g:=fun _ => B) he
  rw [mass_sub, hc.2 a,mass_four,mass_four] at h₁
  have h₂ := he b hb
  have hp := hc.1 a
  have hq := hc.1 b
  have h₃ := hc.down hb
  have h₄ : Box (8*B) (4*F b-F a) := by unfold Box at *;grind
  have h₅ : Box (3*F a) (4*F b-F a) := by unfold Box at *;grind
  have h₆ := (box_mul h₄ h₅).2
  have h₇ := Field.div_mul_cancel (x:=3*B) (by grind : (2:R)≠0)
  by_cases ht : F a=0
  · unfold stepCost
    rw [ht,Semiring.mul_zero,Field.div_eq_mul_inv,Field.inv_zero,Semiring.mul_zero]
    unfold Box at *
    grind
  have h₈ : 0<F a := by grind
  have h₉ := (CapBarrier101.step_pos h₈ (F b)).2
  have h₁₀ := congrArg (fun q:R => q*F a) h₇
  apply le_mul_cancel h₈
  grind

theorem swing_flat (hp : CloseChildren P a ε) :
    swing (counts P.p) a ≤ 12*ε*counts P.p P.root := by
  obtain ⟨x,hx⟩ := hp
  unfold swing
  have hq := mass_le (children a)
    (f:=fun b => stepCost (counts P.p a) (counts P.p b))
    (g:=fun _ => 3*(2*ε*counts P.p P.root)/2) (by
      intro b hb
      apply deviation (x:=x) P.future.conserved _ hb
      intro b' ht
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
      exact hx i)
  rw [mass_four] at hq
  have := Field.div_mul_cancel (x:=3*(2*ε*counts P.p P.root)) (by grind : (2:R)≠0)
  grind

def Flat (S : Nat → Batch V I R η A D m m₀) :=
  ∀ k:Nat,∀ ε:R,0<ε → ∃ N,∀ n, N≤n → ∀ a∈rows k (S n).root,
    swing (counts (S n).p) a ≤ ε*counts (S n).p (S n).root

theorem flat (ha : Accumulates R) (hm : Law μ) (hA : CapInteriorArea101.Area Z μ γ)
    (hz : limit_sample S Z) (hK : 0<K) (hb : CapBounded101.Bounded S K) :
    Flat S := by
  intro k ε he
  have hd := Field.div_mul_cancel (x:=ε) (by grind : (12:R)≠0)
  obtain ⟨N,hN⟩ := uniform_children ha hm hA hz hK hb k
    (show 0<ε/12 by grind)
  refine ⟨N,fun n hn a ht => ?_⟩
  have := swing_flat (hN n hn a ht)
  have := congrArg (fun x:R => x*counts (S n).p (S n).root) hd
  grind

/-- Error is measured against root mass, uniformly over each fixed layer. -/
def Residual (S : Nat → Batch V I R η A D m m₀) (B : R) :=
  ∀ k:Nat,∀ ε:R,0<ε → ∃ N,∀ n, N≤n → ∀ a∈rows k (S n).root,
    (S n).L a ≤ B*counts (S n).p a+ε*counts (S n).p (S n).root

theorem Residual.start (S : Nat → Batch V I R η A D m m₀) : Residual S 3 := by
  intro k ε he
  refine ⟨0,fun n _ a _ => ?_⟩
  have := ((S n).future.posBound a).2
  have := OrderedRing.mul_pos he (S n).populated
  grind

theorem Residual.mono (hr : Residual S B) (hle : B≤C) :
    Residual S C := by
  intro k ε he
  obtain ⟨N,hN⟩ := hr k ε he
  refine ⟨N,fun n hn a ht => ?_⟩
  have := hN n hn a ht
  have := OrderedRing.mul_le_mul_of_nonneg_right hle ((S n).future.conserved.1 a)
  grind

theorem advance (hε : 0<ε)
    (hf : swing (counts P.p) a ≤ ε/2*counts P.p P.root)
    (hr : ∀ b∈children a, P.L b≤B*counts P.p b+ε/8*counts P.p P.root) :
    P.L a ≤ (3*B/4)*counts P.p a+ε*counts P.p P.root := by
  have h₀ := P.future.posRec a
  unfold follow at h₀
  have h₁ := mass_le (children a) hr
  rw [mass_add,mass_mul,P.future.conserved.2 a,mass_four] at h₁
  have h₂ := congrArg (fun z:R => z*counts P.p P.root) (halve ε)
  have h₃ := congrArg (fun z:R => z*counts P.p P.root)
    (Field.div_mul_cancel (x:=ε) (by grind : (8:R)≠0))
  have h₄ := congrArg (fun z:R => z*counts P.p a)
    (Field.div_mul_cancel (x:=3*B) (by grind : (4:R)≠0))
  have := OrderedRing.mul_pos hε P.populated
  grind

theorem Residual.reduce (hr : Residual S B) (hf : Flat S) : Residual S (3*B/4) := by
  intro k ε he
  have h₂ := halve ε
  have h₃ := Field.div_mul_cancel (x:=ε) (by grind : (8:R)≠0)
  obtain ⟨N,hN⟩ := hr (k+1) _ (show 0<ε/8 by grind)
  obtain ⟨M,hM⟩ := hf k _ (show 0<ε/2 by grind)
  refine ⟨M+N,fun n hn a ht => advance he (hM n (by omega) a ht) ?_⟩
  intro b hb
  apply hN n (by omega) b
  rw [rows_next]
  exact List.mem_flatMap.mpr ⟨a,ht,hb⟩

theorem Residual.half (hr : Residual S B) (hf : Flat S) (hp : 0<B) :
    Residual S (B/2) := by
  apply (((hr.reduce hf).reduce hf).reduce hf).mono
  have h₁ := Field.div_mul_cancel (x:=3*B) (by grind : (4:R)≠0)
  have h₂ := Field.div_mul_cancel (x:=3*(3*B/4)) (by grind : (4:R)≠0)
  have h₃ := Field.div_mul_cancel (x:=3*(3*(3*B/4)/4)) (by grind : (4:R)≠0)
  have := halve B
  grind

theorem tail_small (ha : Accumulates R) (hf : Flat S) (ε : R) (he : 0<ε) :
    ∃ N,∀ n, N≤n → (S n).L (S n).root ≤ ε*counts (S n).p (S n).root := by
  have hy (j : Nat) : Residual S (CapShift101.width 3 j) := by
    induction j with
    | zero => exact Residual.start S
    | succ j ih => exact ih.half hf (width_pos (by grind : (0:R)<3) j)
  have hd := halve ε
  have hp : 0<ε/2 := by grind
  obtain ⟨j,hj⟩ := CapShift101.shrink (s:=3) ha hp
  obtain ⟨N,hN⟩ := hy j 0 _ hp
  refine ⟨N,fun n hn => ?_⟩
  have h₁ := hN n hn (S n).root (by rw [rows];exact List.mem_singleton.mpr rfl)
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_right (by grind : CapShift101.width 3 j≤ε/2)
    ((S n).future.conserved.1 (S n).root)
  have := congrArg (fun z:R => z*counts (S n).p (S n).root) hd
  grind

/-- Boundary exclusion and interior equality together eliminate location
    future at any fixed positive scale, with no lower density required at a child. -/
theorem positive_limit (ha : Accumulates R) (hm : Law μ)
    (hγ : 0<γ) (hA : CapInteriorArea101.Area Z μ γ)
    (hz : limit_sample S Z) (hg : Quiet S) (hτ : 0<τ)
    (hf : ∀ n, CapUI101.Full (S n).p τ (S n).root)
    (hs : ∀ n, Signed η (S n).v.z) :
    ∀ ε:R,0<ε → ∃ N,∀ n, N≤n → (S n).L (S n).root ≤ ε*counts (S n).p (S n).root := by
  obtain ⟨K,hK,hb⟩ := no_boundary ha hm hγ hA hz hg hτ hf hs
  exact tail_small ha (flat ha hm hA hz hK hb)

end
end CapVacuum101
