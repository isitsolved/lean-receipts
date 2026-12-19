import CapReframe101
/-!
# From uniform prices to negligible empirical boundary collars
-/
namespace CapSmallCollar101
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

open CapReframe101
theorem nested_row (ha : a∈rows k root) (hb : b∈rows n a) :
    b∈rows (k+n) root := by
  induction n generalizing b with
  | zero =>
    rw [rows] at hb
    rw [List.mem_singleton] at hb
    rw [hb]
    exact ha
  | succ n ih =>
    rw [rows_next] at hb
    obtain ⟨u,hu,hb⟩ := List.mem_flatMap.mp hb
    rw [←Nat.add_assoc,rows_next]
    exact List.mem_flatMap.mpr ⟨u,ih hu,hb⟩

theorem level_price (hK : 0<K) (hb : Every P (k+n) K) (ha : a∈rows k P.root)
    (ht : b∈rows n a) :
    counts P.p b≤K*(step R n*step R n)*counts P.p P.root := by
  have h₁ := hb b (nested_row ha ht)
  have h₂ : step R (k+n) ≤ step R n :=
    width_antitone (by grind : (0:R)<1) (by omega)
  have h₃ : 0≤step R (k+n) := by have := CapCover101.step_pos R (k+n);grind
  have h₄ := OrderedRing.mul_le_mul_of_nonneg_left (mul_le h₃ h₃ h₂ h₂)
    (by grind : 0≤K)
  exact Std.IsPreorder.le_trans _ _ _ h₁ (OrderedRing.mul_le_mul_of_nonneg_right h₄
    (by have := P.populated;grind))

theorem sparse_box {F : I → R} (l : List I) (active : I → Prop)
    (hb : 0≤B) (hc : (CapBinary101.choose l active).length≤n)
    (h₁ : ∀ i∈l, Box B (F i)) (h₂ : ∀ i∈l, ¬active i → F i=0) :
    Box (cnt R n*B) (mass l F) := by
  have hu := sum_error l (f:=F) (g:=fun i => mask (active i) B) (by
    intro i hi
    by_cases ha : active i
    · rw [mask_true ha]
      exact h₁ i hi
    rw [mask_false ha,h₂ i hi ha]
    unfold Box;grind)
  rw [←mass_choose,mass_const] at hu
  have := OrderedRing.mul_le_mul_of_nonneg_right (cnt_mono hc) hb
  unfold Box at *
  grind

theorem atom_bounds (p : Prepared v) (a : Tag) (hh : Fits h) (i : Digit) (b : Tag) :
    Box (counts p b)
      (mass (tileAtoms p b) (CapQuarterError101.atom p a i h)) := by
  have hu := sum_error (tileAtoms p b) (f:=CapQuarterError101.atom p a i h)
    (g:=fun _ => (1:R)) (by
      intro e _
      have hv : 0≤applyAt p a (cut i h) e ∧ applyAt p a (cut i h) e≤1 :=
        cut_bounds hh i _ _
      unfold CapQuarterError101.atom CapCollar101.flag Box
      by_cases he : Half (tile p.J 0 (extend a i)) (v.pt e)
      · rw [mask_true he];grind
      rw [mask_false he];grind)
  rw [mass_const] at hu
  change Box (counts p b*1) _ at hu
  unfold Box at *
  grind

theorem collar_bound (hm : Law μ) (hK : 0<K) (hb : Every P (k+(n+1)) K)
    (ha : a∈rows k P.root) (i : Digit) (hh : Fits (step R (n+1))) :
    Box (cnt R 28*K*step R (n+1)*counts P.p P.root)
      (counts P.p (extend a i) - mass (tileAtoms P.p a) (applyAt P.p a (cut i (step R (n+1))))) := by
  let h := step R (n+1)
  let F := CapQuarterError101.atom P.p a i h
  let U := K*(h*h)*counts P.p P.root
  have hu : 0≤U := OrderedRing.mul_nonneg
    (OrderedRing.mul_nonneg (by grind : 0≤K) (sq_nonneg _)) (by have := P.populated;grind)
  have hx := sparse_box (F:=fun b => mass (tileAtoms P.p b) F)
    _ _ hu (rim_count P.p.gauge.pos a i (n+1)) (by
      intro b ht
      have hl := atom_bounds P.p a hh i b
      have hv := level_price hK hb ha ht
      unfold U F h
      unfold Box at *
      grind) (by
      intro b ht hn
      have := CapQuarterError101.no_charge hm P.p ht hh hn 0
      unfold cell at this
      unfold F h step
      grind)
  rw [level_mass,cnt_mul] at hx
  have he : cnt R 28*cnt R (2^(n+1))*U=cnt R 28*K*h*counts P.p P.root := by
    have := congrArg (fun x:R => x*(cnt R 28*K*h*counts P.p P.root)) (two_id (R:=R) (n+1))
    unfold U h at *
    grind
  rw [he] at hx
  unfold F CapQuarterError101.atom at hx
  rw [mass_sub,flag_sum] at hx
  exact hx


def Approx (P : Batch V I R η A D m m₀) (Z : State R) (k : Nat) (h ε : R) :=
  ∀ i₀:Nat, i₀<2^k → ∀ j₀:Nat, j₀<2^k → ∀ i:Digit,
    Box ε (CapApproach101.sample P (childTest (pin R k i₀ j₀) k i h) -
      Z (childTest (pin R k i₀ j₀) k i h))

theorem late_approx (hz : limit_sample S Z) (k : Nat) (hh : Fits h) (he : 0<ε) :
    ∃ N,∀ n, N≤n → Approx (S n) Z k h ε := by
  apply pins_late (Q:=fun n (z:R×R) => ∀ i:Digit,
    Box ε (CapApproach101.sample (S n) (childTest z k i h) - Z (childTest z k i h))) k
  intro z _
  apply CapFirst101.four_late
  intro i
  exact CapFollows101.fixed hz (test_lip hh z k i) ε he

def CloseChildren (P : Batch V I R η A D m m₀) (a : Tag) (ε : R) :=
  ∃ x:R,∀ i:Digit, Box (2*ε*counts P.p P.root) (counts P.p (extend a i)-x)

theorem combined (ha : Accumulates R) (hm : Law μ)
    (hA : CapInteriorArea101.Area Z μ γ) (hK : 0<K) (hb : Every P (k+(n+1)) K)
    (hh : Fits (step R (n+1))) (hs : cnt R 28*K*step R (n+1)≤ε)
    (hp : Approx P Z k (step R (n+1)) ε) (ht : a∈rows k P.root) :
    CloseChildren P a ε := by
  obtain ⟨i₀,j₀,hg⟩ := grid P.p.J ht
  refine ⟨counts P.p P.root * Z (childTest (pin R k i₀ j₀) k (false,false) (step R (n+1))), ?_⟩
  intro i
  have h₁ := collar_bound hm hK hb ht i hh
  have h₂ := hp i₀ hg.mx j₀ hg.my i
  rw [event_equal ha hm hA hh (pin_space hg.mx hg.my) i (false,false)] at h₂
  have h₃ := box_mul (show Box (counts P.p P.root) (counts P.p P.root) by
    unfold Box;have := P.populated;grind) h₂
  have h₄ := test_sum P hh i ht hg
  have h₅ := OrderedRing.mul_le_mul_of_nonneg_right hs
    (show 0≤counts P.p P.root by have := P.populated;grind)
  unfold Box at *
  grind

theorem uniform_children (ha : Accumulates R) (hm : Law μ)
    (hA : CapInteriorArea101.Area Z μ γ) (hz : limit_sample S Z) (hK : 0<K)
    (hb : CapBounded101.Bounded S K) (k : Nat) (he : 0<ε) :
    ∃ N,∀ n, N≤n → ∀ a∈rows k (S n).root, CloseChildren (S n) a ε := by
  obtain ⟨k₀,hb⟩ := hb
  have h₁ := OrderedRing.mul_pos (cnt_pos (R:=R) (by decide : 0<28)) hK
  have h₂ := Field.div_mul_cancel (x:=ε) (by grind : cnt R 28*K≠0)
  have h₃ : 0<ε/(cnt R 28*K) := by
    apply Classical.byContradiction
    intro hn
    have := OrderedRing.mul_nonneg (by grind : 0≤-(ε/(cnt R 28*K))) (by grind : 0≤cnt R 28*K)
    grind
  obtain ⟨n₀,hh⟩ := late_step ha h₃
  let n := n₀+k₀+2
  have h₄ : Fits (step R (n+1)) := CapFirst101.fits_width (by omega)
  have h₅ := OrderedRing.mul_le_mul_of_nonneg_right (hh (n+1) (by omega))
    (by grind : 0≤cnt R 28*K)
  obtain ⟨N₁,hp⟩ := late_approx hz k h₄ he
  obtain ⟨N₂,hr⟩ := hb (k+(n+1)) (by omega)
  exact ⟨N₁+N₂,fun t ht a hg => combined ha hm hA hK
    (hr t (by omega)) h₄ (by grind) (hp t (by omega)) hg⟩

end
end CapSmallCollar101
