import CapCrossPair101

/-!
# Uniform finite price of a small physical square

Point collars occupy at most 36 closed tiles at the matched scale.
All estimates use the actual four-quarter law, without integration.
-/
namespace CapCover101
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

open CapInward101 CapCrossPair101
abbrev step (R : Type) [Field R] (k : Nat) := CapShift101.width (1:R) k

variable {g₀ : Nat → R} {d₀ j₀ n : Nat} {T U : Tile R}
theorem step_pos (R : Type) [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
    [Std.LawfulOrderLT R] [OrderedRing R] (k : Nat) :
    0<step R k := width_pos (by grind) k

theorem late_step (ha : Accumulates R) (hh : 0<h) :
    ∃ N, ∀ k, N≤k → step R k ≤ h := by
  obtain ⟨N,hN⟩ := shrink (s:=1) ha hh
  exact ⟨N,fun _ hk => by
    have := width_antitone (by grind : (0:R)<1) hk
    unfold step
    grind⟩

theorem two_id (k : Nat) : cnt R (2^k)*step R k=1 := by
  induction k with
  | zero => rw [Nat.pow_zero,cnt_succ,cnt_zero];change (0+1)*(1:R)=1;grind
  | succ k ih =>
    rw [two_succ]
    change 2*cnt R (2^k)*(step R k/2)=1
    have hh := congrArg (fun x => cnt R (2^k)*x) (show step R k/2*2=step R k by
      exact halve _)
    grind

theorem four_id (k : Nat) : cnt R (4^k)*(step R k*step R k)=1 := by
  have he : 4^k=2^k*2^k := by rw [←Nat.mul_pow]
  rw [he,cnt_mul]
  have := congrArg (fun x : R => x*x) (two_id (R:=R) k)
  grind

theorem scarce {F : I → R} (l : List I) (active : I → Prop)
    (hb : 0≤B) (hc : (CapBinary101.choose l active).length≤n)
    (h₁ : ∀ i∈l, active i → F i≤B) (h₂ : ∀ i∈l, ¬active i → F i≤0) :
    mass l F≤cnt R n*B := by
  have hx := mass_le l (f:=F) (g:=fun i => mask (active i) B) (by
    intro i hi
    by_cases h : active i
    · rw [mask_true h];exact h₁ i hi h
    rw [mask_false h];exact h₂ i hi h)
  rw [←mass_choose,mass_const] at hx
  exact Std.IsPreorder.le_trans _ _ _ hx (OrderedRing.mul_le_mul_of_nonneg_right (cnt_mono hc) hb)

def Touch (J : R) (root : Tag) (z : R×R) (k : Nat) (a : Tag) :=
  ∃ q, Closed (tile J 0 a) q ∧ CapScalar101.Near (2*step R k) (norm (tile J 0 root) q) z

theorem touch_count (hJ : 0<J) (root : Tag) (z : R×R) (k : Nat) :
    (CapBinary101.choose (rows k root) (Touch J root z k)).length ≤ 36 := by
  let A := CapBinary101.choose (rows k root) (Touch J root z k)
  let T := tile J 0 root
  have hp := tile_pos hJ 0 root
  have witness (a : Tag) : ∃ p : Nat×Nat, a∈A → Grid T (tile J 0 a) k p.1 p.2 := by
    by_cases h : a∈A
    · obtain ⟨i,j,hg⟩ := grid J ((mem_choose _ _).mp h).1
      exact ⟨(i,j),fun _ => hg⟩
    · exact ⟨(0,0),fun h' => False.elim (h h')⟩
  let p : Tag → Nat×Nat := fun a => Classical.choose (witness a)
  let key (a : Tag) := (p a).1%6 + 6*((p a).2%6)
  have hg (a : Tag) (ha : a∈A) : Grid T (tile J 0 a) k (p a).1 (p a).2 :=
    Classical.choose_spec (witness a) ha
  have hkey (a : Tag) (_ha : a∈A) : key a∈List.range 36 := by
    apply List.mem_range.mpr
    unfold key
    omega
  have inj (a : Tag) (ha : a∈A) (b : Tag) (hb' : b∈A) (he : key a=key b) : a=b := by
    obtain ⟨ra,x,hx,hx'⟩ := (mem_choose _ _).mp ha
    obtain ⟨rb,y,hy,hy'⟩ := (mem_choose _ _).mp hb'
    have h₁ := hg a ha
    have h₂ := hg b hb'
    have hw := step_pos R k
    have hc : (4:R)+1 < cnt R 6 := by simp only [cnt_succ,cnt_zero];grind
    have hs := h₁.coord hp hx
    have ht := h₂.coord hp hy
    unfold CapScalar101.Near Box at hx' hy'
    unfold key at he
    have hx₀ := gap_eq hw hs.1 ht.1 (by unfold Box;grind) hc (by omega)
    have hy₀ := gap_eq hw hs.2 ht.2 (by unfold Box;grind) hc (by omega)
    apply same_lo hJ ra rb
    exact Prod.ext (by rw [h₁.x,h₂.x,hx₀]) (by rw [h₁.y,h₂.y,hy₀])
  have hN : A.Nodup := (nodup k root).sublist (sub_choose _ _)
  have hm := mass_inj A (List.range 36) key (fun _ => (1:R))
    (fun _ => by grind) hN hkey inj
  rw [mass_const,mass_const,List.length_range] at hm
  change A.length≤36
  apply Classical.byContradiction
  intro h
  have hm' := cnt_mono (R:=R) (by omega : 36+1≤A.length)
  rw [cnt_succ] at hm'
  grind

def halo (z : R×R) (h : R) := xy z.1 (2*h) z.2 (2*h)

theorem halo_lip (z : R×R) (hh : 0<h) : Lip (2*h+2*h) (halo z h) :=
  lip_xy (by grind) (by grind) _ _

theorem halo_mem (hz : halo z h x y≠0) : CapScalar101.Near (2*h) (x,y) z :=
  CapPropagation101.hat_here z _ _ _ hz

theorem halo_bounds (hh : 0<h) (z : R×R) (x y : R) :
    0≤halo z h x y ∧ halo z h x y≤4*h*h := by
  obtain ⟨h₁,h₂⟩ := tent_bounds (by grind : 0≤2*h) z.1 x
  obtain ⟨h₃,h₄⟩ := tent_bounds (by grind : 0≤2*h) z.2 y
  refine ⟨OrderedRing.mul_nonneg h₁ h₃,?_⟩
  unfold halo xy
  have := mul_le h₁ h₃ h₂ h₄
  grind

theorem halo_high (hh : 0<h) (hq : CapScalar101.Near h q z) :
    h*h≤halo z h q.1 q.2 := by
  unfold CapScalar101.Near Box at hq
  exact mul_le (by grind) (by grind)
    (tent_high (by unfold Box;grind) (by grind) (by unfold Box;grind))
    (tent_high (by unfold Box;grind) (by grind) (by unfold Box;grind))

theorem halo_inside (hh : 0<h) (hz : Inside (3*h) z) :
    CapInteriorArea101.Interior h (halo z h) := by
  intro x y hn
  have h₀ := halo_mem hn
  unfold Inside at *
  unfold CapScalar101.Near Box at h₀
  grind

theorem avg_inactive (hm : Law μ) (p : Prepared v) (root a : Tag)
    (hf : Lip C f)
    (hz : ∀ z, Closed (tile p.J 0 a) z → CapCellMean101.read (tile p.J 0 root) f z=0) :
    CapCellMean101.avg μ p root f a=0 := by
  have hh := avg_box hm p root a hf (B:=0) (fun z h => by rw [hz z h];unfold Box;grind)
  unfold Box at *
  grind

theorem sparse_area (hm : Law μ) (p : Prepared v) (root : Tag)
    (hf : Lip C f) (hb : 0≤B) (height : ∀ x y, Box B (f x y))
    (active : Tag → Prop) (hc : (CapBinary101.choose (rows k root) active).length≤n)
    (hz : ∀ a∈rows k root, ¬active a → ∀ z, Closed (tile p.J 0 a) z →
      CapCellMean101.read (tile p.J 0 root) f z=0) :
    μ f ≤ cnt R n*B*(step R k*step R k) := by
  have hv := scarce (F:=CapCellMean101.avg μ p root f) _ _ hb hc
    (fun a _ _ => (avg_box hm p root a hf (fun _ _ => height _ _)).2)
    (fun a ha h => by rw [avg_inactive hm p root a hf (hz a ha h)];grind)
  rw [avg_sum hm p root k hf] at hv
  have he := OrderedRing.mul_le_mul_of_nonneg_right hv (sq_nonneg (step R k))
  have hq : cnt R (4^k)*μ f*(step R k*step R k)=μ f := by
    have := congrArg (fun x : R => x*μ f) (four_id (R:=R) k)
    grind
  rw [hq] at he
  exact he

theorem halo_area (hm : Law μ) (p : Prepared v) (root : Tag) (k : Nat) (z : R×R) :
    μ (halo z (step R k))≤cnt R 36*(4*step R k*step R k)*(step R k*step R k) := by
  have hp := step_pos R k
  refine sparse_area hm p root (halo_lip z hp) (by have := sq_nonneg (step R k);grind)
    (fun x y => by have := halo_bounds hp z x y;unfold Box;grind)
    _ (touch_count p.gauge.pos root z k) ?_
  intro a _ hn q hq
  apply Classical.byContradiction
  intro hh
  exact hn ⟨q,hq,halo_mem hh⟩

end
end CapCover101

#print axioms CapCover101.touch_count
#print axioms CapCover101.halo_area
