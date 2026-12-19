import CapCellMean101

/-!
# Scale-free finite strip discrepancy

The scale is the square root of the actual location future divided by
the root count. Each fixed dyadic depth becomes admissible eventually.
The quantitative bound is expressed after division by both root count
and scale, so that no total-variation control is lost in the limit.
-/
namespace CapDiscrepancy101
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

open CapBoxArea101 CapCellMean101
variable {P : Batch V I R η A D m m₀} {S : Nat → Batch V I R η A D m m₀}
  {x y t : R} {n j : Nat}
def Scaled (P : Batch V I R η A D m m₀) :=
  P.L P.root=counts P.p P.root*P.scale*P.scale

def Tiny (s : R) (k : Nat) :=
  6*(cnt R (4^k)*s)*(cnt R (4^k)*s)≤cnt R (3^k)

def density (P : Batch V I R η A D m m₀) (k : Nat) :=
  counts P.p P.root / cnt R (4^k)

def signal (P : Batch V I R η A D m m₀) (μ : State R) (f : Fn R) :=
  (sample P f-μ f)/P.scale

theorem density_pos (P : Batch V I R η A D m m₀) (k : Nat) :
    0≤density P k ∧ cnt R (4^k)*density P k=counts P.p P.root := by
  have hp := cnt_pos (R:=R) (Nat.pow_pos (n:=k) (by omega : 0<4))
  have he : cnt R (4^k)*density P k=counts P.p P.root := by
    unfold density
    have := Field.div_mul_cancel (x:=counts P.p P.root) (by grind : cnt R (4^k)≠0)
    grind
  exact ⟨le_mul_cancel hp (by have := P.populated;grind),he⟩

theorem small (hs : Scaled P) (ht : Tiny P.scale k) :
    6*counts P.p P.root*P.L P.root≤cnt R (3^k)*density P k*density P k := by
  have he := (density_pos P k).2
  unfold Tiny at ht
  have hh := OrderedRing.mul_le_mul_of_nonneg_right ht (sq_nonneg (density P k))
  unfold Scaled at hs
  rw [hs,←he]
  grind

theorem scaled (ha : Accumulates R) (hs : Scaled P) (ht : Tiny P.scale k)
    {F : V×V → R} {A : Tag → R} (active : Tag → Prop)
    (hn : (choose (rows k P.root) active).length≤n*2^k)
    (hf : ∀ a∈rows k P.root, active a → CellTest P.p F A B a)
    (hz : ∀ a∈rows k P.root, ¬active a → cell P.p F A (density P k) a=0)
    (he : mass (tileAtoms P.p P.root) F-density P k*mass (rows k P.root) A =
      counts P.p P.root*P.scale*x) :
    cnt R (3^k)*(x*x)≤36*B*B*cnt R n*cnt R (2^k) := by
  obtain ⟨h₁,h₂⟩ := density_pos P k
  have hh := thin ha P.future h₁ h₂ (small hs ht) active hf hz
  dsimp only at hh
  rw [he] at hh
  have hp := P.populated
  have hq := P.positive
  have hc := cnt_mono (R:=R) hn
  rw [cnt_mul] at hc
  have h₃ := OrderedRing.mul_le_mul_of_nonneg_left hc (sq_nonneg B)
  have h₄ := OrderedRing.mul_le_mul_of_nonneg_right h₃ (sq_nonneg (counts P.p P.root*P.scale))
  unfold Scaled at hs
  rw [hs] at hh
  have hv := OrderedRing.mul_pos hp hq
  apply le_mul_cancel (OrderedRing.mul_pos hv hv)
  grind

theorem norm_signal (hm : Law μ) (P : Batch V I R η A D m m₀) (k : Nat)
    (hf : Lip C f) :
    mass (tileAtoms P.p P.root) (applyAt P.p P.root f)-
      density P k*mass (rows k P.root) (CapCellMean101.avg μ P.p P.root f) =
        counts P.p P.root*P.scale*signal P μ f := by
  have hp := P.positive
  have he := Field.div_mul_cancel (x:=sample P f-μ f) (by grind : P.scale≠0)
  have h₁ := (density_pos P k).2
  rw [←batch_id,avg_sum hm P.p P.root k hf]
  unfold signal
  grind

theorem physical_strip (ha : Accumulates R) (hm : Law μ)
    (hs : Scaled P) (ht : Tiny P.scale k) (hf : Lip C f)
    (hB : C*width 1 k≤B) (hsz : ∀ x y, Box B (f x y))
    {w s L : R} (hw : Box 1 w) (hn : 0<n) (hu : 2*L+2<cnt R n)
    (hh : ∀ x y, f x y≠0 → Box (L*width 1 k) (w*x+y-s)) :
    cnt R (3^k)*(signal P μ f*signal P μ f)≤36*B*B*cnt R n*cnt R (2^k) := by
  let active := fun a => Hits false w s L (tile P.p.J 0 P.root) (tile P.p.J 0 a) k
  have hcnt := strip_count (k:=k) (root:=P.root) (s:=s) P.p.gauge.pos false hw hn hu
    active (fun _ _ h => h)
  refine scaled ha hs ht active hcnt (fun a h _ => tested hm P.p h hf hB
    (fun _ _ => hsz _ _)) ?_ (norm_signal hm P k hf)
  intro a _ hn'
  apply inactive hm P.p P.root a hf
  intro z hz
  apply Classical.byContradiction
  intro h
  exact hn' ⟨z,hz,hh _ _ h⟩

theorem eventually_tiny (hs : Tends (fun n => (S n).scale) 0) (k : Nat) :
    ∃ N, ∀ n, N≤n → Tiny (S n).scale k := by
  have ht := (tend_const (cnt R (4^k))).mul hs
  have hv := ((tend_const 6).mul ht).mul ht
  obtain ⟨N,hN⟩ := hv (cnt R (3^k)) (cnt_pos (Nat.pow_pos (by omega)))
  refine ⟨N,?_⟩
  intro n hn
  have hh := hN n hn
  unfold Box at *
  unfold Tiny
  grind

theorem tends_le {X : Nat → R} (hx : Tends X x)
    (h : ∃ N, ∀ n, N≤n → X n≤y) : x≤y := by
  apply Classical.byContradiction
  intro he
  have hh := halve (x-y)
  obtain ⟨N,hN⟩ := hx ((x-y)/2) (by grind)
  obtain ⟨M,hM⟩ := h
  have h₁ := hN (N+M) (by omega)
  have h₂ := hM (N+M) (by omega)
  unfold Box at *
  grind

theorem limit_strip (ha : Accumulates R) (hm : Law μ)
    (hs : ∀ j, Scaled (S j))
    (ht : Tends (fun j => (S j).scale) 0) (hz : Follows (corrected S μ) Z)
    (hf : Lip C f) (hB : C*width 1 k≤B) (hsz : ∀ x y, Box B (f x y))
    {w s L : R} (hw : Box 1 w) (hn : 0<n) (hu : 2*L+2<cnt R n)
    (hh : ∀ x y, f x y≠0 → Box (L*width 1 k) (w*x+y-s)) :
    cnt R (3^k)*(Z f*Z f)≤36*B*B*cnt R n*cnt R (2^k) := by
  have h₁ := CapFollows101.fixed hz hf
  apply tends_le ((tend_const _).mul (h₁.mul h₁))
  obtain ⟨N,hN⟩ := eventually_tiny ht k
  exact ⟨N,fun j hj => physical_strip ha hm (hs j) (hN j hj) hf hB hsz hw hn hu hh⟩

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem two_succ (k : Nat) : cnt R (2^(k+1))=2*cnt R (2^k) := by
  rw [Nat.pow_succ,cnt_mul,cnt_succ,cnt_succ,cnt_zero]
  grind

theorem power_gap (k : Nat) :
    (cnt R k+2)*cnt R (2^k)≤2*cnt R (3^k) := by
  induction k with
  | zero => rw [Nat.pow_zero,cnt_succ,cnt_zero];grind
  | succ k ih =>
    have := OrderedRing.mul_nonneg (cnt_nonneg (R:=R) k) (cnt_nonneg (R:=R) (2^k))
    rw [cnt_succ,two_succ,three_succ]
    grind

theorem geometric (ha : Accumulates R) (C : R) (hy : 0<y) :
    ∃ N : Nat, ∀ k : Nat, N≤k → C*cnt R (2^k) ≤ y*cnt R (3^k) := by
  obtain ⟨N,hN⟩ := CapContract101.above ha hy (2*C)
  refine ⟨N,?_⟩
  intro k hk
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_right (cnt_mono (R:=R) hk) (by grind : 0≤y)
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_right
    (by grind : 2*C≤(cnt R k+2)*y) (cnt_nonneg (R:=R) (2^k))
  have h₃ := OrderedRing.mul_le_mul_of_nonneg_left (power_gap k) (by grind : 0≤y)
  grind

theorem box_of_sq (hy : 0≤y) (hx : x*x≤y*y) : Box y x := by
  by_cases h₁ : x>y
  · have := OrderedRing.mul_pos (by grind : 0<x-y) (by grind : 0<x+y)
    grind
  by_cases h₂ : x< -y
  · have := OrderedRing.mul_pos (by grind : 0<y-x) (by grind : 0< -x-y)
    grind
  unfold Box
  grind

theorem apply_gap {C A w b : R} (hb : 0<b)
    (hg : 36*C*C*cnt R n*A*A*cnt R (2^k)≤(b*b)*cnt R (3^k))
    (hx : cnt R (3^k)*(x*x)≤36*(C*(w*w))*(C*(w*w))*cnt R n*cnt R (2^k)) :
    Box (b*(w*w)) (A*x) := by
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_left hx (sq_nonneg A)
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_right hg (sq_nonneg (w*w))
  apply box_of_sq (OrderedRing.mul_nonneg (by grind : 0≤b) (sq_nonneg w))
  apply le_mul_cancel (cnt_pos (R:=R) (Nat.pow_pos (n:=k) (by omega : 0<3)))
  grind

theorem pull_strip {w s d t : R} {c : R×R} (hd : d≠0) (x y : R)
    (hh : Box w (axis c t d x y-s)) :
    Box ((1+d⁻¹*d⁻¹)*w) (t*x+y-(proj t c+d⁻¹*s)) := by
  have he := Field.mul_inv_cancel hd
  have h₁ := box_mul (scalar_box d⁻¹) hh
  have h₂ : d⁻¹*(axis c t d x y-s)=t*x+y-(proj t c+d⁻¹*s) := by
    unfold axis proj
    grind
  rw [h₂] at h₁
  exact h₁

theorem thin_limit (ha : Accumulates R) (hm : Law μ)
    (hs : ∀ j, Scaled (S j)) (ht : Tends (fun j => (S j).scale) 0)
    (hz : Follows (corrected S μ) Z)
    {t u a d L : R} (hc : Chart t u a d L)
    (c : R×R) (K : R) (hr : 0<r) : Thin r (pull c t u a d K Z) := by
  intro s _ b hb
  let C := 1+16*L
  have hl : 0≤L := by have := hc.one;unfold Box at *;grind
  have h₁ := lip_axis hc.left hc.one c
  have h₂ := lip_axis hc.right hc.two c
  obtain ⟨n,hn,hu⟩ := enough ha (1+d⁻¹*d⁻¹)
  obtain ⟨N,hN⟩ := geometric ha (36*C*C*cnt R n*K*K) (OrderedRing.mul_pos hb hb)
  obtain ⟨M,hM⟩ := shrink (s:=1) ha hr
  let k := N+M
  let w := width (1:R) k
  have hw : 0<w := width_pos (by grind) k
  have hw' : w≤r := by
    have := width_antitone (by grind : (0:R)<1) (by omega : M≤k)
    unfold w
    grind
  refine ⟨w,hw,hw',?_⟩
  intro f hf
  have hf' : Lip (4*w) f := ⟨by grind,hf.2.2⟩
  have hk : (4*w)*(2*L+2*L)*width 1 k≤C*(w*w) := by
    have := sq_nonneg w
    change (4*w)*(2*L+2*L)*w≤_
    unfold C
    grind
  have hsz (x y : R) : Box (C*(w*w)) (f (axis c t a x y) (axis c u d x y)) := by
    have := hf.2.1 (axis c t a x y) (axis c u d x y)
    have := OrderedRing.mul_nonneg hl (sq_nonneg w)
    unfold C
    unfold Box at *
    grind
  have hsup (x y : R) (h : f (axis c t a x y) (axis c u d x y)≠0) :
      Box ((1+d⁻¹*d⁻¹)*width 1 k) (u*x+y-(proj u c+d⁻¹*s)) :=
    pull_strip hc.y x y (hf.1 _ _ h)
  have hi := limit_strip ha hm hs ht hz (chain h₁ h₂ hf') hk hsz hc.right hn hu hsup
  exact apply_gap hb (hN k (by omega)) hi

end
end CapDiscrepancy101

#print axioms CapDiscrepancy101.scaled
#print axioms CapDiscrepancy101.physical_strip
#print axioms CapDiscrepancy101.thin_limit
