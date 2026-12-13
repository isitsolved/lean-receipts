import CapBoxArea101

/-!
# Algebraic and stability consequences of moving-test convergence

The first-order corrected tests need not have uniformly bounded variation.
The stronger moving-test convergence supplies just the stability necessary
for dyadic interpolation.
-/
namespace CapFollows101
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

open CapBoxArea101
variable {Y : Nat → State R} {S : Nat → Batch V I R η A D m m₀}
theorem fixed (hy : Follows Y Z) (hf : Lip C f) :
    Tends (fun n => Y n f) (Z f) := by
  intro ε hε
  obtain ⟨E,hE,N,hN⟩ := hy _ _ hf ε hε
  exact ⟨N,fun n hn => hN n hn f hf (fun _ _ _ => by unfold Box;grind)⟩

theorem stable (hy : Follows Y Z) (s : R) : Stable s Z := by
  intro C f F hf _ hF _ ht ε hε
  have := halve ε
  obtain ⟨E,hE,N,hN⟩ := hy _ _ hf (ε/2) (by grind)
  obtain ⟨M,hM⟩ := ht E hE
  refine ⟨M,?_⟩
  intro n hn
  obtain ⟨K,hK⟩ := fixed hy (hF n) (ε/2) (by grind)
  have hs := hN (N+K) (by omega) _ (hF n) (fun x y _ => hM n hn x y)
  have ht' := hK (N+K) (by omega)
  unfold Box at *
  grind

theorem congr (hy : Follows Y Z) {U : State R}
    (hu : Follows Y U) (hf : Lip C f) : Z f=U f :=
  (fixed hy hf).unique (fixed hu hf)

theorem algebra (hy : Follows Y Z) (ha : ∀ n, Algebra (Y n)) : Algebra Z := by
  constructor
  · intro C E f g hf hg
    have h₁ := fixed hy (hf.add hg)
    have h₂ := (fixed hy hf).add (fixed hy hg)
    exact Tends.unique (h₁.congr (fun n => (ha n).add hf hg)) h₂
  · intro C f hf a
    have h₁ := fixed hy (hf.scale a)
    have h₂ := (tend_const a).mul (fixed hy hf)
    exact Tends.unique (h₁.congr (fun n => (ha n).scale hf a)) h₂

theorem sample_alg (p : Batch V I R η A D m m₀) : Algebra (sample p) := by
  constructor
  · intro C E f g _ _
    unfold sample mean
    dsimp only
    rw [mass_add]
    simp only [Field.div_eq_mul_inv]
    grind
  · intro C f _ a
    unfold sample mean
    dsimp only
    rw [mass_mul]
    simp only [Field.div_eq_mul_inv]
    grind

theorem sample_mono (p : Batch V I R η A D m m₀)
    (h : ∀ x y, CapApproach101.unit x y → f x y≤g x y) : sample p f≤sample p g := by
  apply le_mul_cancel p.populated
  unfold sample
  change cnt R (tileAtoms p.p p.root).length * _≤cnt R (tileAtoms p.p p.root).length * _
  rw [expand_mean,expand_mean]
  apply mass_le
  intro z hz
  have hz' := mem_atTag.mp hz
  have hu := (norm_half (tile_pos p.p.gauge.pos 0 p.root) _).mpr hz'.2
  apply h
  unfold Half CapProduct101.unit at hu
  unfold CapApproach101.unit
  grind

theorem corrected_alg (hm : Algebra μ) (n : Nat) :
    Algebra (corrected S μ n) := by
  constructor
  · intro C E f g hf hg
    unfold corrected
    rw [(sample_alg _).add hf hg,hm.add hf hg]
    simp only [Field.div_eq_mul_inv]
    grind
  · intro C f hf a
    unfold corrected
    rw [(sample_alg _).scale hf a,hm.scale hf a]
    simp only [Field.div_eq_mul_inv]
    grind

theorem signed (hm : Algebra μ) (hy : Follows (corrected S μ) Z) :
    Algebra Z ∧ ∀ s : R, 0<s → Stable s Z :=
  ⟨algebra hy (corrected_alg hm),fun s _ => stable hy s⟩

theorem monotone (hy : Follows (fun n => sample (S n)) Z)
    (hf : Lip C f) (hg : Lip E g)
    (h : ∀ x y, CapApproach101.unit x y → f x y≤g x y) : Z f≤Z g := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨n,hn'⟩ := fixed hy hf ((Z f-Z g)/4) (by have := CapContract101.quarter_width (Z f-Z g);grind)
  obtain ⟨m,hm'⟩ := fixed hy hg ((Z f-Z g)/4) (by have := CapContract101.quarter_width (Z f-Z g);grind)
  have h₁ := hn' (n+m) (by omega)
  have h₂ := hm' (n+m) (by omega)
  have := sample_mono (S (n+m)) h
  have := CapContract101.quarter_width (Z f-Z g)
  unfold Box at *
  grind

theorem positive (hy : Follows (fun n => sample (S n)) Z) :
    Algebra Z ∧ (∀ s : R, 0<s → Stable s Z) ∧ CapPropagation101.Positive Z :=
  ⟨algebra hy (fun n => sample_alg (S n)),fun s _ => stable hy s,
    fun hf hg h => monotone hy hf hg (fun x y _ => h x y)⟩
theorem Law_pos (hm : Law μ) (hf : Lip C f)
    (hz : ∀ x y, CapApproach101.unit x y → 0≤f x y) : 0≤μ f := by
  have := hm.mono (lip_const 0) hf hz
  rw [hm.constant] at this
  exact this

theorem quarter_pos (hm : Law μ) (hf : Lip C f)
    (hz : ∀ x y, CapApproach101.unit x y → 0≤f x y)
    {i : Digit} (hi : 0<μ (quarter i f)) : 0<μ f := by
  have hp (j : Digit) := Law_pos hm (lip_quarter j hf)
    (fun x y h => hz _ _ (unit_quarter j h))
  have h₁ := hp (false,false)
  have h₂ := hp (false,true)
  have h₃ := hp (true,false)
  have h₄ := hp (true,true)
  have hs := hm.split hf
  simp only [digits,mass_cons,mass_nil] at hs
  rcases i with ⟨x,y⟩
  cases x <;> cases y <;> grind

theorem half_id (x : R) (hx : 0≤x) (hx' : x≤1) :
    ∃ b : Bool, ∃ u : R, 0≤u ∧ u≤1 ∧ edge R b+u/2=x := by
  have := halve (1:R)
  by_cases h : x≤1/2
  · exact ⟨false,2*x,by grind,by grind,by have := halve (2*x);unfold edge;grind⟩
  · exact ⟨true,2*x-1,by grind,by grind,by have := halve (2*x-1);unfold edge;grind⟩

theorem mass_at (hm : Law μ) (k : Nat) {u v b : R} (hb : 0<b)
    (hf : Lip C f) (hz : ∀ x y, CapApproach101.unit x y → 0≤f x y)
    (hu : CapApproach101.unit u v)
    (hl : ∀ x y, Box (width 1 k) (x-u) → Box (width 1 k) (y-v) → b≤f x y) :
    0<μ f := by
  induction k generalizing C f u v with
  | zero =>
    have hh := hm.mono (lip_const b) hf
      (fun x y h => hl x y (by unfold CapApproach101.unit at *;unfold Box;rw [CapShift101.width];grind)
        (by unfold CapApproach101.unit at *;unfold Box;rw [CapShift101.width];grind))
    rw [hm.constant] at hh
    grind
  | succ k ih =>
    obtain ⟨i,x,hx,hx',h₁⟩ := half_id u hu.1 hu.2.1
    obtain ⟨j,y,hy,hy',h₂⟩ := half_id v hu.2.2.1 hu.2.2.2
    apply quarter_pos hm hf hz (i:=(i,j))
    refine ih (lip_quarter _ hf) (fun a b h => hz _ _ (unit_quarter _ h))
      (u:=x) (v:=y) ⟨hx,hx',hy,hy'⟩ ?_
    intro a b ha hb'
    have := halve a
    have := halve b
    have := halve x
    have := halve y
    have := halve (width 1 k : R)
    unfold CapBoxArea101.quarter
    apply hl <;> rw [CapShift101.width] <;> unfold Box at * <;> grind

theorem full (ha : Accumulates R) (hm : Law μ) : CapPropagation101.Full μ := by
  intro p δ hp h hh
  have hx := halve h
  have hh' : 0<h/2 := by grind
  obtain ⟨k,hk⟩ := shrink (s:=1) ha hh'
  have hp' : CapApproach101.unit p.1 p.2 := by
    unfold Inside at hp
    unfold CapApproach101.unit
    grind
  have hb := OrderedRing.mul_pos hh' hh'
  have h₁ : 0≤h := by grind
  apply mass_at hm k hb (lip_xy h₁ h₁ _ _)
    (fun x y _ => OrderedRing.mul_nonneg (tent_bounds h₁ _ _).1 (tent_bounds h₁ _ _).1) hp'
  intro x y h₂ h₃
  exact mul_le (by grind) (by grind)
    (tent_high (s:=p.1) (x:=x) (h:=h) (by unfold Box at *;grind) (by grind)
      (by unfold Box at *;grind))
    (tent_high (s:=p.2) (x:=y) (h:=h) (by unfold Box at *;grind) (by grind)
      (by unfold Box at *;grind))

end
end CapFollows101

#print axioms CapFollows101.signed
#print axioms CapFollows101.positive
#print axioms CapFollows101.full
