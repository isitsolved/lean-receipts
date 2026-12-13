import CapEqui101

/-!
# Uniform C1 on a populated finite tile

No regularity hypothesis on empirical angles or empirical positions.
The angular and positional discounted recurrences and full role frequencies
are used directly, before signed inward grouping or startup.
-/
namespace CapCoerce101
open Lean.Grind CapChart101 CapRoles101 CapRank101 CapBinary101 CapWide101
  CapAnchors101 CapProjection101 CapGaps101 CapRecords101 CapTrace101
  CapShell101 CapRich101 CapPairs101 CapCDF101 CapShift101 CapPlaced101
  CapSupport101 CapSplit101 CapSupply101 CapBarrier101 CapFuture101
  CapRoot101 CapRound101 CapUI101 CapTest101 CapProduct101 CapSlice101
  CapSlide101 CapScalar101 CapBump101 CapWindow101 CapJet101 CapAverage101
  CapActive101 CapRegular101 CapHats101 CapPhysical101 CapApproach101
  CapIdent101 CapOrder101 CapBuffer101 CapSequential101 CapPick101
variable {V I R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
  {r b η δ ρ τ A : R} {μ Z : State R} 
  {D m m₀ : Nat} {S : Nat → Batch V I R η A D m m₀}


open CapDiscrepancy101 CapBoxArea101 CapCover101
variable {a : Tag} {L G : Tag → R} {v : View V I R η A D m m₀} {p : Prepared v}
  {t : R}

theorem lines_positive (hτ : 0<τ) (hf : Full p τ a) (hh : 0<counts p a) (i : Role) :
    0 < (lines v.input.s η v.z v.X i).length := by
  have h (j k : Role) (hb : Before j k) :
      0<(lines v.input.s η v.z v.X j).length ∧ 0<(lines v.input.s η v.z v.X k).length := by
    have hl := OrderedRing.mul_pos hτ hh
    have hs := coverage hf hh hb
    unfold nPair at hs
    rw [products _ _ _ _ _ _ hb] at hs
    have hm : 0 < (cart (lines v.input.s η v.z v.X j)
        (lines v.input.s η v.z v.X k)).length := by
      apply Classical.byContradiction
      intro hh'
      have h₀ := (sub_choose (cart (lines v.input.s η v.z v.X j)
        (lines v.input.s η v.z v.X k)) (fun z => Half (tile p.J 0 a) (point v.X v.Y z))).length_le
      have h₁ : (choose (cart (lines v.input.s η v.z v.X j)
        (lines v.input.s η v.z v.X k)) (fun z => Half (tile p.J 0 a) (point v.X v.Y z))).length = 0 :=
        by omega
      rw [h₁,cnt_zero] at hs
      grind
    obtain ⟨z,hz⟩ := List.exists_mem_of_length_pos hm
    obtain ⟨y,hy,hz'⟩ := List.mem_flatMap.mp hz
    obtain ⟨x,hx,_⟩ := List.mem_map.mp hz'
    exact ⟨List.length_pos_of_mem hx,List.length_pos_of_mem hy⟩
  cases i with
  | A => exact (h .A .B True.intro).1
  | B => exact (h .A .B True.intro).2
  | C => exact (h .A .C True.intro).2
  | D => exact (h .A .D True.intro).2

theorem activated {c : R×R} (hτ : 0<τ) (hf : Full p τ a) (hh : 0<counts p a) (i : Role) :
    0 < response p a c i CapWindow101.full (fun _ => 1) := by
  unfold response CapSlice101.total weightedLines
  rw [mass_congr _ (g:=fun _ => (1:R)) (by
    intro z hz
    have h : Box 1 (v.X z) := ((mem_choose _ _).mp hz).2.1
    unfold tube CapWindow101.full
    rw [mask_true h]; grind),mass_const]
  have := cnt_pos (R:=R) (lines_positive hτ hf hh i)
  grind

noncomputable def initial (hτ : 0<τ) (hf : Full p τ a)
    (hh : 0<counts p a) (hs : Futures (counts p) p.E (tileScore p) L G)
    (ht : 0<t) (ht' : t≤1) : Batch V I R η A D m m₀ where
  v := v
  p := p
  root := a
  L := L
  G := G
  future := hs
  populated := hh
  c := (1/2,1/2)
  depth := 1/4
  inside := by
    have := halve (1:R)
    have := CapContract101.quarter_width (1:R)
    unfold Inside;dsimp only;grind
  H _ := CapWindow101.full
  lip _ := full_slope
  nonneg _ x := by
    unfold CapWindow101.full
    by_cases h : Box 1 x
    · rw [mask_true h];grind
    rw [mask_false h];grind
  test _ _ _ := 1
  active := activated (c:=(1/2,1/2)) hτ hf hh
  scale := t
  positive := ht
  bounded := ht'

theorem swing_le (hs : Futures (counts p) p.E (tileScore p) L G) (a : Tag) :
    swing (counts p) a ≤ L a := by
  have h₁ := hs.posRec a
  have h₂ : 0 ≤ CapFuture101.follow L a := mass_nonneg _ (fun b _ => (hs.posBound b).1)
  grind

def Coerce (V I : Type) (η A : R) (D m m₀ : Nat) (τ C κ : R) :=
  ∀ {v : View V I R η A D m m₀} (p : Prepared v) (a : Tag) (L G : Tag → R),
    Futures (counts p) p.E (tileScore p) L G → 0 < counts p a → Full p τ a →
    L a ≤ κ*counts p a → 8*swing (counts p) a ≤ L a+8*C*G a

def Bad (τ u : R) (P : Batch V I R η A D m m₀) :=
  Full P.p τ P.root ∧ Scaled P ∧ P.scale ≤ u ∧ Box u (rate P) ∧
    ¬8*swing (counts P.p) P.root ≤ P.L P.root

theorem counter (hr : PositiveRoots R) (hτ : 0<τ) {u : R} (hu : 0<u) (hu' : u≤1)
    (h : ¬Coerce V I η A D m m₀ τ (1/u) (u*u)) :
    ∃ P : Batch V I R η A D m m₀, Bad τ u P := by
  apply Classical.byContradiction
  intro h₀
  apply h
  intro v p a L G hs hh hf hb
  apply Classical.byContradiction
  intro h₁
  have h₂ := swing_le hs a
  have hg := (hs.angBound a).1
  have hu₀ : 1/u*u=1 := Field.div_mul_cancel (by grind)
  have hc : 0 < 1/u := by
    apply Classical.byContradiction
    intro hn
    have := OrderedRing.mul_le_mul_of_nonneg_right (by grind : 1/u ≤ 0) (by grind : 0 ≤ u)
    grind
  have hgp := OrderedRing.mul_nonneg (by grind : 0≤1/u) hg
  have hl : 0 < L a := by grind
  have hgl : G a ≤ u*L a := by
    have h₃ := OrderedRing.mul_le_mul_of_nonneg_left
      (by grind : 1/u*G a ≤ L a) (by grind : 0 ≤ u)
    have := congrArg (fun x => x*G a) hu₀
    grind
  have hle : L a/counts p a * counts p a = L a := Field.div_mul_cancel (by grind)
  have hl' : 0 ≤ L a/counts p a := le_mul_cancel hh (by grind)
  obtain ⟨t,ht,ht'⟩ := hr _ hl'
  have hscale : L a=counts p a*t*t := by
    have := congrArg (fun x => x*counts p a) ht'
    grind
  have ht₁ : 0<t := by
    by_cases h : t=0
    · rw [h] at hscale;grind
    grind
  have ht₂ : t≤u := by
    have hx : t*t≤u*u := le_mul_cancel hh (by grind)
    exact (box_of_sq (by grind) hx).2
  let P := initial hτ hf hh hs ht₁ (by grind)
  have hrate : rate P=G a/L a := by
    change G a/(counts p a*t*t)=G a/L a
    rw [← hscale]
  have hr' : Box u (rate P) := by
    rw [hrate]
    have he : G a/L a * L a=G a := Field.div_mul_cancel (by grind)
    have := OrderedRing.mul_pos hu hl
    exact ⟨le_mul_cancel hl (by grind),le_mul_cancel hl (by grind)⟩
  exact h₀ ⟨P,hf,hscale,ht₂,hr',by change ¬8*swing (counts p) a ≤ L a;grind⟩

theorem squeeze (ha : Accumulates R) {y : Nat → R} (h : ∀ n, Box (step R n) (y n)) :
    Tends y 0 := by
  intro e he
  obtain ⟨N,hN⟩ := late_step ha he
  exact ⟨N,fun n hn => by have := hN n hn;have := h n;unfold Box at *;grind⟩

theorem one_bound (R : Type) [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
    [Std.LawfulOrderLT R] [OrderedRing R] (n : Nat) : step R n ≤ 1 :=
  width_antitone (by grind : (0:R)<1) (Nat.zero_le n)

theorem uniform (ha : Accumulates R) (hc : Complete R) (hr : PositiveRoots R)
    (hm : Law μ) (hτ : 0<τ) :
    ∃ C κ : R, 0≤C ∧ 0<κ ∧ Coerce V I η A D m m₀ τ C κ := by
  apply Classical.byContradiction
  intro h
  have hu (n : Nat) : ∃ P : Batch V I R η A D m m₀, Bad τ (step R n) P := by
    have ht := step_pos R n
    apply counter hr hτ ht (one_bound R n)
    intro hn
    have he : 1/step R n*step R n=1 := Field.div_mul_cancel (by grind)
    have hh : 0≤1/step R n := le_mul_cancel ht (by grind)
    exact h ⟨_,_,hh,OrderedRing.mul_pos ht ht,hn⟩
  obtain ⟨S,hS⟩ := Classical.axiomOfChoice hu
  have ht : Tends (fun n => (S n).scale) 0 :=
    squeeze ha (fun n => by
      have := (S n).positive
      have := (hS n).2.2.1
      unfold Box
      grind)
  have hg : Tends (fun n => rate (S n)) 0 := squeeze ha (fun n => (hS n).2.2.2.1)
  obtain ⟨N,hN⟩ := CapEqui101.first ha hc hm hτ (fun n => (hS n).1) hg ht
    (fun n => (hS n).2.1)
  exact (hS N).2.2.2.2 (hN N (Nat.le_refl _))

end CapCoerce101

#print axioms CapCoerce101.lines_positive
#print axioms CapCoerce101.activated
#print axioms CapCoerce101.swing_le
#print axioms CapCoerce101.counter
#print axioms CapCoerce101.squeeze
#print axioms CapCoerce101.uniform
