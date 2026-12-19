import CapStartup101

import CapSpot101
import CapVacuum101

/-!
# Uniform C2 for a finite interior probe certificate
-/
namespace CapWarm101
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
  {r b η δ ρ τ A : R} {μ Z : State R} {c : R×R}
  {D m m₀ : Nat} {S : Nat → Batch V I R η A D m m₀}


open CapStartup101 CapCoerce101 CapGerm101 CapCover101 CapSigned101
  CapCrossPair101 CapBoxArea101
variable {w β ε : R} {U : List (R×R)} {P : Batch V I R η A D m m₀}

theorem finite_fixed (hz : Follows (fun n => CapApproach101.sample (S n)) Z)
    (hw : 0<w) (he : 0<ε) (U : List (R×R)) :
    ∃ N, ∀ n, N≤n → ∀ u∈U,
      Box ε (CapApproach101.sample (S n) (bumpAt w u)-Z (bumpAt w u)) := by
  induction U with
  | nil => exact ⟨0,by simp⟩
  | cons a l ih =>
    obtain ⟨N,hN⟩ := ih
    obtain ⟨M,hM⟩ := CapFollows101.fixed hz (bump_lip hw a) ε he
    refine ⟨M+N,?_⟩
    intro n hn u hu
    rcases List.mem_cons.mp hu with h|h
    · subst u; exact hM n (by omega)
    exact hN n (by omega) u h

theorem spots (ha : Accumulates R) (hc : Complete R)
    (hz : Follows (fun n => CapApproach101.sample (S n)) Z)
    (hw : 0<w) (hb : 0<β) (hs : ∀ n, Seed ρ w β U (S n)) :
    ∃ x y, Inside (1/16) x ∧ x≠y ∧ CapScalar101.Near ρ x y ∧
      CapPropagation101.Spot Z x ∧ CapPropagation101.Spot Z y := by
  have h := halve β
  obtain ⟨hd,_,hp⟩ := CapFollows101.positive hz
  obtain ⟨N,hN⟩ := finite_fixed hz hw (by grind : 0<β/2) U
  have ht (u : R×R) (hu : u∈U)
      (h' : β≤CapApproach101.sample (S N) (bumpAt w u)) :
      ∃ p, CapScalar101.Near (2*w) u p ∧ CapPropagation101.Spot Z p := by
    have := hN N (Nat.le_refl _) u hu
    have h₂ : 0 < Z (bumpAt w u) := by unfold Box at *;grind
    exact CapSpot101.inside (c:=u) ha hc hp hd (by grind : 0<2*w) h₂
  obtain ⟨u,hu,v,hv,hd',h₁,h₂⟩ := hs N
  obtain ⟨x,hx,hx'⟩ := ht u hu h₁
  obtain ⟨y,hy,hy'⟩ := ht v hv h₂
  obtain ⟨hi,hn,hc'⟩ := hd' x y hx hy
  exact ⟨x,y,hi,hn,hc',hx',hy'⟩

theorem limit (ha : Accumulates R) (hc : Complete R) (hm : Law μ)
    (h : Small η (1/16) r b ρ)
    (hτ : 0<τ) (hf : ∀ n, Full (S n).p τ (S n).root)
    (hs : ∀ n, Signed η (S n).v.z)
    (hg : Tends (fun n => rate (S n)) 0)
    (hy : Follows (fun n => CapApproach101.sample (S n)) Z)
    (ht : ∀ n, (S n).scale=1)
    (hw : 0<w) (hb : 0<β) (hsd : ∀ n, Seed ρ w β U (S n)) (he : 0<ε) :
    ∃ N,∀ n, N≤n → (S n).L (S n).root ≤ ε*counts (S n).p (S n).root := by
  obtain ⟨x,y,hi,hn,hc',hx,hy'⟩ := spots ha hc hy hw hb hsd
  obtain ⟨γ,hγ,hA,_⟩ := positive_interior ha hc hm hτ hf hg hy ht h hi hx hy' hn hc'
  have hq : Quiet S := hg.congr (by
    intro n
    unfold rate
    rw [ht n,Semiring.mul_one,Semiring.mul_one])
  exact CapVacuum101.positive_limit ha hm hγ hA hy hq hτ hf hs ε he

def Cooling (V I : Type) (η A : R) (D m m₀ : Nat)
    (τ ρ w β : R) (U : List (R×R)) (ε g : R) :=
  ∀ P : Batch V I R η A D m m₀, P.scale=1 →
    Full P.p τ P.root → Signed η P.v.z → Seed ρ w β U P →
    P.G P.root ≤ g*counts P.p P.root → P.L P.root ≤ ε*counts P.p P.root

theorem uniform (ha : Accumulates R) (hc : Complete R) (hm : Law μ)
    (h : Small η (1/16) r b ρ)
    (hτ : 0<τ) (hw : 0<w) (hb : 0<β) (U : List (R×R)) (he : 0<ε) :
    ∃ g : R, 0<g ∧ Cooling V I η A D m m₀ τ ρ w β U ε g := by
  apply Classical.byContradiction
  intro hn
  have h₀ (n : Nat) : ∃ P : Batch V I R η A D m m₀, P.scale=1 ∧
      Full P.p τ P.root ∧ Signed η P.v.z ∧ Seed ρ w β U P ∧
      P.G P.root ≤ step R n*counts P.p P.root ∧ ¬P.L P.root ≤ ε*counts P.p P.root := by
    apply Classical.byContradiction
    intro h'
    apply hn
    refine ⟨step R n,step_pos R n,?_⟩
    intro P ht hf hs hd hg
    exact Classical.byContradiction (fun hl => h' ⟨P,ht,hf,hs,hd,hg,hl⟩)
  obtain ⟨S,hS⟩ := Classical.axiomOfChoice h₀
  have hg : Tends (fun n => rate (S n)) 0 := by
    apply squeeze ha
    intro n
    have h₁ := rate_id (S n)
    rw [(hS n).1,Semiring.mul_one,Semiring.mul_one] at h₁
    have h₂ := (hS n).2.2.2.2.1
    have h₃ := ((S n).future.angBound (S n).root).1
    have h₄ := OrderedRing.mul_pos (step_pos R n) (S n).populated
    exact ⟨le_mul_cancel (S n).populated (by grind),le_mul_cancel (S n).populated (by grind)⟩
  obtain ⟨φ,Z,hφ,hz⟩ := CapCompact101.raw ha hc S
  obtain ⟨N,hN⟩ := limit (S:=fun n => S (φ n)) ha hc hm h hτ
    (fun _ => (hS _).2.1) (fun _ => (hS _).2.2.1) (reindex hg hφ) hz
    (fun _ => (hS _).1) hw hb (U:=U) (fun _ => (hS _).2.2.2.1) he
  exact (hS (φ N)).2.2.2.2.2 (hN N (Nat.le_refl _))

def Initial (V I : Type) (η A : R) (D m m₀ : Nat) (τ ε g : R) :=
  ∀ {v : View V I R η A D m m₀} (p : Prepared v) (j : Nat) (e : Entry V I R),
    Signed η v.z → p.Admissible j e → 0 < p.H e.2 → Full p (2*τ) e.2 →
    ∀ L G, Futures (counts p) p.E (tileScore p) L G →
      G e.2 ≤ g*counts p e.2 → L e.2 ≤ ε*counts p e.2

theorem starts (ha : Accumulates R) (hc : Complete R) (hm : Law μ)
    (h : Small η (1/16) r b ρ)
    (hA : 48≤A) (hρ : 6≤A*ρ) (hτ : 0<τ) (he : 0<ε) :
    ∃ g : R, 0<g ∧ Initial V I η A D m m₀ τ ε g := by
  obtain ⟨w,β,U,hw,hb,hs⟩ := buffer (V:=V) (I:=I) (η:=η) (D:=D) (m:=m) (m₀:=m₀)
    ha hA hρ
  have hτ' : 0<2*τ := by grind
  obtain ⟨g,hg,hu⟩ := uniform (V:=V) (I:=I) (A:=A) (D:=D) (m:=m) (m₀:=m₀)
    ha hc hm h hτ' hw hb U he
  refine ⟨g,hg,?_⟩
  intro v p j e hsign ha' hh hf L G hfut hg'
  have hx : 0 < counts p e.2 := cnt_pos hh
  let P := initial hτ' hf hx hfut (by grind : (0:R)<1) (by grind)
  exact hu P rfl hf hsign (hs P j e rfl ha') hg'

end CapWarm101

#print axioms CapWarm101.spots
#print axioms CapWarm101.limit
#print axioms CapWarm101.uniform
#print axioms CapWarm101.starts
