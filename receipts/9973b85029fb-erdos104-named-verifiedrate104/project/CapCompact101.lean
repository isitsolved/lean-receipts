import CapGerm101

/-!
# Diagonal compactness on the unit square for bounded-Lipschitz tests
Finite nets are selected inside each fixed Lipschitz class. There is no
total-variation hypothesis, including for signed first differences.
-/
namespace CapCompact101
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


variable {C ε : R} {f : Fn R} {Y : Nat → State R}

def ClassAt (C : R) (f : Fn R) := Lip C f ∧ Box C (f 0 0)

def NearOn (ε : R) (f g : Fn R) :=
  ∀ x y, CapApproach101.unit x y → Box ε (f x y-g x y)

def Equi (Y : Nat → State R) :=
  ∀ C : R, 0≤C → ∀ e : R, 0<e →
    ∃ d : R, 0<d ∧ ∃ N, ∀ n, N≤n →
      ∀ f g, Lip C f → Lip C g → NearOn d f g → Box e (Y n f-Y n g)

theorem scalar_net (ha : Accumulates R) (h : 0 < ε) (b : R) :
    ∃ L : List R, ∀ x, Box b x → ∃ z ∈ L, Box ε (x-z) := by
  obtain ⟨n,hn⟩ := CapContract101.above ha h (2*b)
  refine ⟨(centers ε n).map (fun t => t+1-b),?_⟩
  intro x hx
  unfold Box at hx
  obtain ⟨t,ht,hu⟩ := center_mem h n (x+b-1) (by grind) (by rw [←mul_cnt];grind)
  exact ⟨_,List.mem_map.mpr ⟨t,ht,rfl⟩,by unfold Box at *;grind⟩

theorem class_bound (hf : ClassAt C f) (x y : R) :
    Box (C+C*(2+x*x+y*y)) (f x y) := by
  have h := hf.1.2 x y 0 0 (2+x*x+y*y)
    (by have := scalar_box x;have := sq_nonneg y;unfold Box at *;grind)
    (by have := scalar_box y;have := sq_nonneg x;unfold Box at *;grind)
  have := hf.2
  unfold Box at *
  grind

theorem finite_net (ha : Accumulates R) (h : 0 < ε) (C : R) (l : List (R×R)) :
    ∀ P : Fn R → Prop, (∀ f, P f → ClassAt C f) →
    ∃ L : List (Fn R), (∀ g ∈ L, P g) ∧
      ∀ f, P f → ∃ g ∈ L, ∀ z ∈ l, Box (2*ε) (f z.1 z.2-g z.1 z.2) := by
  induction l with
  | nil =>
    intro P _
    by_cases hp : ∃ f, P f
    · obtain ⟨g,hg⟩ := hp
      exact ⟨[g],by simpa using hg,fun _ _ => ⟨g,List.mem_singleton_self _,by simp⟩⟩
    · exact ⟨[],by simp,fun f hf => False.elim (hp ⟨f,hf⟩)⟩
  | cons a l ih =>
    intro P hp
    obtain ⟨W,hw⟩ := scalar_net ha h (C+C*(2+a.1*a.1+a.2*a.2))
    let Q := fun (t : R) (f : Fn R) => P f ∧ Box ε (f a.1 a.2-t)
    obtain ⟨L,hL⟩ := Classical.axiomOfChoice (fun t => ih (Q t) (fun f hf => hp f hf.1))
    refine ⟨W.flatMap L,?_,?_⟩
    · intro g hg
      obtain ⟨t,_,ht⟩ := List.mem_flatMap.mp hg
      exact ((hL t).1 g ht).1
    intro f hf
    obtain ⟨t,ht,hf'⟩ := hw _ (class_bound (hp f hf) a.1 a.2)
    obtain ⟨g,hg,hu⟩ := (hL t).2 f ⟨hf,hf'⟩
    refine ⟨g,List.mem_flatMap.mpr ⟨t,ht,hg⟩,?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with hza|hl
    · subst z
      have := ((hL t).1 g hg).2
      unfold Box at *
      grind
    exact hu z hl

theorem net (ha : Accumulates R) (C : R) (h : 0 < ε) :
    ∃ L : List (Fn R), (∀ g ∈ L, ClassAt C g) ∧
      ∀ f, ClassAt C f → ∃ g ∈ L, NearOn ε f g := by
  obtain ⟨w,hw,h₀⟩ := small_pos _ h (2+2*C)
  obtain ⟨A,_,hA⟩ := grid_cover ha hw
  obtain ⟨L,hL,hf⟩ := finite_net ha hw C (cart A A) (ClassAt C) (fun _ hg => hg)
  refine ⟨L,hL,?_⟩
  intro f hf'
  obtain ⟨g,hg,hfg⟩ := hf f hf'
  refine ⟨g,hg,?_⟩
  intro x y hu
  unfold CapApproach101.unit at hu
  obtain ⟨a,ha,hx⟩ := hA x (by unfold Box;grind)
  obtain ⟨b,hb,hy⟩ := hA y (by unfold Box;grind)
  have h₁ := hfg (a,b) (cart_mem ha hb)
  have h₂ := hf'.1.2 x y a b w hx hy
  have h₃ := (hL g hg).1.2 x y a b w hx hy
  dsimp only at h₁
  unfold Box at *
  grind

theorem probes (ha : Accumulates R) :
    ∃ L : Nat → List (Fn R),
      (∀ n, ∀ g ∈ L n, ∃ C, Lip C g) ∧
      ∀ C f, Lip C f → ∃ D, Lip D f ∧
        ∀ e : R, 0<e → ∃ n, ∃ g ∈ L n, Lip D g ∧ NearOn e f g := by
  obtain ⟨l,hl⟩ := Classical.axiomOfChoice (fun n =>
    Classical.axiomOfChoice (fun m =>
      net ha (cnt R m) (width_pos (by grind : (0:R)<1) n)))
  refine ⟨fun n => (List.range (n+1)).flatMap (l n),?_,?_⟩
  · intro n g hg
    obtain ⟨m,_,hgm⟩ := List.mem_flatMap.mp hg
    exact ⟨_,((hl n m).1 g hgm).1⟩
  intro C f hf
  obtain ⟨m,hm⟩ := CapContract101.above ha (by grind : (0:R)<1) (C+1+f 0 0*f 0 0)
  have hd : ClassAt (cnt R m) f := by
    have := scalar_box (f 0 0)
    have := hf.1
    have := sq_nonneg (f 0 0)
    exact ⟨hf.weaken (by grind),by unfold Box at *;grind⟩
  refine ⟨cnt R m,hd.1,?_⟩
  intro e he
  obtain ⟨k,hk⟩ := CapShift101.shrink (s:=1) ha he
  obtain ⟨g,hg,hg'⟩ := (hl (k+m) m).2 f hd
  refine ⟨k+m,g,List.mem_flatMap.mpr ⟨m,List.mem_range.mpr (by omega),hg⟩,
    ((hl (k+m) m).1 g hg).1,?_⟩
  intro x y hu
  have h₁ := hg' x y hu
  have h₂ := width_antitone (by grind : (0:R)<1) (by omega : k≤k+m)
  unfold Box at *
  grind

omit [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem Equi.after {φ : Nat → Nat} (hy : Equi Y) (hφ : After φ) :
    Equi (fun n => Y (φ n)) := by
  intro C hC e he
  obtain ⟨d,hd,N,hN⟩ := hy C hC e he
  exact ⟨d,hd,N,fun n hn => hN _ (Nat.le_trans hn (hφ n))⟩

theorem equi_cauchy (hy : Equi Y) (hf : Lip C f)
    (ha : ∀ e : R, 0<e → ∃ g, Lip C g ∧ NearOn e f g ∧
      Convergent (fun n => Y n g)) :
    Cauchy (fun n => Y n f) := by
  intro e he
  have hh := CapContract101.quarter_width e
  have hp : 0 < e/4 := by grind
  obtain ⟨d,hd,N,hN⟩ := hy C hf.1 _ hp
  obtain ⟨g,hg,hfg,z,hz⟩ := ha d hd
  obtain ⟨M,hM⟩ := hz _ hp
  refine ⟨N+M,?_⟩
  intro n m hn hm
  have h₁ := hN n (by omega) f g hf hg hfg
  have h₂ := hN m (by omega) f g hf hg hfg
  have h₃ := hM n (by omega)
  have h₄ := hM m (by omega)
  unfold Box at *
  grind

theorem compact (ha : Accumulates R) (hc : Complete R)
    (hy : Equi Y) (hb : ∀ C f, Lip C f → Bounded (fun n => Y n f)) :
    ∃ φ Z, After φ ∧ Follows (fun n => Y (φ n)) Z := by
  obtain ⟨L,hl,hs⟩ := probes ha
  have hp (k : Nat) (f : Fn R) (hf : f ∈ L k) : Bounded (fun n => Y n f) := by
    obtain ⟨C,hC⟩ := hl k f hf
    exact hb _ _ hC
  obtain ⟨φ,hφ,hL⟩ := diagonal ha hc L (fun f n => Y n f) hp
  have hφ' := hy.after hφ
  have h₀ (f : Fn R) : ∃ z, (∃ C, Lip C f) → Tends (fun n => Y (φ n) f) z := by
    by_cases h : ∃ C, Lip C f
    · obtain ⟨C,hC⟩ := h
      obtain ⟨D,hD,h'⟩ := hs C f hC
      have hh : Cauchy (fun n => Y (φ n) f) := by
        apply equi_cauchy hφ' hD
        intro e he
        obtain ⟨n,g,hg,hg',hfg⟩ := h' e he
        exact ⟨g,hg',hfg,hL n g hg⟩
      obtain ⟨z,hz⟩ := converges hc hh
      exact ⟨z,fun _ => hz⟩
    exact ⟨0,fun h' => False.elim (h h')⟩
  obtain ⟨Z,hZ⟩ := Classical.axiomOfChoice h₀
  refine ⟨φ,Z,hφ,?_⟩
  intro C f hf e he
  have := halve e
  have he' : 0 < e/2 := by grind
  obtain ⟨d,hd,N,hN⟩ := hφ' C hf.1 _ he'
  obtain ⟨M,hM⟩ := hZ f ⟨C,hf⟩ _ he'
  refine ⟨d,hd,N+M,?_⟩
  intro n hn g hg hgf
  have h₁ := hN n (by omega) g f hg hf hgf
  have h₂ := hM n (by omega)
  unfold Box at *
  grind

open CapFollows101 CapBoxArea101

theorem unit_bound (hf : Lip C f) :
    ∀ x y, CapApproach101.unit x y → Box (C+1+f 0 0*f 0 0) (f x y) := by
  intro x y hu
  unfold CapApproach101.unit at hu
  have h := hf.2 x y 0 0 1 (by unfold Box;grind) (by unfold Box;grind)
  have := scalar_box (f 0 0)
  unfold Box at *
  grind

theorem sample_box (p : Batch V I R η A D m m₀) {B : R}
    (hx : ∀ x y, CapApproach101.unit x y → Box B (f x y)) :
    Box B (CapApproach101.sample p f) := by
  have hc (b : R) : CapApproach101.sample p (fun _ _ => b)=b := by
    have he : counts p.p p.root * CapApproach101.sample p (fun _ _ => b)=
      counts p.p p.root*b := by
      change cnt R (tileAtoms p.p p.root).length * mean (tileAtoms p.p p.root) (fun _ => b)=
        cnt R (tileAtoms p.p p.root).length*b
      rw [expand_mean,mass_const]
    have : CapApproach101.sample p (fun _ _ => b)≤b := le_mul_cancel p.populated (by grind)
    have : b≤CapApproach101.sample p (fun _ _ => b) := le_mul_cancel p.populated (by grind)
    grind
  have hl := sample_mono (f:=fun _ _ => -B) (g:=f) p (fun x y h => (hx x y h).1)
  have hr := sample_mono (f:=f) (g:=fun _ _ => B) p (fun x y h => (hx x y h).2)
  rw [hc] at hl hr
  exact ⟨hl,hr⟩

theorem raw (ha : Accumulates R) (hc : Complete R) (S : Nat → Batch V I R η A D m m₀) :
    ∃ φ Z, After φ ∧ Follows (fun n => CapApproach101.sample (S (φ n))) Z := by
  apply compact (Y:=fun n => CapApproach101.sample (S n)) ha hc
  · intro C _ e he
    refine ⟨e,he,0,?_⟩
    intro n _ f g hf hg hfg
    have h : Box e (CapApproach101.sample (S n) (fun x y => f x y+(-1)*g x y)) :=
      sample_box (S n) (fun x y hu => by have := hfg x y hu;unfold Box at *;grind)
    rw [(sample_alg _).add hf (hg.scale (-1)),(sample_alg _).scale hg] at h
    unfold Box at *
    grind
  intro C f hf
  exact ⟨_,0,fun n _ => sample_box (S n) (unit_bound hf)⟩

end CapCompact101

#print axioms CapCompact101.finite_net
#print axioms CapCompact101.net
#print axioms CapCompact101.probes
#print axioms CapCompact101.compact
#print axioms CapCompact101.sample_box
#print axioms CapCompact101.raw
