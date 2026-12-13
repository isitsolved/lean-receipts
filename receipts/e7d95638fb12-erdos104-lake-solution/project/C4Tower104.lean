import C3Kernel104
import C4Pencil104

namespace Erdos104C4.Local
open Finset Erdos104.OrderDet UnitCircleNetwork
open UnitCircleNetwork.Chords UnitCircleNetwork.T4 UnitCircleNetwork.T4.QE
open UnitCircleNetwork.T4.QE.Velocity UnitCircleNetwork.T4.QE.Packets
noncomputable section
open scoped Classical

variable {K F X Y Z : Type} [Field K] [Field F] {A : Subring K}
    {P I : Type*} {S : Finset P} {v : P → LocalOrder K} {B D : ℝ}
    {L : Finset I} {w : I → ℝ} {sl : RealSlice F} {H : X → Y → Z → Prop}
    {J : Realization F H} {n : ℕ}
    {s : Steps L w S B} {ev : A →+* F} {R : I → Y → Z → Prop}
    {U : Finset X} {V : Finset Y} {W : Finset Z}
    {axis : Bool} {k m : ℕ}

structure Tower (K : Type) where
  pos : Pt K
  t : Fin 4 → ℕ → Pt K
  start : ∀ j, t j 0 = pos

def passes (k : ℕ) (p c : Tower K) :=
  ∀ j, Erdos104C3.Convolution k (p.t j) (c.t j)

structure Fieldwork (k : ℕ) (H : X → Y → Z → Prop) (K : Type) [Field K] where
  p : X → Tower K
  q : Y → Tower K
  r : Z → Tower K
  c : X → Y → Z → Tower K
  left : ∀ x y z, H x y z → passes k (p x) (c x y z)
  mid : ∀ x y z, H x y z → passes k (q y) (c x y z)
  right : ∀ x y z, H x y z → passes k (r z) (c x y z)

variable {t c : Tower K}

abbrev Tower.series (axis : Bool) (t : Tower K) (j : Fin 4) (i : ℕ) :=
  mirror axis (t.t j i)

def Tower.display (axis : Bool) (t : Tower K) : Four K :=
  ⟨mirror axis t.pos,fun j => t.series axis j 1,fun j => t.series axis j 2⟩

omit [Field K] in
theorem Tower.zero (axis : Bool) (t : Tower K) (j : Fin 4) :
    t.series axis j 0 = (t.display axis).u := by rw [series,start];rfl

theorem passes.mirror (h : passes k t c) (axis : Bool) (j : Fin 4) :
    Erdos104C3.Convolution k (t.series axis j) (c.series axis j) := by
  cases axis
  · exact h j
  intro i hi
  rw [←h j i hi]
  let f (a : ℕ) := ((t.t j a).1-(c.t j a).1) * ((t.t j (i-a)).2-(c.t j (i-a)).2)
  have e : ∑ a ∈ range (i+1), f (i-a) = ∑ a ∈ range (i+1), f a := by
    simpa using Finset.sum_range_reflect f (i+1)
  change _ = ∑ a ∈ range (i+1), f a
  rw [←e]
  apply Finset.sum_congr rfl
  intro a ha
  simp only [f,Nat.sub_sub_self (show a ≤ i by simpa using mem_range.mp ha)]
  exact mul_comm _ _

theorem passes.spoke (h : passes k t c) (axis : Bool) (hk : 2 < k) :
    Local.spoke (t.display axis) (c.display axis) := by
  intro j
  have e := h.mirror axis j
  constructor
  · have u := e 0 (by omega)
    simp only [sum_range_succ,sum_range_zero,zero_add,Nat.sub_zero,Tower.start,if_true] at u
    exact u
  · have u := e 1 (by omega)
    simp only [sum_range_succ,sum_range_zero,zero_add,Nat.sub_zero,Nat.sub_self,Tower.start,
      Nat.one_ne_zero,if_false] at u
    rw [add_comm];exact u
  · have u := e 2 hk
    simp only [sum_range_succ,sum_range_zero,zero_add,Nat.sub_zero,Nat.sub_self,
      show 2-1=1 by decide,Tower.start,show (2:ℕ)≠0 by decide,if_false] at u
    rw [add_comm,add_comm (_*_) (_*_),←add_assoc]
    exact u

def tight (g : Gauge I P K) (k : ℕ) (axis : Bool) (i : I) (t : Tower K) :=
  ∀ j, Erdos104C3.Inside (loc g i) k (a g i) (θ g i) (t.series axis j)

theorem tight.small {g : Gauge I P K} {i : I} (h : tight g k axis i t) (hk : 2 < k) :
    Local.small g i (t.display axis) := by
  refine ⟨?_,fun j => ⟨(h j).low 1 (by omega),(h j).low 2 hk,(h j).upper 2 hk⟩⟩
  have e := (h 0).low 0 (by omega)
  rw [Tower.zero] at e
  exact e

variable (g : Gauge I P K) (axis : Bool) (f : Fieldwork k H K)

def damages (k : ℕ) {X : Type} (p : X → Tower K) (i : I) (x : X) :=
  ¬tight g k axis i (p x)

abbrev slab : Menu I X Y Z :=
  menu g (Tower.display axis ∘ f.p) (Tower.display axis ∘ f.q) (Tower.display axis ∘ f.r)
    (damages g axis k f.p) (damages g axis k f.q) (damages g axis k f.r) H

theorem covering {d : ℕ} {G : Gates L U V W d n} {i : I} {x : X} {y : Y} {z : Z}
    (cons : Erdos104C3.constants (loc g i)) (hk : 2 < k) (pos : 0 < g.h i)
    (ok : H x y z)
    (mark : Token g (Tower.display axis ∘ f.p) (Tower.display axis ∘ f.q)
      (Tower.display axis ∘ f.r) G i x y z) :
    (slab g axis f).covers H G i x y z := by
  have e : (3:K)≠0 ∧ (loc g i).ord 3=0 := by simpa using cons 3 0 (by decide)
  exact cover g _ _ _ _ _ _ e.1 (by simp [Cusp.val,e.2]) pos ok mark
    ((f.c x y z).display axis) ((f.left _ _ _ ok).spoke axis hk)
    ((f.mid _ _ _ ok).spoke axis hk) ((f.right _ _ _ ok).spoke axis hk)
    (fun h => (tight.small (not_not.mp h) hk))
    (fun h => (tight.small (not_not.mp h) hk))
    (fun h => (tight.small (not_not.mp h) hk))

theorem oneStar {i : I} {x : X} {y : Y} {z : Z} {j : Fin 4}
    (pos : 0 < g.h i) (h : (slab g axis f).star j i x y z) :
    Erdos104C3.Local (loc g i) k (a g i) (θ g i)
      ((f.p x).series axis j) ((f.q y).series axis j) ((f.r z).series axis j)
      ((f.c x y z).series axis j) := by
  rcases h with ⟨ok,l,r,_,join,no,moves⟩
  have split : ¬(loc g i).filter.high (a g i+θ g i)
      (((f.q y).display axis).u.1-((f.r z).display axis).u.1) := by
    intro h
    exact no ⟨h,(loc g i).filter.down (show -a g i+θ g i ≤ -a g i+g.h i by
      unfold θ; linarith) join.2⟩
  refine ⟨(show tight g k axis i (f.q y) from not_not.mp l) j,
    (show tight g k axis i (f.r z) from not_not.mp r) j,?_,?_,moves,
    (f.mid _ _ _ ok).mirror axis j, (f.right _ _ _ ok).mirror axis j,
    (f.left _ _ _ ok).mirror axis j⟩
  · rw [Tower.zero,Tower.zero,show 1000*θ g i=g.h i by unfold θ;ring]
    exact join.2
  rw [Tower.zero,Tower.zero]
  exact split

def spin (axis : Bool) (z : Triad K) : Erdos104C3.Data K :=
  (mirror axis z.1,mirror axis z.2.1,mirror axis z.2.2)

theorem raw_spin (axis : Bool) (x y z : Triad K) :
    Erdos104C3.raw (spin axis x) (spin axis y) (spin axis z) = Triad.cleared x y z := by
  cases axis
  · rfl
  have h (x y : Pt K) : Erdos104C3.norm2 (mirror true x) (mirror true y) =
      Triad.disc x y := mul_comm _ _
  have j (x y z : Pt K) : Erdos104C3.wedge (mirror true x) (mirror true y) (mirror true z) =
      -Triad.area x y z := by
    change (x.1-y.1)*(x.2-z.2) - (x.1-z.1)*(x.2-y.2) = _
    unfold Triad.area
    ring
  have k (x : Triad K) : Erdos104C3.opp (spin true x) = mirror true (Triad.revC x) := rfl
  have l (x : Triad K) : Erdos104C3.chord (spin true x) = Triad.pole x := h _ _
  simp only [Erdos104C3.raw,Erdos104C3.phi,k,h,j,l,neg_mul_neg,Triad.cleared]

def home (x : X) (u : Y × Z) : Triad K :=
  ((f.q u.1).pos,(f.r u.2).pos,(f.c x u.1 u.2).pos)

theorem stars {i : I} {x : X} {u v w : Y × Z} {j : Fin 4}
    (cons : Erdos104C3.constants (loc g i)) (depth : Erdos104C3.Large m k)
    (hk : 2 < k) (pos : 0 < g.h i)
    (hu : (slab g axis f).star j i x u.1 u.2)
    (hv : (slab g axis f).star j i x v.1 v.2)
    (hw : (slab g axis f).star j i x w.1 w.2) :
    (loc g i).filter.high (m*g.h i)
      (Triad.cleared (home f x u) (home f x v) (home f x w)) := by
  have est := Erdos104C3.estimate cons depth (lt_trans (by decide) hk)
    (show 0 < θ g i by unfold θ;positivity)
    (oneStar g axis f pos hu) (oneStar g axis f pos hv) (oneStar g axis f pos hw)
  rw [show 1000*θ g i=g.h i by unfold θ;ring] at est
  simp only [Tower.zero] at est
  rw [←raw_spin axis]
  exact est

theorem certified (b : Sources J S v ev D) (a : P → ℝ)
    (align : ∀ x u, H x u.1 u.2 → Triad.send A.subtype (b.f x u) = home f x u)
    (const : ∀ t ∈ S, Erdos104C3.constants (v t)) (depth : Erdos104C3.Large m k)
    (hk : 2 < k) (pos : ∀ i ∈ L, 0 < s.h i) :
    b.green s m (slab (profile s v a) axis f) := by
  intro j i hi x u v' w _ hu hv hw
  unfold Sources.raw
  rw [align x u hu.1,align x v' hv.1,align x w hw.1]
  exact stars (profile s v a) axis f (const _ (s.here i hi)) depth hk (pos i hi) hu hv hw

end
end Erdos104C4.Local
