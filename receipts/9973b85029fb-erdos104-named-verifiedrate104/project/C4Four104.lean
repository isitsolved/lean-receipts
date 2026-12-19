import C4Union104

/-! From one local Taylor calculation per direction to the global sparse menu. -/

namespace Erdos104C4
open Finset Erdos104.OrderDet UnitCircleNetwork
open UnitCircleNetwork.Chords UnitCircleNetwork.T4 UnitCircleNetwork.T4.QE
open UnitCircleNetwork.T4.QE.Velocity UnitCircleNetwork.T4.QE.Packets

noncomputable section
open scoped Classical

variable {K F X Y Z : Type} [Field K] [Field F] [CharZero F] {A : Subring K}
    {P I : Type*} {S : Finset P} {v : P → LocalOrder K} {B : ℝ}
    {L : Finset I} {w : I → ℝ} {sl : RealSlice F} {H : X → Y → Z → Prop}
    {J : Realization F H} {n : ℕ}
    {s : Steps L w S B} {ev : A →+* F} {R : I → Y → Z → Prop}
    {U : Finset X} {V : Finset Y} {W : Finset Z}


namespace Local
open Cusp

/-- Oriented jets; the second split coordinate is the deep one.
The pair of axes may be exchanged on *all* jets for the other sign. -/
structure Four (K : Type) where
  u : Pt K
  d : Fin 4 → Pt K
  b : Fin 4 → Pt K

abbrev Four.jet (p : Four K) (j : Fin 4) : Cusp.Jet K :=
  ⟨p.u.1,p.u.2,(p.d j).1,(p.d j).2,(p.b j).1,(p.b j).2⟩

abbrev spoke (p c : Four K) := ∀ j, Cusp.Spoke (p.jet j) (c.jet j)

structure Gauge (I P : Type*) (K : Type) [Field K] where
  v : P → LocalOrder K
  π : I → P
  a : P → ℝ
  h : I → ℝ

variable (g : Gauge I P K)
abbrev loc (i : I) := g.v (g.π i)
abbrev a (i : I) := g.a (g.π i)
abbrev θ (i : I) := g.h i / 1000
abbrev short (i : I) (p : Four K) := high (loc g i) (a g i - θ g i) p.u.1
abbrev small (i : I) (p : Four K) :=
  short g i p ∧ ∀ j, Cusp.Ordinary (loc g i) (a g i) (θ g i) (p.jet j)
abbrev joins (i : I) (h : ℝ) (p q : Four K) :=
  Cusp.same (loc g i) (a g i) h (p.jet 0) (q.jet 0)
abbrev near (i : I) (p q : Four K) :=
  Cusp.both (loc g i) (a g i) (θ g i) (p.jet 0) (q.jet 0)
abbrev calm (i : I) (p q : Four K) (j : Fin 4) :=
  high (loc g i) (-a g i + θ g i) ((p.d j).2 - (q.d j).2)
abbrev slow (i : I) (p q : Four K) :=
  joins g i (g.h i) p q ∧ ∀ j, calm g i p q j

variable (p : X → Four K) (q : Y → Four K) (r : Z → Four K)
    (M : I → X → Prop) (N : I → Y → Prop) (O : I → Z → Prop)

def menu (H : X → Y → Z → Prop) : Menu I X Y Z where
  x := M
  y := N
  z := O
  qr := fun i y z => near g i (q y) (r z)
  rp := fun i z x => near g i (r z) (p x)
  pq := fun i x y => near g i (p x) (q y)
  speed := fun i y z => slow g i (q y) (r z)
  star := fun j i x y z => H x y z ∧ ¬N i y ∧ ¬O i z ∧
    ¬short g i (p x) ∧ joins g i (g.h i) (q y) (r z) ∧
    ¬near g i (q y) (r z) ∧ ¬calm g i (q y) (r z) j

theorem near_rev {i : I} {p q : Four K}
    (a₀ : near g i p q) : near g i q p := by
  have h1 := (loc g i).filter.neg a₀.1
  have h2 := (loc g i).filter.neg a₀.2
  rw [neg_sub] at h1 h2
  exact ⟨h1,h2⟩

/-- The only re-routing needed is at half depth when all three labels
are in that class. Damage at the third label is charged only in this case. -/
structure Token {d : ℕ} (G : Gates L U V W d n)
    (i : I) (x : X) (y : Y) (z : Z) : Prop where
  here : G.qr i y z
  deep : joins g i (g.h i) (q y) (r z)
  half : joins g i (g.h i/2) (q y) (r z) →
         joins g i (g.h i/2) (q y) (p x) →
         joins g i (g.h i/2) (r z) (p x) → G.pq i x y ∧ G.rp i z x

set_option maxHeartbeats 800000 in
theorem cover {d : ℕ} {G : Gates L U V W d n} {i : I} {x : X} {y : Y} {z : Z}
    (nz : (3:K) ≠ 0) (ord : val (loc g i) 3=0) (pos : 0 < g.h i)
    (ok : H x y z) (mark : Token g p q r G i x y z)
    (c : Four K) (sp : spoke (p x) c) (sq : spoke (q y) c) (sr : spoke (r z) c)
    (mp : ¬M i x → small g i (p x)) (mq : ¬N i y → small g i (q y))
    (mr : ¬O i z → small g i (r z)) :
    (menu g p q r M N O H).covers H G i x y z := by
  refine ⟨ok,?_⟩
  by_cases bad : N i y
  · exact .inl ⟨mark.here,bad⟩
  apply Or.inr
  by_cases dz : O i z
  · exact .inl ⟨mark.here,dz⟩
  apply Or.inr
  by_cases both : near g i (q y) (r z)
  · exact .inr (.inl ⟨mark.here,both⟩)
  by_cases all : ∀ j, calm g i (q y) (r z) j
  · exact .inr (.inr (.inr (.inr (.inl ⟨mark.here,mark.deep,all⟩))))
  obtain ⟨j,hj⟩ := not_forall.mp all
  by_cases hp : short g i (p x)
  · have h := Cusp.classify nz ord (show g.h i=1000*(θ g i) by unfold θ;ring)
      (show 0 < θ g i by unfold θ;positivity) (sq j) (sr j) (sp j)
      (mq bad).1 (mr dz).1 hp ((mq bad).2 j) ((mr dz).2 j) mark.deep
    obtain ⟨u,v,w,k⟩ := h.resolve_left both
    obtain ⟨l,t⟩ := mark.half u v w
    rcases k with a|b|c|d
    · exact .inr (.inr (.inr (.inl ⟨l,near_rev g a⟩)))
    · exact .inr (.inr (.inl ⟨t,b⟩))
    · exact .inl ⟨l,of_not_not fun b => c ((mp b).2 j)⟩
    · exact (hj d).elim
  exact .inr (.inr (.inr (.inr (.inr ⟨j,ok,bad,dz,hp,mark.deep,both,hj⟩))))

end Local
end
end Erdos104C4

#print axioms Erdos104C4.Local.cover
