import C4Damage104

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

def Sample (ev : A →+* F) (x : Pt K) (z : Pt F) :=
  ∃ t : Pt A, lift t = x ∧ specializeAt ev t = z

structure Twin (sl : RealSlice F) (ev : A →+* F) (t : Tower K) (j : Velocity.Jet F) : Prop where
  pos : Sample ev t.pos j.x
  v : Sample ev (t.t 0 1) j.v
  w : Sample ev (t.t 1 1) j.w
  v' : Sample ev (t.t 2 1) (Mix.conj sl j.v)
  w' : Sample ev (t.t 3 1) (Mix.conj sl j.w)

structure Base (ev : A →+* F) (f : Fieldwork k H K) (J : Realization F H) : Prop where
  first : ∀ x, Sample ev (f.p x).pos (J.p x)
  second : ∀ y, Sample ev (f.q y).pos (J.q y)
  third : ∀ z, Sample ev (f.r z).pos (J.r z)
  center : ∀ x y z, H x y z → Sample ev (f.c x y z).pos (J.c x y z)

structure Rates (f : Fieldwork k H K) (S : Finset P) (v : P → LocalOrder K) (D C : ℝ) : Prop where
  first : ∀ x, cap S v D (f.p x).pos
  second : ∀ y, cap S v D (f.q y).pos
  third : ∀ z, cap S v D (f.r z).pos
  center : ∀ x y z, H x y z → cap S v D (f.c x y z).pos
  left : ∀ x, CostCap k S v C (f.p x)
  mid : ∀ y, CostCap k S v C (f.q y)
  right : ∀ z, CostCap k S v C (f.r z)

variable {f : Fieldwork k H K} {C : ℝ}

theorem Base.home (b : Base ev f J) (fees : Rates f S v D C) :
    ∃ e : Sources J S v ev D, ∀ x u, H x u.1 u.2 →
      Triad.send A.subtype (e.f x u) = Local.home f x u := by
  have h (x : X) (u : Y × Z) : ∃ t : Triad A, H x u.1 u.2 →
      Triad.send A.subtype t = Local.home f x u ∧ Triad.send ev t = batch J x u := by
    by_cases live : H x u.1 u.2
    · obtain ⟨q,qb,qe⟩ := b.second u.1
      obtain ⟨r,rb,re⟩ := b.third u.2
      obtain ⟨c,cb,ce⟩ := b.center _ _ _ live
      exact ⟨(q,r,c),fun _ => ⟨Prod.ext qb (Prod.ext rb cb),Prod.ext qe (Prod.ext re ce)⟩⟩
    exact ⟨0,fun e => (live e).elim⟩
  choose a i using h
  refine ⟨⟨a,fun x u l => (i x u l).2,?_⟩,fun x u l => (i x u l).1⟩
  intro x u h
  rw [(i x u h).1]
  exact ⟨fees.second _,fees.third _,fees.center _ _ _ h⟩

theorem Sample.floor {t : Tower K} {z : Pt F} (h : Sample ev t.pos z)
    (cost : cap S v D t.pos) (axis : Bool) :
    Nonempty (Floor S v D ev axis (t.display axis) z) := by
  obtain ⟨b,l,r⟩ := h
  exact ⟨b,r,by rw [l];rfl,by rwa [l]⟩

theorem Sample.coord {p : Pt K} {z : Pt F} (h : Sample ev p z) (axis : Bool) :
    ∃ y : A, (y:K) = Strata.coord axis p ∧ ev y = Strata.coord axis z := by
  obtain ⟨b,rfl,rfl⟩ := h
  cases axis
  · exact ⟨b.2,rfl,rfl⟩
  exact ⟨b.1,rfl,rfl⟩

theorem Twin.pencil {t : Tower K} {j : Velocity.Jet F} (h : Twin sl ev t j)
    (ht : 1 < k) (cost : CostCap k S v C t) (axis : Bool) :
    Nonempty (Pencil S v C sl ev axis (t.display axis) j) := by
  obtain ⟨p,pi,pe⟩ := h.pos.coord axis
  obtain ⟨a,ai,ae⟩ := h.v.coord axis
  obtain ⟨b,bi,be⟩ := h.w.coord axis
  obtain ⟨c,ci,ce⟩ := h.v'.coord axis
  obtain ⟨d,di,de⟩ := h.w'.coord axis
  let l : Fin 4 → A := ![a,b,c,d]
  have r (i : Fin 4) : (l i:K) = ((t.display axis).d i).2 := by
    fin_cases i
    · exact ai
    · exact bi
    · exact ci
    · exact di
  refine ⟨p,l,pi,r,pe,ae,be,ce,de,?_,?_⟩
  · rw [pi]
    have w := cap_orient (cost 0 0 (by omega)) axis
    rw [t.start] at w
    exact w.right
  intro i
  rw [r]
  exact (cap_orient (cost i 1 ht) axis).right

structure Physical {A' : Subring K} (sl : RealSlice F) (ev' : A' →+* F)
    (f : Fieldwork k H K) (J' : Realization F H) (v : P → LocalOrder K) where
  p : X → Velocity.Jet F
  q : Y → Velocity.Jet F
  r : Z → Velocity.Jet F
  c : X → Y → Z → Velocity.Jet F
  ranks : ComplexSpeeds J' p q r c
  mid : ∀ y, Twin sl ev' (f.q y) (q y)
  right : ∀ z, Twin sl ev' (f.r z) (r z)
  u : A'
  nz : ev' u ≠ 0
  anti : sl.star (ev' u) = -ev' u
  integral : ∀ i, (v i).filter.high 0 (u:K)

variable [CharZero F] {J' : Realization F H} {A' : Subring K} {ev' : A' →+* F}

theorem Rates.deliver (h : Rates f S v D C) (ground : Base ev f J)
    (p : Physical sl ev' f J' v) (T : Table J sl n) (T' : Table J' sl n)
    (pr : productBound S v) (const : ∀ t ∈ S, Erdos104C3.constants (v t))
    (a : P → ℝ) (ok : ∀ p ∈ S, |a p| ≤ s.shift p) (shift : ∑ p ∈ S, s.shift p ≤ D)
    (pos : ∀ i ∈ L, 0 < s.h i) (hd : 0 < D) (hd' : D ≤ B)
    (jet : 3*C ≤ B) (damage : 8*k*1000*(D+C) ≤ B)
    (depth : Erdos104C3.Large m k) (hk : 2 < k) (axis : Bool) :
    StarPrice (slab (profile s v a) axis f) L w J m (2000*D) ∧
      Nonempty (Sheets (slab (profile s v a) axis f) s v J J' sl ev ev') := by
  obtain ⟨b,align⟩ := ground.home h
  have green := certified axis f b a align const depth hk pos
  have fee (x : X) : Toll S v D (mirror axis (f.p x).pos).1 :=
    (cap_orient (h.first x) axis).left
  have hp : ∀ i ∈ L, 0 ≤ s.h i := fun i hi => (pos i hi).le
  have lt : 1 < k := by omega
  refine ⟨paid b _ _ _ _ _ _ T pr hd.le shift a
    (fun i hi => (abs_le.mp (ok _ hi)).2) fee green,?_⟩
  let take {t : Tower K} (cost : CostCap k S v C t) :=
    (damage_bound a ok shift t cost axis).trans damage
  exact sheets T' p.ranks p.nz p.anti p.integral
    (fun x => ((ground.first x).floor (h.first x) axis).some)
    (fun y => ((ground.second y).floor (h.second y) axis).some)
    (fun z => ((ground.third z).floor (h.third z) axis).some)
    (fun y => ((p.mid y).pencil lt (h.mid y) axis).some)
    (fun z => ((p.right z).pencil lt (h.right z) axis).some)
    hd' jet a ok hp (fun x => take (h.left x)) (fun y => take (h.mid y))
    (fun z => take (h.right z))

def factor (k : ℕ) (C : ℝ) := 1+3*C+8*k*1000*(1+C)

/- Quantifiers in order: depth and jet order are fixed before the
positive-order jet-height constant; sparsity and population follow it. -/
set_option maxHeartbeats 1200000 in
theorem slim (D0 : Grid.Split sl) (big : Large F) {e : ℝ} (he : 0 < e) :
    ∃ k₀ : ℕ, 2 < k₀ ∧ ∀ k : ℕ, k₀ ≤ k → ∀ C : ℝ, 0 < C → ∃ d N : ℕ, 0 < d ∧
      ∀ {X Y Z : Type} {H : X → Y → Z → Prop} {J J' : Realization F H} {n : ℕ},
      N ≤ n → Table J sl n → Table J' sl n → D2.Off J →
      ∀ {K : Type} [Field K] {P I : Type*} {S : Finset P} {v : P → LocalOrder K} {L : Finset I} {w : I → ℝ} {D : ℝ}
        {A A' : Subring K} {ev : A →+* F} {ev' : A' →+* F}
        {s : Steps L w S (factor k C * (2000*D))},
        0 < D → productBound S v → (∀ t ∈ S, Erdos104C3.constants (v t)) →
        ∀ (a : P → ℝ), (∀ p ∈ S, |a p| ≤ s.shift p) →
        (∑ p ∈ S, s.shift p ≤ D) → (∀ i ∈ L, 0 < s.h i) →
        ∀ (f : Fieldwork k H K), Rates f S v D (C*D) → Base ev f J →
        Physical sl ev' f J' v →
        ∀ (U : Finset X) (V : Finset Y) (W : Finset Z) (axis : Bool)
          (G : Gates L U V W d n) (E : I → X → Y → Z → Prop),
          (∀ i ∈ L, ∀ x y z, E i x y z → H x y z ∧
            Token (profile s v a) (Tower.display axis ∘ f.p) (Tower.display axis ∘ f.q)
              (Tower.display axis ∘ f.r) G i x y z) →
          bill L w U V W E ≤ e*n^2*D := by
  obtain ⟨m,h⟩ := sparse_union D0 big
    (show 0 < e/2000 by positivity)
  obtain ⟨k₀,h₀,deep⟩ := enough m
  refine ⟨k₀,h₀,?_⟩
  intro k h₁ C hc
  have hk : 2 < k := h₀.trans_le h₁
  have depth : Erdos104C3.Large m k :=
    ⟨deep.1.trans_le h₁,deep.2.trans_le (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h₁)
      (by unfold Erdos104C3.inner; positivity))⟩
  have hfac : 0 < factor k C := by unfold factor;positivity
  obtain ⟨d,N,hd,pay⟩ := h le_rfl _ hfac
  refine ⟨d,N,hd,?_⟩
  intro X Y Z H J J' n hn T T' off K _ P I S v L w D A A' ev ev' s hD pr const a ok shift pos
    f cost base phys U V W axis G E alloc
  have hx : 0 ≤ 8*(k:ℝ)*1000*(D+C*D) := by positivity
  have hCD : 0 ≤ C*D := by positivity
  have full : D + 3*(C*D) + 8*k*1000*(D+C*D) ≤ factor k C * (2000*D) := by
    have aux : 0 < factor k C*D := by positivity
    unfold factor at *
    linarith only [aux]
  obtain ⟨price,⟨sheets⟩⟩ := cost.deliver base phys T T' pr const a ok shift pos hD
    (by linarith only [full,hCD,hx]) (by linarith only [full,hD,hx])
    (by linarith only [full,hD,hCD]) depth hk axis
  refine (pay hn T T' off (show 0 < 2000*D by positivity) pr U V W G _ price sheets
    E ?_).trans_eq (by ring)
  intro i hi x y z h
  obtain ⟨ok,mark⟩ := alloc i hi x y z h
  exact covering _ axis f (const _ (s.here i hi)) hk (pos i hi) ok mark

end
end Erdos104C4.Local
