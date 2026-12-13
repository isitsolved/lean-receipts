import C4Loads104
import B2Finish104

/-! C1 contacts on actual incidence records. -/

namespace Erdos104C4
open Finset Erdos104.OrderDet Erdos104.Sampling UnitCircleNetwork
open UnitCircleNetwork.Chords UnitCircleNetwork.T4 UnitCircleNetwork.T4.QE
open UnitCircleNetwork.T4.QE.Velocity UnitCircleNetwork.T4.QE.Packets

noncomputable section
open scoped Classical

variable {K F X Y Z : Type} [Field K] [Field F] [CharZero F] {A : Subring K}
    {P I : Type*} {S : Finset P} {v : P → LocalOrder K} {B : ℝ}
    {L : Finset I} {w : I → ℝ} {sl : RealSlice F} {H : X → Y → Z → Prop}
    {J : Realization F H} {n : ℕ}
    {s : Steps L w S B} {ev : A →+* F} {R : I → Y → Z → Prop}
    {f : Y → Pt F} {g : Z → Pt F}

structure Sheet (s : Steps L w S B) (v : P → LocalOrder K) (ev : A →+* F)
    (R : I → Y → Z → Prop) (f : Y → Pt F) (g : Z → Pt F) where
  u : Y → Pt A
  z : Z → Pt A
  left : ∀ y, specializeAt ev (u y) = f y
  right : ∀ a, specializeAt ev (z a) = g a
  capU : ∀ y, cap S v B (lift (u y))
  capZ : ∀ a, cap S v B (lift (z a))
  touch : ∀ i ∈ L, ∀ y a, R i y a → s.touch v i (lift (u y)) (lift (z a))

omit [CharZero F] in
theorem Sheet.fee_le (b : Sheet s v ev R f g) (pr : productBound S v)
    (hB : 0 ≤ B) (sep : ∀ i ∈ L, ∀ y z, R i y z → (f y).1 ≠ (g z).1)
    (y z) : fee L w R y z ≤ 10000 * B := by
  by_cases h : ∃ i ∈ L, R i y z
  · obtain ⟨i,hi,r⟩ := h
    have ne : (lift (b.u y)).1 ≠ (lift (b.z z)).1 := by
      intro h
      apply sep _ hi y z r
      rw [←b.left,←b.right]
      exact congrArg ev (Subtype.ext h)
    refine (s.pair_fee pr (b.capU y) (b.capZ z) ne (fun j hj t => b.touch j hj y z t)).trans ?_
    linarith only [hB]
  · have h0 : fee L w R y z = 0 := sum_eq_zero (fun i hi => if_neg (fun t => h ⟨i,hi,t⟩))
    rw [h0]
    positivity

def Sheet.rev (b : Sheet s v ev R f g) : Sheet s v ev (flip R) g f where
  u := b.z
  z := b.u
  left := b.right
  right := b.left
  capU := b.capZ
  capZ := b.capU
  touch := by
    intro i hi a y h
    have t := b.touch i hi y a h
    unfold Steps.touch
    rw [←neg_sub (lift (b.u y))]
    exact ⟨(v _).filter.neg t.1,(v _).filter.neg t.2⟩

theorem Sheet.trap (b : Sheet s v ev R f g) (pr : productBound S v) (hB : 0 ≤ B)
    {d : ℕ} (hd : 0 < d) (E : Finset Z) (few : E.card ≤ d^2) :
    Steps.Trapped f d (fun y => d*(10000*B) < load L w R E y) := by
  obtain ⟨G,u,p,e⟩ := s.heavy pr hB ev b.u (fun a => lift (b.z a)) b.capU b.capZ b.touch hd E few
  exact ⟨G,u,p,fun y h => by rw [←b.left]; exact e _ h⟩

def active (L : Finset I) (H : X → Y → Z → Prop) (R : I → Y → Z → Prop) :=
  ∀ i ∈ L, ∀ y z, R i y z → ∃ x, H x y z

theorem low_card {m : ℕ} {P : Y × Z → Prop} (h : ∀ a, P a → ∃ x, H x a.1 a.2)
    (count : AtMost (fun e : X × Y × Z => H e.1 e.2.1 e.2.2 ∧ P e.2) m) :
    AtMost P m := by
  have q := count.proj (Q:=fun (e:X × Y × Z) (a:Y × Z) => a=e.2) (m:=1)
    (fun _ _ => AtMost.byCode (fun _ => 0) (fun _ _ x y _ => x.trans y.symm))
  rw [Nat.mul_one] at q
  apply q.weaken
  intro a ha
  obtain ⟨x,hx⟩ := h a ha
  exact ⟨(x,a),⟨hx,ha⟩,rfl⟩

def FewNeighbors (L : Finset I) (U : Finset Y) (V : Finset Z)
    (R : I → Y → Z → Prop) (d n : ℕ) :=
  (∀ y ∈ U, ∀ i ∈ L, d^2 * (V.filter (R i y)).card ≤ n) ∧
  (∀ z ∈ V, ∀ i ∈ L, d^2 * (U.filter (flip R i z)).card ≤ n)

omit [CharZero F] in
theorem coord_sep (T : Table J sl n) (axis : Bool) (x y z) (a : H x y z) :
    Strata.coord axis (J.q y) ≠ Strata.coord axis (J.r z) := by
  have nz := (J.tri x y z a).2.2.2.2.1
  have le : (J.q y).1 ≠ (J.r z).1 := by
    intro h
    exact nz (Prod.ext h (by rw [T.second,T.third,h]))
  cases axis
  · change (J.q y).2 ≠ (J.r z).2
    rw [T.second,T.third]
    intro eq
    have e := congrArg sl.star eq
    rw [sl.twice,sl.twice] at e
    exact le e
  · exact le

set_option exponentiation.threshold 1024 in
theorem pairContact (D : Grid.Split sl) (big : Large F) {e : ℝ} (he : 0 < e) :
    ∃ d N : ℕ, 0 < d ∧
      ∀ {X Y Z : Type} {H : X → Y → Z → Prop} {J : Realization F H} {n : ℕ},
      N ≤ n → Table J sl n → ∀ {K : Type} [Field K] {P I : Type*} {S : Finset P} {v : P → LocalOrder K}
        {L : Finset I} {w : I → ℝ} {B : ℝ} {A : Subring K} {ev : A →+* F}
        {s : Steps L w S B}, 0 < B → productBound S v →
        ∀ (U : Finset Y) (V : Finset Z) (R : I → Y → Z → Prop),
        active L H R → FewNeighbors L U V R d n → Sheet s v ev R J.q J.r →
        total L w U V R ≤ e * n^2 * B := by
  obtain ⟨d,hd,g⟩ := sparse_limit (show 0 < e/10000 by positivity)
  obtain ⟨M,u⟩ := unconditional D.closed big D.nonreal (degree (Steps.Box d))
  obtain ⟨N,b⟩ := g (M:=M) (t:=2*256) (by decide)
  refine ⟨d,N,hd,?_⟩
  intro X Y Z H J n hN T K _ P I S v L w B A ev s hB pr U V R act sp c
  have sep (i) (hi : i ∈ L) (y z) (r : R i y z) : (J.q y).1 ≠ (J.r z).1 := by
    obtain ⟨x,hx⟩ := act i hi _ _ r
    exact coord_sep T true _ _ _ hx
  have q := b U V R (show 0 < 10000*B by positivity) T.pos hN
    (labels_finset T.ys _) (labels_finset T.zs _) s.pos
    (fun y _ z _ => c.fee_le pr hB.le sep y z) sp.1 sp.2
  refine (q ?_).trans_eq (by ring)
  intro E _ hE A' _ hA
  obtain ⟨f,df,nf,tf⟩ := c.trap pr hB.le hd E hE
  obtain ⟨f',df',nf',tf'⟩ := c.rev.trap pr hB.le hd A' hA
  obtain ⟨m,count,_,pay⟩ := u T
  refine ⟨m,low_card (H:=H) ?_ ?_,pay⟩
  · rintro ⟨y,z⟩ ⟨_,_,i,hi,h⟩
    exact act i hi y z h
  · have result := count _ (.qr (q:=fun y => f (J.q y)=0)
      (r:=fun z => f' (J.r z)=0)
      ⟨fun y => f y=0,⟨f,df,nf,rfl⟩,rfl⟩ ⟨fun z => f' z=0,⟨f',df',nf',rfl⟩,rfl⟩)
    exact result.weaken (fun t h => ⟨h.1,tf _ h.2.1,tf' _ h.2.2.1⟩)

def pairV (axis : Bool) (q : Jet F) := (Strata.coord axis q.x,Strata.coord axis q.v)
def pairW (axis : Bool) (q : Jet F) := (Strata.coord axis q.x,Strata.coord axis q.w)

structure Speeds (J : Realization F H) (sl : RealSlice F)
    (p : X → Jet F) (q : Y → Jet F) (r : Z → Jet F) (c : X → Y → Z → Jet F) : Prop where
  first : ∀ x, (p x).x = J.p x
  second : ∀ y, (q y).x = J.q y
  third : ∀ z, (r z).x = J.r z
  center : ∀ x y z, H x y z → (c x y z).x = J.c x y z
  qr : ∀ y, (q y).v.2 = sl.star (q y).v.1 ∧ (q y).w.2 = sl.star (q y).w.1
  rr : ∀ z, (r z).v.2 = sl.star (r z).v.1 ∧ (r z).w.2 = sl.star (r z).w.1
  localData : ∀ x y z, H x y z → tangent (p x) (c x y z) ∧ tangent (q y) (c x y z) ∧
      tangent (r z) (c x y z) ∧ Rank (p x) (q y) (r z)

/-- Plane, rank and tangent witnesses live at the actual specialization
used by the velocity table. It may differ from the special fiber used by D2. -/
theorem speedContact (D : Grid.Split sl) (big : Large F) {e : ℝ} (he : 0 < e) :
    ∃ d N : ℕ, 0 < d ∧
      ∀ {X Y Z : Type} {H : X → Y → Z → Prop} {J : Realization F H} {n : ℕ},
      N ≤ n → Table J sl n → ∀ {K : Type} [Field K] {P I : Type*} {S : Finset P} {v : P → LocalOrder K}
        {L : Finset I} {w : I → ℝ} {B : ℝ} {A : Subring K} {ev : A →+* F}
        {s : Steps L w S B}, 0 < B → productBound S v →
        ∀ (U : Finset Y) (V : Finset Z) (R : I → Y → Z → Prop),
        active L H R → FewNeighbors L U V R d n →
        ∀ (axis : Bool) (p : X → Jet F) (q : Y → Jet F) (r : Z → Jet F)
          (c : X → Y → Z → Jet F), Speeds J sl p q r c →
        Sheet s v ev R (pairV axis ∘ q) (pairV axis ∘ r) →
        Sheet s v ev R (pairW axis ∘ q) (pairW axis ∘ r) →
        total L w U V R ≤ e * n^2 * B := by
  obtain ⟨d,hd,g⟩ := sparse_limit (show 0 < e/10000 by positivity)
  obtain ⟨t,M,ht,u⟩ := axesBound D big (degree (Steps.Box d))
  obtain ⟨N,b⟩ := g (M:=M) ht
  refine ⟨d,N,hd,?_⟩
  intro X Y Z H J n hN T K _ P I S v L w B A ev s hB pr U V R act sp axis p q r c data cv cw
  have sep (i) (hi : i ∈ L) (y z) (h : R i y z) :
      ((pairV axis ∘ q) y).1 ≠ ((pairV axis ∘ r) z).1 := by
    obtain ⟨x,hx⟩ := act i hi _ _ h
    simp only [Function.comp_apply,pairV,data.second,data.third]
    exact coord_sep T axis _ _ _ hx
  have h := b U V R (show 0 < 10000*B by positivity) T.pos hN
    (labels_finset T.ys _) (labels_finset T.zs _) s.pos
    (fun y _ z _ => cv.fee_le pr hB.le sep y z) sp.1 sp.2
  refine (h ?_).trans_eq (by ring)
  intro E _ hE A' _ hA
  obtain ⟨f,df,nf,tf⟩ := cv.trap pr hB.le hd E hE
  obtain ⟨f',df',nf',tf'⟩ := cv.rev.trap pr hB.le hd A' hA
  obtain ⟨k,dk,nk,tk⟩ := cw.trap pr hB.le hd E hE
  obtain ⟨k',dk',nk',tk'⟩ := cw.rev.trap pr hB.le hd A' hA
  let P := both L w R E A' (d*(10000*B))
  let G (x y z) := H x y z ∧ P (y,z)
  have sub : ∀ x y z, G x y z → H x y z := fun _ _ _ h => h.1
  have price : Cost G n t M := by
    refine u (⟨axis,f,df,nf⟩,⟨axis,k,dk,nk⟩) (⟨axis,f',df',nf'⟩,⟨axis,k',dk',nk'⟩)
      p q r c (T.sub sub) data.first data.second data.third
      (fun x y z h => data.center x y z h.1) ?_
    intro x y z h
    obtain ⟨i,j,l,m⟩ := data.localData x y z h.1
    exact ⟨i,j,l,m,⟨⟨tf y h.2.1,(data.qr y).1⟩,⟨tk y h.2.1,(data.qr y).2⟩⟩,
      ⟨⟨tf' z h.2.2.1,(data.rr z).1⟩,⟨tk' z h.2.2.1,(data.rr z).2⟩⟩⟩
  obtain ⟨m,count,pay⟩ := price
  refine ⟨m,low_card (H:=H) ?_ count,pay⟩
  rintro ⟨y,z⟩ ⟨_,_,i,hi,h⟩
  exact act i hi y z h

end
end Erdos104C4
