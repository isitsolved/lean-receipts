import D1Controller104
import C4Face104

/-! Actual active D1 contacts supplied by the Q,R lanes of Link.linked. -/
namespace Erdos104D1
open Erdos104.OrderDet Erdos104C4 Erdos104C4.Link Finset UnitCircleNetwork
open UnitCircleNetwork.Chords UnitCircleNetwork.T4 UnitCircleNetwork.T4.QE
noncomputable section
open scoped Classical

variable {K F X Y Z α E : Type} [Field K] [Field F] {P I : Type*} {S : Finset P}
    {v : P → LocalOrder K} {B C T : ℝ} {L : Finset I} {w : I → ℝ}
    {R : I → Y → Z → Prop} {U : Finset Y} {V : Finset Z} {n m k : ℕ}
    {H : X → Y → Z → Prop} {J : Realization F H} {sl : RealSlice F}
    {s : Steps L w S T} {ev : K →+* F}

def offset (x y : K × K) := (x.1-y.1)*(x.2-y.2)-4
def response (x y v w : K × K) :=
  (v.1-w.1)*(x.2-y.2)+(x.1-y.1)*(v.2-w.2)

def incident (v : LocalOrder K) (h : ℝ) (x y : Local.Tower K) :=
  v.inside (2*h) (offset x.pos y.pos) ∧
  v.inside (h/100) (response x.pos y.pos (x.t 0 1) (y.t 0 1)) ∧
  v.inside (h/100) (response x.pos y.pos (x.t 1 1) (y.t 1 1))

def jet (x : Local.Tower K) : Velocity.Jet K := ⟨x.pos,x.t 0 1,x.t 1 1⟩

theorem from_active {h : Local.Fieldwork k H K}
    (tab : Table J sl n) (off : D2.Off J) (pr : productBound S v)
    (units : ∀ p∈S, Erdos104C3.constants (v p))
    (hk : 1<k) (ht : 0<B+C) (hp : ∀ i∈L, 0 < s.h i)
    (rates : Local.Rates h S v B C)
    (l : ∀ y, (view ev (jet (h.q y))).x = J.q y)
    (r : ∀ z, (view ev (jet (h.r z))).x = J.r z)
    (act : active L H R) (few : FewNeighbors L U V R m n)
    (nearby : ∀ i∈L, ∀ y z, R i y z →
      incident (v (s.place i)) (s.h i) (h.q y) (h.r z)) :
    Pair s v U V (jet ∘ h.q) (jet ∘ h.r) R (B+C) m n := by
  have four (p) (j : p ∈ S) : (v p).ord 4 = 0 := by
    simpa using (units p j 4 0 (by decide)).2
  have regular (i) (hi : i∈L) (y z) (u:R i y z) :
      offset (h.q y).pos (h.r z).pos ≠ 0 ∧
      (v (s.place i)).filter.high (s.h i/100) (offset (h.q y).pos (h.r z).pos) := by
    constructor
    · intro g
      unfold offset at g
      obtain ⟨x,e⟩ := act i hi y z u
      apply off x y z e
      rw [←l,←r]
      simpa only [dist2,view,jet,image,map_mul,map_sub,map_ofNat] using
        congrArg ev (sub_eq_zero.mp g)
    have f := (nearby i hi y z u).1
    exact f.imp_right fun e => le_trans (by linarith only [hp i hi]) e.le
  refine ⟨⟨pr,four,fun y => paidOfCaps (rates.second y) (rates.mid y 0 1 hk),
      fun z => paidOfCaps (rates.third z) (rates.right z 0 1 hk),ht,?_,tab.pos,
      labels_finset tab.ys _,labels_finset tab.zs _,few⟩,
    ⟨pr,four,fun y => paidOfCaps (rates.second y) (rates.mid y 1 1 hk),
      fun z => paidOfCaps (rates.third z) (rates.right z 1 1 hk),ht,?_,tab.pos,
      labels_finset tab.ys _,labels_finset tab.zs _,few⟩⟩
  · intro i hi y z e
    exact ⟨(regular i hi y z e).1,(regular i hi y z e).2,
      (nearby i hi y z e).2.1.imp_right le_of_lt⟩
  intro i hi y z e
  exact ⟨(regular i hi y z e).1,(regular i hi y z e).2,
    (nearby i hi y z e).2.2.imp_right le_of_lt⟩

theorem diameter [CharZero F] (D : Grid.Split sl) (big : Large F)
    {ε : ℝ} (hε : 0<ε) :
    ∃ p d N : ℕ, 0<p ∧
    ∀ {X Y Z : Type} {H : X → Y → Z → Prop} {J : Realization F H} {n : ℕ},
      N ≤ n → Table J sl n → D2.Off J →
    ∀ {K : Type} [Field K] [CharZero K] [Infinite K] {P I : Type*}
      {S : Finset P} {v : P → LocalOrder K} {L : Finset I} {w : I → ℝ} {T B C : ℝ}
      {s : Steps L w S T} {ev : K →+* F}
      {α E : Type} {A : Finset α} {M : Finset E} {support : E → Finset α}
      {τ : K ≃+* K} {k : ℕ} {P₀ : α → K × K} {C₀ : E → K × K}
      {f : Erdos104.A2.Duo α K} {g : Erdos104.A2.Duo E K}
      (a : Frame A M support P₀ C₀ f g k τ) (l : Seats A M support H),
    Ground l P₀ C₀ ev J →
    productBound S v → (∀ j∈S, Erdos104C3.constants (v j)) →
    1<k → 0<B+C → (∀ i∈L, 0<s.h i) → Local.Rates (linked a l) S v B C →
    ∀ (U : Finset Y) (V : Finset Z) (R : I → Y → Z → Prop),
    active L H R → Clear U J.q d p n → Clear V J.r d p n → FewNeighbors L U V R p n →
    (∀ i∈L, ∀ y z, R i y z →
      incident (v (s.place i)) (s.h i) ((linked a l).q y) ((linked a l).r z)) →
    total L w U V R ≤ ε*n^2*(B+C) := by
  obtain ⟨p,d,N,hp,gain⟩ := controller D big hε
  refine ⟨p,d,N,hp,?_⟩
  intro X Y Z H J n hn table off K _ _ _ P I S v L w T B C s ev
    α E A M support τ k P₀ C₀ f g a l ground pr units hk ht pos rates U V R act cx cy few nearby
  have ok := speeds a ground hk
  let b := linked a l
  exact gain hn table ev U V R (jet ∘ b.q) (jet ∘ b.r)
    (fun x => port ev f (l.p x)) (fun x y z => port ev g (l.c x y z)) act cx cy
    (from_active (ev:=ev) table off pr units hk ht pos rates ok.second ok.third act few nearby) ok

end
end Erdos104D1
#print axioms Erdos104D1.diameter
