import Anchor104

/-! A second jet order need not be fixed before choosing the fee for the first.
The two approximating systems need only share all positions and all valuation
data. Neither approximation is required to prolong the other. -/

namespace Erdos104.Anchor
open A0 A1 A2 CapScaleVal101 CapVal101 Erdos104Valuation Finset
open scoped Classical
noncomputable section
variable {F : Type} [Field F] [Algebra RF F] [FiniteDimensional RF F]
    {α E : Type} {V : Finset α} {A : Finset E} {s : E→Finset α}
    {P : α→F×F} {C : E→F×F} {D B k h m l : ℕ} {γ : ℝ}
    {X:α→ℂ × ℂ} {Y:E→ℂ × ℂ} {v:F→+*ℂ}

structure Extra (d:Frame V A s X Y k h γ) (m l:ℕ) where
  f : Duo α d.K
  g : Duo E d.K
  raw : Raw V A s d.p d.c f g m
  low : Rate V f m 1 (l*d.B)
  center : Rate A g m 1 (l*d.B)

abbrev Extra.second {d:Frame V A s X Y k h γ} (u:Extra d m l) : Frame V A s X Y m l γ :=
  ⟨d.K,d.v,d.τ,d.conj,d.flip,d.fees,d.p,d.c,u.f,u.g,d.phys,d.match_,u.raw,
    d.m,d.Z,d.S,d.pos,d.med,d.cov,d.scale,d.shift,d.B,d.bpos,d.bound,d.vp,d.vc,u.low,u.center⟩

structure Along (d:Delivery V A s P C v k h) (m l:ℕ) where
  f : Duo α d.L
  g : Duo E d.L
  raw : Raw V A s (mapVec d.w ∘ P) (mapVec d.w ∘ C) f g m
  low : Rate V f m d.a (d.b*l)
  center : Rate A g m d.a (d.b*l)

theorem paid_later {a b c e:ℕ} {f:Duo α F}
    (q:Rate V f m c (e*(l*(b*B/a)))) :
    Rate V f m (a*c) ((e*b)*(l*B)) := by
  have one (x:ℕ) (bound:c*x≤e*(l*(b*B/a))) : a*c*x≤e*b*(l*B) := by
    calc
      _ = a*(c*x) := by ring
      _ ≤ a*(e*(l*(b*B/a))) := Nat.mul_le_mul_left _ bound
      _ = (e*l)*(a*(b*B/a)) := by ring
      _ ≤ (e*l)*(b*B) := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
      _ = _ := by ring
  intro t i hi z hz
  exact ⟨one _ (q t i hi z hz).1,one _ (q t i hi z hz).2⟩

omit [Algebra RF F] [FiniteDimensional RF F] in
theorem trim {f:Duo α F} {g:Duo E F} (q:Raw V A s P C f g k) (le:m≤k) :
    Raw V A s P C f g m :=
  ⟨q.vert,q.edge,fun t e he i hi n hn => q.conv t e he i hi n (hn.trans_le le),q.full⟩


theorem lift_rates (D:ℕ) : ∃t:ℕ→ℕ,∀ j,1<j → lifting D j (t j) := by
  have one (j:ℕ) : ∃ l,1<j → lifting D j l := by
    by_cases q:1<j
    · obtain _|j:=j
      · omega
      obtain ⟨l,b⟩:=jet_lift D j (by omega)
      exact ⟨l,fun _=>b⟩
    exact ⟨0,fun h=>False.elim (q h)⟩
  choose t ht using one
  exact ⟨t,ht⟩

set_option maxHeartbeats 3600000 in
theorem deliveries [DecidableEq α] {f:Duo α F} {g:Duo E F}
    {t:ℕ→ℕ} (up:∀j,1<j → lifting D j (t j))
    (pk:1<k) (data:Data V A s D) (tri:∀e∈A,(s e).card=3)
    (ch:Chassis A s V P C B) (z:F) (nz:0<height z) (bz:height z≤B)
    (ad:Reflection.Eligible v) (I:Finset ℕ) (valid:∀j∈I,1<j)
    (q:Raw V A s P C f g (max k (I.sup id))) :
    ∃d:Delivery V A s P C v k (t k*B),∀j∈I,Nonempty (Along d j (t j*B)) := by
  induction I using Finset.induction_on with
  | empty =>
    obtain ⟨d⟩:=(up k pk data tri ch (trim q (le_max_left _ _)) z nz bz).deliver ad
    exact ⟨d,fun j hj=>False.elim (notMem_empty j hj)⟩
  | @insert m I _ ih =>
    have sub : I⊆insert m I:=subset_insert _ _
    have prior : max k (I.sup id) ≤ max k ((insert m I).sup id) :=
      max_le_max le_rfl (Finset.sup_mono sub)
    obtain ⟨d,old⟩:=ih (fun _ e=>valid _ (sub e)) (trim q prior)
    have pm:=valid _ (mem_insert_self _ _)
    have le:m≤max k ((insert m I).sup id):=
      (show m≤(insert m I).sup id from Finset.le_sup (f:=id) (mem_insert_self _ _)).trans
        (le_max_right _ _)
    have ee:Reflection.Eligible d.ev := by
      obtain ⟨σ,o,t,r⟩:=ad.witness
      refine ⟨⟨σ,o,t,?_⟩⟩
      intro x
      rw [←d.w.commutes x,←d.w.commutes (σ x),d.same,d.same]
      exact r x
    have cap (x:F) (u:height x≤B) : height (d.w x)≤d.b*B/d.a := by
      apply (Nat.le_div_iff_mul_le d.pa).mpr
      rw [mul_comm,d.sc]
      exact Nat.mul_le_mul_left _ u
    have pos : 0<height (d.w z) := by
      apply pos_of_mul_pos_right _ (Nat.zero_le d.a)
      rw [d.sc]
      exact Nat.mul_pos d.pb nz
    obtain ⟨r⟩:=(up m pm data tri (ch.map d.w.toRingHom cap)
      ((trim q le).map d.w.toRingHom)
      (d.w z) pos (cap z bz)).deliver ee
    have sc (x:F): d.a*r.a*height ((r.w.comp d.w) x)=r.b*d.b*height x := by
      rw [AlgHom.comp_apply,mul_assoc,r.sc,mul_left_comm,d.sc,←mul_assoc]
    have u := d.low.grow r.w r.sc
    have w := d.center.grow r.w r.sc
    rw [←mul_assoc r.b d.b] at u w
    let b:Delivery V A s P C v k (t k*B):=
      ⟨r.L,r.w.comp d.w,d.a*r.a,r.b*d.b,Nat.mul_pos d.pa r.pa,Nat.mul_pos r.pb d.pb,
       sc,r.τ,r.ev,(fun x=>(r.same _).trans (d.same x)),r.conjugate,r.flip,r.fees,
       transfer r.w d.vert,transfer r.w d.edge,d.raw.map r.w.toRingHom,u,w⟩
    refine ⟨b,?_⟩
    intro j hj
    rcases mem_insert.mp hj with eq|oldj
    · subst j
      exact ⟨⟨r.vert,r.edge,r.raw,
        paid_later (a:=d.a) (b:=d.b) (B:=B) (l:=t m) r.low,
        paid_later (a:=d.a) (b:=d.b) (B:=B) (l:=t m) r.center⟩⟩
    obtain ⟨y⟩:=old j oldj
    have pl:=y.low.grow r.w r.sc
    have cl:=y.center.grow r.w r.sc
    rw [←mul_assoc r.b d.b] at pl cl
    exact ⟨⟨transfer r.w y.f,transfer r.w y.g,y.raw.map r.w.toRingHom,pl,cl⟩⟩

end
end Erdos104.Anchor

namespace Erdos104.Anchor
open A0 A1 A2 CapScaleVal101 CapVal101 Erdos104Valuation Finset
open scoped Classical
noncomputable section
variable {F : Type} [Field F] [Algebra RF F] [FiniteDimensional RF F]
    {α E : Type} {V : Finset α} {A : Finset E} {s : E→Finset α}
    {P : α→F×F} {C : E→F×F} {D B k a b h : ℕ} {γ : ℝ}

variable {X:α→ℂ × ℂ} {Y:E→ℂ × ℂ} {v:F→+*ℂ}
    [Algebra ℂ F] [IsScalarTower ℂ RF F] [DecidableEq α]

set_option maxHeartbeats 3200000 in
theorem backFamily {I:Finset ℕ} {t₀:ℕ→ℕ} (data:Design A s V γ) (old:Physical A s V P C)
    (match0:Align V A X Y P C v) {i j z:α} {e:E} (hi:i∈V) (hj:j∈V)
    (hz:z∈V) (he:e∈A) (zero:P z=0) (one:jump P C e z=1)
    (non:¬∃c:ℂ,algebraMap ℂ F c=chord (P i) (P j))
    (d:Delivery V A s P C v k (h*original V A P C (chord (P i) (P j))))
    (added:∀r∈I,Nonempty (Along d r (t₀ r*original V A P C (chord (P i) (P j))))) :
    ∃ z:Frame V A s X Y k (outlay h) γ,∀r∈I,Nonempty (Extra z r (outlay (t₀ r))) := by
  let w:=d.w
  let Q:=mapVec w ∘ P
  let R:=mapVec w ∘ C
  let : Algebra ℂ d.L := Algebra.compHom d.L (algebraMap ℂ RF)
  have : IsScalarTower ℂ RF d.L := IsScalarTower.of_algebraMap_eq' rfl
  have ph : Physical A s V Q R:=physical_map old w.toRingHom
  have mt : Align V A X Y Q R d.ev:=match0.transfer w.toRingHom d.ev d.same
  have keep := retained w non
  obtain ⟨e',he',u,hu,y,hy,m,nz,t,med,cov,p,g,r,l,b⟩:=standard ph data hi hj keep
  let a:=jump Q R e' u
  let o:=Q y
  let J:=placeAt a o
  let Z:=sites (functionPrincipal d.L) Q R A s
  let S:=A0.scale (functionPlaces d.L) Z m (J ∘ Q) (J ∘ R) A s
  let B:=⌊200*(factor γ*S)⌋₊
  change 1≤2*(factor γ*S) at g
  have bp:0<B:=Nat.le_floor (by push_cast;linarith)
  have bl:(B:ℝ)≤200*(factor γ*S):=Nat.floor_le (by linarith)
  have lv (i) (hi:i∈V) : height (J (Q i)).1+height (J (Q i)).2≤B :=
    pairbound ((l i hi).trans (show factor γ*S ≤ 200*(factor γ*S) by linarith))
  have lc (e) (he:e∈A) : height (J (R e)).1+height (J (R e)).2≤B :=
    pairbound (b e he)
  have z0:Q z=0:=by simp [Q,zero,mapVec]
  have z1:jump Q R e z=1:=by
    simpa only [jump,Q,R,Function.comp_apply,mapVec,map_sub,map_one] using congrArg w one
  obtain ⟨hw,jo,pp,cc⟩:=support_bound (o:=o) nz hz he z0 z1 
    (fun i hi=>by have h:=lv i hi;exact ⟨(Nat.le_add_right _ _).trans h,(Nat.le_add_left _ _).trans h⟩) (fun i hi=>by have h:=lc i hi;exact ⟨(Nat.le_add_right _ _).trans h,(Nat.le_add_left _ _).trans h⟩)
  have pay:=cross (P:=P) (C:=C) w d.sc hi hj pp cc
  have al:=mt.place nz (mt.rv y hy) (mt.rv _ (data.ground _ he' hu)) (mt.re _ he') rfl (ph.hit _ he' _ hu)
  let actual:Frame V A s X Y k (outlay h) γ := ⟨d.L,d.ev,d.τ,d.conjugate,d.flip,d.fees,J ∘ Q,J ∘ R,
    (fun t i=>J ∘ d.vert t i),(fun t e=>J ∘ d.edge t e),t,al,d.raw.place nz o,m,Z,S,p,
    med,cov,rfl,r,B,bp,bl,lv,lc,send d.pa d.low pay hw jo,send d.pa d.center pay hw jo⟩
  refine ⟨actual,?_⟩
  intro n hn
  obtain ⟨ex⟩:=added n hn
  exact ⟨⟨(fun t i=>J ∘ ex.f t i),(fun t e=>J ∘ ex.g t e),ex.raw.place nz o,
    send d.pa ex.low pay hw jo,send d.pa ex.center pay hw jo⟩⟩

end
end Erdos104.Anchor

namespace Erdos104.Anchor
open A0 A1 A2 CapScaleVal101 CapVal101 Erdos104Valuation Finset
open scoped Classical
noncomputable section
variable {F : Type} [Field F] [Algebra RF F] [FiniteDimensional RF F]
    {α E : Type} {V : Finset α} {A : Finset E} {s : E→Finset α}
    {P : α→F×F} {C : E→F×F} {D B k a b h : ℕ} {γ : ℝ}

variable {X:α→ℂ × ℂ} {Y:E→ℂ × ℂ} {v:F→+*ℂ} [DecidableEq α]

theorem anchorFamily {I:Finset ℕ} {t:ℕ→ℕ} [Algebra ℂ F] [IsScalarTower ℂ RF F]
    (up:∀ j,1<j → lifting D j (t j)) (pk:1<k) (ok:∀j∈I,1<j) (dat:Data V A s D) (d:Design A s V γ)
    (ph:Physical A s V P C) (mt:Align V A X Y P C v)
    (ad:Reflection.Eligible v) (g:∀e∈A,∀i∈s e,∀j∈s e,i≠j→chord (P i) (P j)≠4)
    {f:Duo α F} {b:Duo E F} (raw:Raw V A s P C f b (max k (I.sup id)))
    {i j:α} (hi:i∈V) (hj:j∈V)
    (non:¬∃c:ℂ,algebraMap ℂ F c=chord (P i) (P j)) :
    ∃d:Frame V A s X Y k (outlay (t k)) γ,∀r∈I,Nonempty (Extra d r (outlay (t r))) := by
  obtain ⟨e,he⟩:=d.links
  obtain ⟨z,hz⟩:=card_pos.mp (show 0<(s e).card by rw [d.three _ he];decide)
  have hv:=d.ground _ he hz
  let a:=jump P C e z
  have nz:a≠0:=(ph.hit _ he _ hz).nz
  let J:=placeAt a (P z)
  let Q:=J ∘ P
  let R:=J ∘ C
  let u:=chord (Q i) (Q j)
  let B:=original V A Q R u
  have orig : Physical A s V Q R := (ph.rotate nz).shift (turn a (P z))
  have ch : Chassis A s V Q R B := by
    refine ⟨orig,?_,fun _ l=>ceiling_short _ _ l (le_trans (le_max_left _ _) (le_max_left _ _)),
      fun _ l=>ceiling_short _ _ l (le_trans (le_max_right _ _) (le_max_left _ _))⟩
    intro r hr x hx y hy ne
    rw [show chord (Q x) (Q y)=chord (P x) (P y) from chord_same nz _ _ _]
    exact g r hr x hx y hy ne
  have no : ¬∃c:ℂ,algebraMap ℂ F c=u := by
    rw [show u=chord (P i) (P j) from chord_same nz _ _ _]
    exact non
  have pu:0<height u:=Nat.pos_of_ne_zero (fun e=>no ((constant_iff F u).mp e))
  obtain ⟨l,added⟩:=deliveries up pk dat d.three ch u pu (le_max_right _ _) ad I ok
    (raw.place nz (P z))
  have q:=mt.place nz (mt.rv _ hv) (mt.rv _ hv) (mt.re _ he) rfl (ph.hit _ he _ hz)
  refine backFamily (t₀:=t) (h:=t k) d orig q hi hj hv he ?_ ?_ no l added
  · exact sub_self _
  exact (jump_eq a (P z) P C e z).trans (div_self nz)

end
end Erdos104.Anchor

namespace Erdos104.Anchor
open A0 A1 A2 CapScaleVal101 CapVal101 Erdos104Valuation Finset
open scoped Classical
noncomputable section
variable {F : Type} [Field F] [Algebra RF F] [FiniteDimensional RF F]
    {α E : Type} {V : Finset α} {A : Finset E} {s : E→Finset α}
    {P : α→F×F} {C : E→F×F} {D B k a b h : ℕ} {γ : ℝ}

theorem many (γ:ℝ) (pos:0<γ) :
    ∃ H:ℕ→ℕ,(∀m,0<H m) ∧ ∀ k:ℕ,1<k → ∀ I:Finset ℕ,(∀m∈I,1<m) →
      ∀{α E:Type} [DecidableEq α] {V:Finset α}
      {A:Finset E} {s:E→Finset α} {X:α→ℂ × ℂ} {Y:E→ℂ × ℂ},
      Design A s V γ → Physical A s V X Y → M1.sharp s A X → M1.Shape A s X →
      (∀i∈V,(X i).2=Star.star (X i).1) → (∀e∈A,(Y e).2=Star.star (Y e).1) →
      ∃d:Frame V A s X Y k (H k) γ,∀m∈I,Nonempty (Extra d m (H m)) := by
  obtain ⟨D,l⟩:=exists_nat_gt (1/γ)
  have pd:0<D:=by exact_mod_cast ((div_pos one_pos pos).trans l)
  have u:1≤(D:ℝ)*γ := ((div_lt_iff₀ pos).mp l).le
  obtain ⟨t,up⟩:=lift_rates D
  refine ⟨fun j=>outlay (t j),fun j => Nat.zero_lt_succ (16 * t j + 2),?_⟩
  intro k pk I ok α E _ V A s X Y d ph sh g r y
  have high:1<max k (I.sup id):=pk.trans_le (le_max_left _ _)
  obtain ⟨F,i,a,j,c,m,v,p,q,f,b,ad,fv,fe,pl,off,raw,x,hx,z,hz,no⟩ :=
    M1.realize ph sh g d.links d.ground r high
  exact anchorFamily up pk ok (density d pd u) d pl (beginAt fv fe r y) ad off raw hx hz no

end
end Erdos104.Anchor
#print axioms Erdos104.Anchor.many
