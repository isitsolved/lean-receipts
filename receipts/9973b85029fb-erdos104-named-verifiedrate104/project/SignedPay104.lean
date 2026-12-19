import SignedMixed104
import SignedFlag104
import D2Signed104

/-! Actual three oriented charges for the same record law as D3.
The argument uses only injection into role pairs and the exact seats. -/
namespace Erdos104.Anchor.Roster
open Finset A0 Erdos104C4.Bridge
open Erdos104C4.Link (Seats)
open scoped Classical
noncomputable section

variable {α E X Y Z:Type} {V:Finset α} {A:Finset E} {s:E→Finset α}
  {H:X→Y→Z→Prop} {l:Seats V A s H} {γ:ℝ}
  {P:α→ℂ × ℂ} {C:E→ℂ × ℂ} {k h:ℕ}
  (r:Roster l) (d:Frame V A s P C k h γ)

def billJ (key:d.Site→Frame.Name V) (t:d.Site) :=
  ∑ e:A,D3.J (r.primary d t) (r.secondary d t) (key t) e

variable [DecidableEq α] (D:Design A s V γ)
include D

include r in
theorem count_upper : (A.card:ℝ)≤(V.card:ℝ)^2 := by
  have u:=r.roleP.unique D r.roleQ (fun e=>(r.apart e e).1)
  have h : (univ:Finset A).card ≤ (V ×ˢ V).card :=
    card_le_card_of_injOn (fun e=>(r.p e,r.q e))
      (fun e _=>mem_product.mpr ⟨r.roleP.live e,r.roleQ.live e⟩) u.injOn
  rw [card_univ,Fintype.card_coe,card_product,←sq] at h
  exact_mod_cast h

theorem Role.odd_pairs {f g:A→α} (p:Role V s f) (q:Role V s g) (sep:∀e,f e≠g e)
    (t:d.Site) (a:Frame.Name V) :
    ∑ e:A,G1.away a (d.major t (.inl (f e))) (d.major t (.inl (g e))) ≤
      ((d.loss t a).card:ℝ)^2 := by
  have convertSum (P : A → Prop) [DecidablePred P] :
      (∑ e : A, D3.bit (P e)) = ((univ.filter P).card : ℝ) := by
    rw [← mul_one (((univ.filter P).card : ℝ)), ← nsmul_eq_mul, ← sum_const, sum_filter]
    apply sum_congr rfl
    intro e _
    by_cases hp : P e <;> simp [D3.bit, hp]
  unfold G1.away
  rw [convertSum (fun e : A => d.major t (.inl (f e))≠a ∧ d.major t (.inl (g e))≠a)]
  have z : (univ.filter (fun e:A =>
      d.major t (.inl (f e))≠a ∧ d.major t (.inl (g e))≠a)).card ≤
      (d.loss t a ×ˢ d.loss t a).card := by
    refine card_le_card_of_injOn (fun e=>(f e,g e)) ?_ (p.unique D q sep).injOn
    intro e he
    obtain ⟨_,b,c⟩:=mem_filter.mp he
    exact mem_product.mpr ⟨mem_filter.mpr ⟨p.live e,b⟩,mem_filter.mpr ⟨q.live e,c⟩⟩
  rw [card_product,←sq] at z
  exact_mod_cast z

omit D [DecidableEq α] in
private theorem pair_cost (t:d.Site) {x:α} (u:x∈V) (y:α) :
    G1.dual (d.major t (.inl x)) (d.major t (.inl y))
      (d.minorLabel t (.inl x)) (d.minorLabel t (.inl y)) = D3.bit (d.active t x y) :=
  congrArg D3.bit (propext (d.middle t u y))

omit D [DecidableEq α] in
private theorem reverse_cost (t:d.Site) (x:α) {y:α} (u:y∈V) :
    G1.dual (d.major t (.inl x)) (d.major t (.inl y))
      (d.minorLabel t (.inl x)) (d.minorLabel t (.inl y)) = D3.bit (d.active t y x) :=
  congrArg D3.bit (propext ((and_congr eq_comm eq_comm).trans (d.middle t u x)))

variable [Fintype X] [Fintype Y] [Fintype Z]

theorem one_cell (key:d.Site→Frame.Name V) (t:d.Site) :
    r.billJ d key t ≤
      3*(hits H (fun _ y z=>d.active t (l.q y) (l.r z))+
         hits H (fun x _ z=>d.active t (l.r z) (l.p x))+
         hits H (fun x y _=>d.active t (l.p x) (l.q y)))+
      9*((d.loss t (key t)).card:ℝ)^2 := by
  let a:=key t
  let c:=fun i=>d.major t (.inl i)
  have point (e:A) : D3.J (r.primary d t) (r.secondary d t) a e ≤ 3*
      ((D3.bit (d.active t (r.p e) (r.q e)) + D3.bit (d.active t (r.u e) (r.p e)) +
        D3.bit (d.active t (r.q e) (r.u e))) +
       (G1.away a (c (r.p e)) (c (r.q e)) + G1.away a (c (r.p e)) (c (r.u e)) +
        G1.away a (c (r.q e)) (c (r.u e)))) := by
    rw [←pair_cost d t (r.roleP.live e) (r.q e),←reverse_cost d t (r.p e) (r.roleR.live e),
      ←pair_cost d t (r.roleQ.live e) (r.u e)]
    exact G1.three (r.cross d t) a e
  have h:=sum_le_sum (s:=univ) fun e _=>point e
  simp only [←mul_sum,sum_add_distrib] at h
  have i:=r.roleP.odd_pairs d D r.roleQ (fun e=>(r.apart e e).1) t a
  have j:=r.roleP.odd_pairs d D r.roleR (fun e=>(r.apart e e).2.1) t a
  have m:=r.roleQ.odd_pairs d D r.roleR (fun e=>(r.apart e e).2.2) t a
  have x : (∑ e:A,D3.bit (d.active t (r.p e) (r.q e))) =
      hits H (fun x y _=>d.active t (l.p x) (l.q y)) :=
    r.total_eq (fun x y _=>D3.bit (d.active t (l.p x) (l.q y)))
  have y : (∑ e:A,D3.bit (d.active t (r.u e) (r.p e))) =
      hits H (fun x _ z=>d.active t (l.r z) (l.p x)) :=
    r.total_eq (fun x _ z=>D3.bit (d.active t (l.r z) (l.p x)))
  have z : (∑ e:A,D3.bit (d.active t (r.q e) (r.u e))) =
      hits H (fun _ y z=>d.active t (l.q y) (l.r z)) :=
    r.total_eq (fun _ y z=>D3.bit (d.active t (l.q y) (l.r z)))
  rw [x,y,z] at h
  refine h.trans ?_
  dsimp only [c,a] at i j m ⊢
  linarith only [i,j,m]

end
end Erdos104.Anchor.Roster
#print axioms Erdos104.Anchor.Roster.one_cell