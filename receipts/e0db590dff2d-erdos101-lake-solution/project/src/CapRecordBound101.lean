import CapForceRole101

namespace CapRecordBound101
open CapImplicit101 CapGridData101 CapGridRecord101 CapSmooth101 CapCurveRegular101
open CapWeb101 (Hit Triple s t S)
open CapShapes101 CapWebCount101 CapForceRole101
noncomputable section
open Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {ι:Type} {n J D d k:ℕ} {E F:Finset ι} {role:Fin 4→ι→ℝ} {A:ι→ℝ} {Y:ℝ→ℝ}

structure Sheet (d:ℕ) (E:Finset ι) (role:Fin 4→ι→ℝ) (A:ι→ℝ) (Y:ℝ→ℝ) where
  f : Fin 4→Poly
  nz : ∀i,f i≠0
  deg : ∀i,(f i).totalDegree≤d
  ok : ∀i,∀e∈E, Regular (f i) (jet Y (f i) (role i e)) ∧
    (jet Y (f i) (role i e)).v ≠ 0 ∧ (jet Y (f i) (role i e)).u ≠ A e

variable (h:Record D n E role A Y) (T:Sheet d E role A Y)
def Sheet.j (T:Sheet d E role A Y) (i:Fin 4) (e:ι) := jet Y (T.f i) (role i e)
def Sheet.bad (T:Sheet d E role A Y) (i j l:Fin 4) :=
  E.filter (fun e=>S (A e) (T.j i e) (T.j j e) (T.j l e)≠0)

include h T in
theorem input (i j l:Fin 4) (hij:i≠j) (hil:i≠l) (hjl:j≠l)
    (sub:F⊆E) (den:n^2≤J*F.card) :
    Input d J n F (role i) (role j) (role l) A Y := by
  have r:=restrict h sub
  exact ⟨den,r.size _,r.size _,r.size _,r.pair i j hij,r.pair i l hil,r.pair j l hjl,
    r.slope _,r.slope _,r.diff i l hil,r.diff j l hjl,r.line _ _,r.line _ _,
    ⟨T.f i,T.nz i,T.deg i,fun e he=>(T.ok i e (sub he)).1.1⟩,
    ⟨T.f j,T.nz j,T.deg j,fun e he=>(T.ok j e (sub he)).1.1⟩⟩
include h T in
theorem panel (i j l:Fin 4) (hij:i≠j) (hil:i≠l) (hjl:j≠l)
    (hn:E.Nonempty) : Nonempty (Panel d (T.bad i j l) (role i) (role j) (role l)) := by
  let c:Curves d:=⟨T.f i,T.f j,T.f l,T.deg i,T.deg j,T.deg l⟩
  let b:=fun e=>Y (role i e)-A e*role i e
  have hit (r:Fin 4) (e:ι) (he:e∈E):Hit (A e) (b e) (T.j r e):=by
    refine ⟨?_,(T.ok r e he).2.2⟩
    change Y (role r e)=A e*role r e+(Y (role i e)-A e*role i e)
    linear_combination -(h.line r i e he)
  let mk:=(fun e (he:e∈E)=>(⟨c,T.j i e,T.j j e,T.j l e,A e,b e,(T.ok i e he).1,
    (T.ok j e he).1,(T.ok l e he).1,⟨hit _ e he,hit _ e he,hit _ e he,
    h.diff j i hij.symm e he,h.diff l i hil.symm e he,h.diff j l hjl e he⟩⟩:Mark d))
  obtain ⟨e₀,h₀⟩:=hn
  let m:=fun e=>if he:e∈E then mk e he else mk e₀ h₀
  have eq (e:ι) (he:e∈E):m e=mk e he:=dif_pos he
  refine ⟨⟨c,m,?_,?_,?_,?_,?_⟩⟩
  all_goals
    intro e he
    obtain ⟨he',hz⟩:=Finset.mem_filter.mp he
    rw [eq e he']
  all_goals first | exact hz | rfl
theorem four (a b c d:ℝ) (ha:a≠0) :
    (a+b+c≠0 ∨ a+b+d≠0) ∨ (a+c+d≠0 ∨ b+c+d≠0) := by
  by_contra! h
  apply ha
  linarith only [h.1.1,h.1.2,h.2.1,h.2.2]

include T in
theorem covered :
    E ⊆ (T.bad 0 1 2 ∪ T.bad 0 1 3) ∪ (T.bad 0 2 3 ∪ T.bad 1 2 3) := by
  intro e he
  have ok:=T.ok 0 e he
  have ne:s (A e) (T.j 0 e)≠0 := mul_ne_zero (neg_ne_zero.mpr ok.2.1)
    (pow_ne_zero _ (inv_ne_zero (sub_ne_zero.mpr ok.2.2)))
  rcases four _ (s (A e) (T.j 1 e)) (s (A e) (T.j 2 e)) (s (A e) (T.j 3 e)) ne
    with (z|z)|(z|z)
  · exact Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨he,z⟩))))
  · exact Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨he,z⟩))))
  · exact Finset.mem_union.mpr (.inr (Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨he,z⟩))))
  exact Finset.mem_union.mpr (.inr (Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨he,z⟩))))

include T in
theorem clash (den:n^2≤k*E.card) (small:∀i j l:Fin 4,i≠j→i≠l→j≠l→
    4*k*(T.bad i j l).card<n^2) : False := by
  have a:=small 0 1 2 (by decide) (by decide) (by decide)
  have b:=small 0 1 3 (by decide) (by decide) (by decide)
  have c:=small 0 2 3 (by decide) (by decide) (by decide)
  have z:=small 1 2 3 (by decide) (by decide) (by decide)
  have card:=((Finset.card_le_card (covered T)).trans (Finset.card_union_le _ _)).trans
    (Nat.add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _))
  have rough:=Nat.mul_le_mul_left k card
  nlinarith only [a,b,c,z,rough,den]
theorem bound (D J:ℕ) : Bound D J := by
  obtain ⟨d,k,N,hk,run⟩:=all_ready D J
  obtain ⟨L,stop⟩:=CapFreeCount101.web d (4*k) (by omega)
  refine ⟨N+L+1,?_⟩
  intro ι n E role A Y large h
  by_contra! den
  obtain ⟨F,sub,den',ok⟩:=run (by omega : N≤n) h den
  have hn:F.Nonempty:=by
    by_contra e
    rw [Finset.not_nonempty_iff_eq_empty.mp e,Finset.card_empty,Nat.mul_zero] at den'
    exact (not_lt_of_ge den') (Nat.pow_pos (by omega))
  have hf:=restrict h sub
  choose f nz deg reg using (show ∀i,∃g:Poly,g≠0 ∧ g.totalDegree≤d ∧
    ∀e∈F,Regular g (jet Y g (role i e)) ∧ (jet Y g (role i e)).v ≠ 0 ∧
    (jet Y g (role i e)).u ≠ A e from ok)
  let B:Sheet d F role A Y:=⟨f,nz,deg,reg⟩
  apply clash B den'
  intro i j l hij hil hjl
  by_contra! dense
  have hh:B.bad i j l⊆F:=Finset.filter_subset _ _
  obtain ⟨w⟩:=panel hf B i j l hij hil hjl hn
  exact stop (by omega : L≤n) (input hf B i j l hij hil hjl hh dense) w
end
end CapRecordBound101
#print axioms CapRecordBound101.input
#print axioms CapRecordBound101.panel
#print axioms CapRecordBound101.covered
#print axioms CapRecordBound101.clash
#print axioms CapRecordBound101.bound
