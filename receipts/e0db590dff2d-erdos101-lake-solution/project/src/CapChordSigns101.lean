import CapChordLaw101

namespace CapChordDual101
open CapBandPoly101 CapChordImplicit101 CapChordData101 CapChordWeb101 CapChordSmooth101
open CapChordLaw101
noncomputable section
open Classical Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {ι α β:Type} {E F G:Finset ι} {n m D J L p K:ℕ}
  {X Z P b:ι→ℂ} {Y:ℂ→ℂ} {f g:Poly}

theorem many {S:Finset α} (f:ι→α) (h:∀e∈E,f e∈S) (hp:E.Nonempty)
    (hs:S.card≤n) : ∃x∈S,E.card≤n*(E.filter (fun i=>f i=x)).card:=by
  obtain ⟨i,hi⟩:=hp
  obtain ⟨x,hx,t⟩:=S.exists_max_image (fun y=>(E.filter (fun j=>f j=y)).card) ⟨f i,h i hi⟩
  refine ⟨x,hx,?_⟩
  have u:=CapGridCount101.size (m:=(E.filter (fun j=>f j=x)).card) f h (fun y hy=>t y hy)
  rw [mul_comm] at u
  exact u.trans (Nat.mul_le_mul_right _ hs)

def tang (Y:ℂ→ℂ) (f:Poly) (r:ℂ→ℂ) (x z:ℂ):=r x*((jet Y f x).u*(z-x)-(Y z-Y x))
def linear (E:Finset ι) (X Z:ι→ℂ) (Y:ℂ→ℂ) (f g:Poly) (r s:ℂ→ℂ) :=
  (∀x∈E.image X,r x≠0) ∧ ∀i∈E,tang Y f r (X i) (Z i)+tang Y g s (Z i) (X i)=0

def cube (a:ℂ) := (IsAlgClosed.exists_pow_nat_eq a (by decide : 0<3)).choose
theorem cube_eq (a:ℂ) : cube a^3=a:=
  (IsAlgClosed.exists_pow_nat_eq a (by decide : 0<3)).choose_spec
theorem cube_ne {a:ℂ} (h:a≠0) : cube a≠0:=by
  intro hz
  exact h (by rw [←cube_eq a,hz];norm_num)

def normJet (q:ℂ) (j:Jet ℂ) := cube j.v / (j.u-q)
theorem norm_pow (q:ℂ) (j:Jet ℂ) : normJet q j ^ 3 = -s q j:=by
  rw [normJet,div_pow,cube_eq,s,t,inv_pow]
  ring

theorem unit_factor {x z:Jet ℂ} {q:ℂ}
    (vx:x.v≠0) (tx:x.u≠q) (law:S q x z=0) :
    (normJet q z/normJet q x)^3= -1:=by
  have nz:normJet q x≠0:=div_ne_zero (cube_ne vx) (sub_ne_zero.mpr tx)
  rw [div_pow,div_eq_iff (pow_ne_zero _ nz),
    norm_pow,norm_pow]
  unfold S at law
  linear_combination -law

theorem tangent_pair {x z q c γ:ℂ} (hx:Y x=q*x+c) (hz:Y z=q*z+c)
    (vx:(jet Y f x).v≠0) (tx:(jet Y f x).u≠q)
    (vz:(jet Y g z).v≠0) (tz:(jet Y g z).u≠q)
    (h:normJet q (jet Y g z)/normJet q (jet Y f x)=γ) :
    tang Y f (fun y=>(cube (jet Y f y).v)⁻¹) x z+
    tang Y g (fun y=>γ/(cube (jet Y g y).v)) z x=0:=by
  subst γ
  unfold tang normJet
  rw [hx,hz]
  have a:=cube_ne vx
  have b:=cube_ne vz
  have d:=sub_ne_zero.mpr tx
  have e:=sub_ne_zero.mpr tz
  field_simp
  ring
theorem signs (h:Laws D n E X Z P b Y f g) (hp:E.Nonempty) :
    ∃F⊆E,E.card≤3*F.card ∧ ∃r s:ℂ→ℂ,linear F X Z Y f g r s:=by
  let v (i:ι):=normJet (P i) (jet Y g (Z i)) / normJet (P i) (jet Y f (X i))
  let T:=Polynomial.nthRootsFinset 3 (-1:ℂ)
  have hv:∀i∈E,v i∈T:=by
    intro i hi
    apply (Polynomial.mem_nthRootsFinset (by decide : 0<3) _).mpr
    exact unit_factor (h.left.bend i hi) (h.left.trans i hi) (h.law i hi)
  have ht:T.card≤3:=(Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
  obtain ⟨γ,_,mass⟩:=many v hv hp ht
  refine ⟨_,filter_subset _ _,mass,fun y=>(cube (jet Y f y).v)⁻¹,
    fun y=>γ/(cube (jet Y g y).v),?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hx
    exact inv_ne_zero (cube_ne (h.left.bend i (mem_filter.mp hi).1))
  intro i hi
  obtain ⟨hit,eq⟩:=mem_filter.mp hi
  exact tangent_pair (h.recd.vx i hit) (h.recd.vz i hit) (h.left.bend i hit) (h.left.trans i hit)
    (h.right.bend i hit) (h.right.trans i hit) eq
end
end CapChordDual101
#print axioms CapChordDual101.many
#print axioms CapChordDual101.unit_factor
#print axioms CapChordDual101.signs
