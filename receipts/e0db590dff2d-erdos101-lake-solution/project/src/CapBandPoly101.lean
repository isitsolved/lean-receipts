import CapProbe101
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Funext

namespace CapBandPoly101
open MvPolynomial CapProbe101 CapGapRadii101
noncomputable section
open Classical Finset
set_option autoImplicit false
set_option maxHeartbeats 1600000

abbrev Poly := MvPolynomial Bool ℂ
def atXY {K:Type} (x y:K) : Bool→K:=fun b=>if b then y else x
def ev (p:Poly) (x y:ℂ) := MvPolynomial.eval (atXY x y) p
variable {d:ℕ} {p:Poly} {x y:ℂ} {U V:Band}

theorem powers (hd:p.totalDegree≤d) {s:Bool→₀ℕ} (hs:s∈p.support) :
    s true + s false ≤ d := by
  have hh := (le_totalDegree hs).trans hd
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_bool] at hh

def mon (i j:Idx d) : Bool→₀ℕ := Finsupp.equivFunOnFinite.symm (atXY i.val j.val)
def table (d:ℕ) (p:Poly) : Coeff d:=fun i j=>coeff (mon i j) p

theorem represent (hd:p.totalDegree≤d) (x y:ℂ) :
    ev p x y=CapProbeWeight101.val (table d p) x y := by
  let idx:=fun a:Idx d×Idx d=>mon a.2 a.1
  let S:=univ.image idx
  have incl:p.support⊆S:=by
    intro s hs
    have h:=powers hd hs
    exact mem_image.mpr ⟨(⟨s true,by omega⟩,⟨s false,by omega⟩),mem_univ _,
      Finsupp.ext (by intro i;cases i<;>rfl)⟩
  have inj:Set.InjOn idx (↑(univ:Finset (Idx d×Idx d))):=by
    intro a _ b _ eq
    exact Prod.ext (Fin.ext (congrArg (fun f:Bool→₀ℕ=>f true) eq))
      (Fin.ext (congrArg (fun f:Bool→₀ℕ=>f false) eq))
  have hp:p=∑s∈S,monomial s (coeff s p):=p.as_sum.trans
    (sum_subset incl (fun _ _ hi=>by simp [notMem_support_iff.mp hi]))
  unfold ev
  conv_lhs => rw [hp]
  rw [map_sum,show S=univ.image idx by rfl,sum_image inj,Fintype.sum_prod_type]
  unfold CapProbeWeight101.val
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  rw [eval_monomial,Finsupp.prod_fintype _ _ (by simp),Fintype.prod_bool]
  change coeff (mon i j) p*(y^j.val*x^i.val)=coeff (mon i j) p*x^i.val*y^j.val
  ring
def sub (A B p:Poly) : Poly := eval₂Hom C (atXY A B) p

theorem substituted (A B p:Poly) (x y:ℂ) :
    ev (sub A B p) x y=ev p (ev A x y) (ev B x y):=by
  induction p using MvPolynomial.induction_on with
  | C a => simp [ev,sub]
  | add a b h k => simp only [ev,sub,map_add] at *;rw [h,k]
  | mul_X p i h =>
    simp only [ev,sub,map_mul,eval₂Hom_X',eval_X] at *
    rw [h]
    cases i <;> simp [atXY]

theorem bounded (hd:p.totalDegree≤d) (A B:Poly) (ha:A.totalDegree≤1)
    (hb:B.totalDegree≤1) : (sub A B p).totalDegree ≤d := by
  unfold sub
  conv_lhs => rw [p.as_sum,map_sum]
  apply totalDegree_finsetSum_le
  intro s hs
  rw [eval₂Hom_monomial,Finsupp.prod_fintype _ _ (by simp),Fintype.prod_bool]
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,zero_add]
  apply (totalDegree_mul _ _).trans
  apply (Nat.add_le_add (totalDegree_pow _ _) (totalDegree_pow _ _)).trans
  exact (Nat.add_le_add (by simpa [atXY] using Nat.mul_le_mul_left (s true) hb)
    (by simpa [atXY] using Nat.mul_le_mul_left (s false) ha)).trans (powers hd hs)

theorem trigger (hd:p.totalDegree≤d)
    (hu:U.core x) (hv:V.core y) (hz:ev p x y=0) :
    Strike d (ev p) U V ∨ Strike d (fun y x=>ev p x y) V U := by
  let a:Poly:=C U.c+X false
  let b:Poly:=C V.c+X true
  have ha:a.totalDegree≤1:=(totalDegree_add _ _).trans (by simp)
  have hb:b.totalDegree≤1:=(totalDegree_add _ _).trans (by simp)
  apply CapProbe101.hit (c:=table d (sub a b p)) _ hu hv hz
  intro z t
  rw [←represent (bounded hd a b ha hb),substituted]
  simp [ev,a,b,atXY]
def Roots (d:ℕ) (P:ℂ→ℂ→ℂ) : Prop :=
  ∀x,(∃y,P x y≠0) → ∃S:Finset ℂ,S.card≤d ∧ ∀y,P x y=0 → y∈S

theorem roots {P:ℂ→ℂ→ℂ} {c:Coeff d} (h:∀x y,P x y=CapProbeWeight101.val c x y) :
    Roots d P := by
  intro x nz
  let q:=CapProbeWeight101.slice c x
  have eq (y):q.eval y=P x y:=(CapProbeWeight101.eval c x y).trans (h x y).symm
  obtain ⟨y,hy⟩:=nz
  have qn:q≠0:=fun hz=>hy (by rw [←eq,hz,Polynomial.eval_zero])
  exact ⟨q.roots.toFinset,(Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans (CapProbeWeight101.degree _)),
    fun t ht=>Multiset.mem_toFinset.mpr ((Polynomial.mem_roots qn).mpr ((eq t).trans ht))⟩

theorem both (hd:p.totalDegree≤d) : Roots d (ev p) ∧ Roots d (fun y x=>ev p x y):=
  ⟨roots (represent hd),roots (c:=CapProbeWeight101.flip (table d p))
    (fun y x=>(represent hd x y).trans (CapProbeWeight101.swapped _ _ _).symm)⟩

theorem witness (hn:p≠0) : ∃x y,ev p x y≠0:=by
  by_contra! h
  apply hn
  apply MvPolynomial.funext
  intro z
  have e:atXY (z false) (z true)=z:=by funext j;cases j<;>rfl
  simpa only [ev,e,map_zero] using h (z false) (z true)
end
end CapBandPoly101
#print axioms CapBandPoly101.represent
#print axioms CapBandPoly101.bounded
#print axioms CapBandPoly101.trigger
#print axioms CapBandPoly101.both
#print axioms CapBandPoly101.witness
