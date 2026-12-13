import CapChordData101
import CapChordFlatJets101

namespace CapChordSmooth101
open CapBandPoly101 CapChordImplicit101 CapChordData101 CapChordFlatJets101 MvPolynomial
noncomputable section
open Classical
set_option autoImplicit false
set_option maxHeartbeats 1100000
variable {D d:ℕ} {f:Poly} {P:Poly} {S:Finset ℂ} {Y:ℂ→ℂ}

theorem lower (hd:f.totalDegree≤D) (j:Bool) :
    (pderiv j f).totalDegree≤D-1 := by
  conv_lhs => rw [f.as_sum,map_sum]
  apply totalDegree_finsetSum_le
  intro s hs
  rw [pderiv_monomial]
  by_cases h:s j=0
  · simp [h]
  apply (totalDegree_monomial_le _ _).trans
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Fintype.sum_bool]
  have := powers hd hs
  cases j <;> simp <;> omega

theorem pointwise (f:Poly) (A B:Polynomial ℂ) :
    let q := eval₂Hom Polynomial.C (atXY A B) f
    ∀ t, q.eval t=ev f (A.eval t) (B.eval t) := by
  dsimp only
  intro t
  induction f using MvPolynomial.induction_on with
  | C a => simp [ev]
  | add p q h k => simp only [ev,map_add,Polynomial.eval_add] at *;rw [h,k]
  | mul_X p i h =>
    simp only [ev,map_mul,Polynomial.eval_mul,eval₂Hom_X',eval_X] at *
    rw [h]
    cases i <;> rfl


def vert (x:ℂ) : Poly→+*Polynomial ℂ:=
  eval₂Hom Polynomial.C (atXY (Polynomial.C x) Polynomial.X)

theorem derived (x:ℂ) (f:Poly) :
    Polynomial.derivative (vert x f)=vert x (pderiv true f):=by
  induction f using MvPolynomial.induction_on with
  | C a=>simp [vert]
  | add a b h k=>rw [map_add,map_add,map_add,map_add,h,k]
  | mul_X a j h=>
    rw [map_mul,pderiv_mul,Polynomial.derivative_mul,h,map_add,map_mul,map_mul]
    have same':Polynomial.derivative (vert x (X j))=vert x (pderiv true (X j)):=by
      cases j <;> simp [vert,atXY,pderiv_X]
    rw [same']

theorem flat (h:pderiv true f=0) (x a b:ℂ) : ev f x a=ev f x b:=by
  have der:Polynomial.derivative (vert x f)=0:=by rw [derived,h,map_zero]
  have z:=Polynomial.eq_C_of_derivative_eq_zero der
  have h₀ (y:ℂ) : (vert x f).eval y=ev f x y:=by
    unfold vert
    rw [pointwise,Polynomial.eval_C,Polynomial.eval_X]
  rw [←h₀,←h₀,z,Polynomial.eval_C,Polynomial.eval_C]

def jet (Y:ℂ→ℂ) (p:Poly) (x:ℂ) : Jet ℂ :=
  let f:=fun q=>ev q x (Y x)
  let a:=pderiv false p
  let b:=pderiv true p
  let u:= -f a/f b
  let r:=f (pderiv false a)+f (pderiv true a)*u+
    (f (pderiv false b)+f (pderiv true b)*u)*u
  ⟨x,Y x,u,-r/f b⟩

theorem regular {x:ℂ} (zero:ev P x (Y x)=0) (ne:ev (pderiv true P) x (Y x)≠0) :
    Regular P (jet Y P x) := by
  refine ⟨zero,ne,?_,?_⟩ <;> simp only [jet,mul_div_cancel₀ _ ne,add_neg_cancel]

theorem slices (nz:P≠0) (hp:P.totalDegree≤d) :
    ∃x y:ℂ,x≠y ∧ (∃s:Finset ℂ,s.card≤d ∧ ∀t,ev P x t=0 → t∈s)
      ∧ (∃s:Finset ℂ,s.card≤d ∧ ∀t,ev P y t=0 → t∈s) := by
  have e : ∃x y:ℂ,ev P x y≠0 := witness nz
  obtain ⟨x,t,ht⟩ := e
  obtain ⟨S,_,h⟩:=(both hp).2 t ⟨x,ht⟩
  obtain ⟨y,hy⟩:=Infinite.exists_notMem_finset (insert x S)
  have hxy:x≠y:=fun e=>hy (Finset.mem_insert.mpr (Or.inl e.symm))
  have nzy:ev P y t≠0:=fun e=>hy (Finset.mem_insert.mpr (Or.inr (h y e)))
  exact ⟨x,y,hxy,(both hp).1 x ⟨t,ht⟩,(both hp).1 y ⟨t,nzy⟩⟩

theorem straight (nz:P≠0) (hp:P.totalDegree≤d) (thin:Thin D Y S) :
    ∃T:Finset ℂ,T.card≤d*d*D ∧ ∀t∈S,Straight P (jet Y P t)→t∈T := by
  obtain ⟨x,y,ne,⟨X,hx,xt⟩,⟨Z,hz,zt⟩⟩:=slices nz hp
  let m:=fun a:ℂ × ℂ=>(a.1-a.2)/(x-y)
  let c:=fun a:ℂ × ℂ=>a.1-m a*x
  let hits:=fun a=>line Y S (m a) (c a)
  refine ⟨(X×ˢZ).biUnion hits,?_,?_⟩
  · apply Finset.card_biUnion_le.trans
    calc
      _ ≤ ∑ _∈X×ˢZ,D := Finset.sum_le_sum fun _ _=>thin _ _
      _ = X.card*Z.card*D := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul hx hz)
  intro t ht hs
  let u:=(jet Y P t).u
  let b:=Y t-u*t
  let a:ℂ × ℂ:=(u*x+b,u*y+b)
  refine Finset.mem_biUnion.mpr ⟨a,Finset.mem_product.mpr ⟨xt _ (hs x),zt _ (hs y)⟩,?_⟩
  have hm : m a=u := by
    dsimp only [m,a]
    rw [div_eq_iff (sub_ne_zero.mpr ne)];ring
  apply Finset.mem_filter.mpr
  refine ⟨ht,?_⟩
  unfold c
  rw [hm]
  change Y t=u*t+(u*x+b-u*x)
  unfold b
  ring
theorem bad_ordinates (D d:ℕ) : ∃M:ℕ,∀{P:Poly} {Y:ℂ→ℂ} {S:Finset ℂ},
    P≠0 → P.totalDegree≤d → Thin D Y S →
    ∃T:Finset ℂ,T.card≤M ∧ ∀x∈S,Regular P (jet Y P x)→(jet Y P x).v=0→x∈T := by
  obtain ⟨n,hn⟩:=critical d
  refine ⟨n+d*d*D,?_⟩
  intro P Y S nz degree thin
  obtain ⟨U,hu,f⟩:=hn ⟨P,degree⟩
  obtain ⟨V,hv,g⟩:=straight nz degree thin
  refine ⟨U∪V,(Finset.card_union_le _ _).trans (Nat.add_le_add hu hv),?_⟩
  intro x hx hr hz
  apply Finset.mem_union.mpr
  by_cases he:Straight P (jet Y P x)
  · exact .inr (g _ hx he)
  exact .inl (f ⟨P,jet Y P x,degree,hr,hz,he⟩ rfl)
end
end CapChordSmooth101
#print axioms CapChordSmooth101.flat
#print axioms CapChordSmooth101.regular
#print axioms CapChordSmooth101.slices
#print axioms CapChordSmooth101.straight
#print axioms CapChordSmooth101.bad_ordinates
