import CapArc101
import CapGridPoly101
import CapFlatJets101

namespace CapSmooth101
open CapImplicit101 CapArc101 CapGridPoly101 CapFlatJets101 MvPolynomial
noncomputable section
open Classical
set_option autoImplicit false
set_option maxHeartbeats 1100000
variable {d:ℕ} {P:Poly} {S:Finset ℝ} {Y:ℝ→ℝ}

def jet (Y:ℝ→ℝ) (p:Poly) (x:ℝ) : Jet ℝ :=
  let f:=fun q=>ev q x (Y x)
  let a:=pderiv false p
  let b:=pderiv true p
  let u:= -f a/f b
  let r:=f (pderiv false a)+f (pderiv true a)*u+
    (f (pderiv false b)+f (pderiv true b)*u)*u
  ⟨x,Y x,u,-r/f b⟩

theorem regular {x:ℝ} (zero:ev P x (Y x)=0) (ne:ev (pderiv true P) x (Y x)≠0) :
    Regular P (jet Y P x) := by
  refine ⟨zero,ne,?_,?_⟩ <;> simp only [jet,mul_div_cancel₀ _ ne,add_neg_cancel]

theorem slices (nz:P≠0) (hp:P.totalDegree≤d) :
    ∃x y:ℝ,x≠y ∧ (∃s:Finset ℝ,s.card≤d ∧ ∀t,ev P x t=0 → t∈s)
      ∧ (∃s:Finset ℝ,s.card≤d ∧ ∀t,ev P y t=0 → t∈s) := by
  have e : ∃x y:ℝ,ev P x y≠0 := by_contra (fun h=>nz (vanish (by simpa using h)))
  obtain ⟨x,t,ht⟩ := e
  obtain ⟨S,_,h⟩:=zeroes (horizontal hp t) ⟨x,ht⟩
  obtain ⟨y,hy⟩:=Infinite.exists_notMem_finset (insert x S)
  have hxy:x≠y:=fun e=>hy (Finset.mem_insert.mpr (Or.inl e.symm))
  have nzy:ev P y t≠0:=fun e=>hy (Finset.mem_insert.mpr (Or.inr (h y e)))
  exact ⟨x,y,hxy,zeroes (vertical hp x) ⟨t,ht⟩,zeroes (vertical hp y) ⟨t,nzy⟩⟩

theorem straight (nz:P≠0) (hp:P.totalDegree≤d) (thin:Thin Y S) :
    ∃T:Finset ℝ,T.card≤d*d*4 ∧ ∀t∈S,Straight P (jet Y P t)→t∈T := by
  obtain ⟨x,y,ne,⟨X,hx,xt⟩,⟨Z,hz,zt⟩⟩:=slices nz hp
  let m:=fun a:ℝ×ℝ=>(a.1-a.2)/(x-y)
  let c:=fun a:ℝ×ℝ=>a.1-m a*x
  let hits:=fun a=>line Y S (m a) (c a)
  refine ⟨(X×ˢZ).biUnion hits,?_,?_⟩
  · apply Finset.card_biUnion_le.trans
    calc
      _ ≤ ∑ _∈X×ˢZ,4 := Finset.sum_le_sum fun _ _=>thin _ _
      _ = X.card*Z.card*4 := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul hx hz)
  intro t ht hs
  let u:=(jet Y P t).u
  let b:=Y t-u*t
  let a:ℝ×ℝ:=(u*x+b,u*y+b)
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
theorem bad_ordinates (d:ℕ) : ∃M:ℕ,∀{P:Poly} {Y:ℝ→ℝ} {S:Finset ℝ},
    P≠0 → P.totalDegree≤d → Thin Y S →
    ∃T:Finset ℝ,T.card≤M ∧ ∀x∈S,Regular P (jet Y P x)→(jet Y P x).v=0→x∈T := by
  obtain ⟨n,hn⟩:=critical d
  refine ⟨n+d*d*4,?_⟩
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
end CapSmooth101
#print axioms CapSmooth101.regular
#print axioms CapSmooth101.slices
#print axioms CapSmooth101.straight
#print axioms CapSmooth101.bad_ordinates
