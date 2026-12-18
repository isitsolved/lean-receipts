import Std

namespace Sphere3
open Lean.Grind
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K : Type} [Field K]

private theorem cancel (a b : K) (ha : a ≠ 0) (e : a*b=0) : b=0 := by
  have inv := Field.mul_inv_cancel (a:=a) ha
  grind

theorem companion (a b c D x : K) (ha : a ≠ 0) (h : a*b*c=2*D)
    (hx : D=-(a^2*x)) : 2*a*x=-(b*c) := by
  have eq : 2*a*x+b*c=0 := by
    apply cancel a _ ha
    grind
  grind

private theorem pair (a b c x y : K) (ha : a ≠ 0) (hb : b ≠ 0)
    (hx : a*x=-(b*c)) (hy : b*y=-(a*c)) : x*y=c^2 := by
  have e : x*y-c^2=0 := by
    apply cancel b _ hb
    apply cancel a _ ha
    have eq : (a*x)*(b*y)= (-(b*c))*(-(a*c)) := by rw [hx,hy]
    grind
  grind

-- Here a,b,c denote the displacements u_i divided by two.
theorem quartic (a b c x y z : K) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (sum : a+b+c=0) (hx : a*x=-(b*c)) (hy : b*y=-(a*c)) (hz : c*z=-(a*b)) :
    (y*z+x*z-x*y)^2 = 4*x*y*z^2 := by
  have e₁ := pair b c a y z hb hc (by grind) (by grind)
  have e₂ := pair a c b x z ha hc (by grind) (by grind)
  have e₃ := pair a b c x y ha hb hx hy
  rw [show 4*x*y*z^2=4*(x*z)*(y*z) by grind, e₁, e₂, e₃, show c=-(a+b) by grind]
  grind

-- The residue field has characteristic two.
variable [IsCharP K 2]

theorem critical (x y z r : K)
    (hs : (x-r)+(y-r)+(z-r)=0) (hxy : (x-r)*(y-r)=0)
    (hxz : (x-r)*(z-r)=0) (hyz : (y-r)*(z-r)=0) :
    x=r ∧ y=r ∧ z=r := by
  have h : x=r := by
    apply Classical.byContradiction
    intro hn
    have hne : x-r ≠ 0 := by grind
    have := cancel _ _ hne hxy
    have := cancel _ _ hne hxz
    grind
  have k : y=r := by
    apply Classical.byContradiction
    intro hn
    have := cancel _ _ (by grind : y-r ≠ 0) hyz
    grind
  grind

def Covered (p : Fin 6 → K) :=
  ∀ i, ∃ j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ p i=p j ∧ p i=p k

omit [IsCharP K 2] in
theorem otherClass (p : Fin 6 → K) (cover : Covered p)
    (h₀ : p 0=0) (h₁ : p 1=0) (h₂ : p 2=0) (diff : ∃ i, p i ≠ 0) :
    p 3 ≠ 0 ∧ p 4=p 3 ∧ p 5=p 3 := by
  obtain ⟨i,hi⟩ := diff
  obtain ⟨j,k,ij,ik,jk,ej,ek⟩ := cover i
  have big : ∀ l : Fin 6, p l ≠ 0 → 3 ≤ l.val := by
    intro l hl
    apply Classical.byContradiction
    intro h
    have : l=0 ∨ l=1 ∨ l=2 := by omega
    grind
  have bi := big i hi
  have bj := big j (by grind)
  have bk := big k (by grind)
  have eq : ∀ l : Fin 6, 3 ≤ l.val → p l=p i := by
    intro l hl
    have : l=i ∨ l=j ∨ l=k := by omega
    grind
  rw [eq 3 (by decide), eq 4 (by decide), eq 5 (by decide)]
  exact ⟨hi,rfl,rfl⟩

theorem impossible (p : Fin 6 → K) (cover : Covered p)
    (h₀ : p 0=0) (h₁ : p 1=0) (h₂ : p 2=0) (diff : ∃ i, p i ≠ 0)
    (hq : (p 4*p 5+p 3*p 5-p 3*p 4)^2 = 4*p 3*p 4*(p 5)^2) : False := by
  obtain ⟨hn,e,f⟩ := otherClass p cover h₀ h₁ h₂ diff
  rw [e,f] at hq
  have h : p 3*(p 3*(p 3*p 3))=0 := by grind
  exact hn (cancel _ _ hn (cancel _ _ hn (cancel _ _ hn h)))

def Triple (x y z r : K) :=
  (x-r)+(y-r)+(z-r)=0 ∧ (x-r)*(y-r)=0 ∧ (x-r)*(z-r)=0 ∧ (y-r)*(z-r)=0

-- No invariance of the residue map under the Galois action is assumed.
theorem obstruction (p : Fin 6 → K) (r : K)
    (base : Triple (p 0) (p 1) (p 2) r)
    (orbit : ∀ i, ∃ j k s, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ Triple (p i) (p j) (p k) s)
    (diff : ∃ i j, p i ≠ p j)
    (hq : ((p 4-r)*(p 5-r)+(p 3-r)*(p 5-r)-(p 3-r)*(p 4-r))^2 =
      4*(p 3-r)*(p 4-r)*(p 5-r)^2) : False := by
  obtain ⟨e,f,g,h⟩ := base
  obtain ⟨h₀,h₁,h₂⟩ := critical _ _ _ _ e f g h
  refine impossible (fun i => p i-r) ?_ (by grind) (by grind) (by grind) ?_ hq
  · intro i
    obtain ⟨j,k,s,ij,ik,jk,es,fs,gs,hs⟩ := orbit i
    obtain ⟨ei,ej,ek⟩ := critical _ _ _ _ es fs gs hs
    exact ⟨j,k,ij,ik,jk,by grind,by grind⟩
  · obtain ⟨i,j,hij⟩ := diff
    by_cases hi : p i=r
    · exact ⟨j,by grind⟩
    · exact ⟨i,by grind⟩

#print axioms obstruction
#print axioms companion
#print axioms quartic
#print axioms critical
#print axioms otherClass
#print axioms impossible
end Sphere3
