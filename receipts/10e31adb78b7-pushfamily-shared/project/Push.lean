import Std

namespace Push
set_option autoImplicit false

class Grp (P : Type) extends Mul P, One P, Inv P where
  assoc : ∀ a b c : P, (a*b)*c=a*(b*c)
  unitL : ∀ a : P, 1*a=a
  unitR : ∀ a : P, a*1=a
  invL : ∀ a : P, a⁻¹*a=1
  invR : ∀ a : P, a*a⁻¹=1

variable {P X L : Type} [Grp P] [Grp L]

structure Normal (N : P → Prop) : Prop where
  one : N 1
  mul : ∀ {p q : P}, N p → N q → N (p*q)
  inv : ∀ {p : P}, N p → N p⁻¹
  conj : ∀ g : P, ∀ {p : P}, N p → N (g*p*g⁻¹)

structure Action (P X : Type) [Grp P] where
  act : P → X → X
  unit : ∀ y, act 1 y=y
  comp : ∀ g h y, act (g*h) y=act g (act h y)

variable (A : Action P X) (N : P → Prop) (x : X)

def Orbit (y : X) := ∃ n, N n ∧ A.act n x=y

theorem undo (g : P) (y : X) : A.act g⁻¹ (A.act g y)=y := by
  rw [← A.comp, Grp.invL, A.unit]

theorem orbitStep (hN : Normal N) (g : P) (gx : Orbit A N x (A.act g x)) (y : X) :
    Orbit A N x (A.act g y) ↔ Orbit A N x y := by
  obtain ⟨m,hm,em⟩ := gx
  constructor
  · rintro ⟨n,hn,en⟩
    refine ⟨g⁻¹*(n*m⁻¹)*g, ?_, ?_⟩
    · have h := hN.conj g⁻¹ (hN.mul hn (hN.inv hm))
      have e : (g⁻¹)⁻¹=g := by
        calc
          (g⁻¹)⁻¹ = (g⁻¹)⁻¹ * (g⁻¹*g) := by rw [Grp.invL, Grp.unitR]
          _ = g := by rw [← Grp.assoc, Grp.invL, Grp.unitL]
      rwa [e] at h
    · rw [A.comp, ← em, A.comp, A.comp, undo, en, undo]
  · rintro ⟨n,hn,rfl⟩
    refine ⟨(g*n*g⁻¹)*m, hN.mul (hN.conj g hn) hm, ?_⟩
    rw [A.comp, em, A.comp, undo, A.comp]

-- Positive steps suffice. The enumeration seed need not equal x.
inductive Visit (T : Fin 6 → P) (seed : X) : X → Prop where
  | start : Visit T seed seed
  | step {y} : Visit T seed y → ∀ i, Visit T seed (A.act (T i) y)

theorem orbitAll (hN : Normal N) (T : Fin 6 → P) (seed : X)
    (all : ∀ y, Visit A T seed y)
    (localStep : ∀ i, Orbit A N x (A.act (T i) x)) :
    ∀ y, Orbit A N x y := by
  have visit : ∀ y, Visit A T seed y → (Orbit A N x y ↔ Orbit A N x seed) := by
    intro y hy
    induction hy with
    | start => exact Iff.rfl
    | step _ i ih => exact (orbitStep A N x hN (T i) (localStep i) _).trans ih
  have atSeed := (visit x (all x)).mp ⟨1,hN.one,A.unit x⟩
  exact fun y => (visit y (all y)).mpr atSeed

theorem transitive (hN : Normal N) (T : Fin 6 → P) (seed : X)
    (all : ∀ y, Visit A T seed y)
    (localStep : ∀ i, Orbit A N x (A.act (T i) x)) :
    ∀ y z : X, ∃ n : P, N n ∧ A.act n y=z := by
  intro y z
  have allN := orbitAll A N x hN T seed all localStep
  obtain ⟨m,hm,em⟩ := allN y
  obtain ⟨n,hn,en⟩ := allN z
  exact ⟨n*m⁻¹,hN.mul hn (hN.inv hm),by rw [A.comp, ← em, undo, en]⟩

theorem six (hN : Normal N) (T : Fin 6 → P) (seed : X)
    (all : ∀ y, Visit A T seed y)
    (first : ∀ i : Fin 6, i.val < 4 → A.act (T i) x=x)
    (delta : P) (fix : A.act delta x=x)
    (fifth : N (T 4*delta⁻¹)) (sixth : N (T 5)) :
    ∀ y z : X, ∃ n : P, N n ∧ A.act n y=z := by
  apply transitive A N x hN T seed all
  intro i
  have cases : i.val < 4 ∨ i=4 ∨ i=5 := by omega
  rcases cases with h|rfl|rfl
  · exact ⟨1,hN.one,(A.unit x).trans (first i h).symm⟩
  · have invFix := undo A delta x
    rw [fix] at invFix
    exact ⟨_,fifth,by rw [A.comp, invFix]⟩
  · exact ⟨_,sixth,rfl⟩

def Simple (L : Type) [Grp L] : Prop :=
  ∀ M : L → Prop, Normal M → (∃ l, M l ∧ l ≠ 1) → ∀ l, M l

-- Only values of rho on the stabilizer are used.
theorem stabilizerImage (hN : Normal N) (rho : P → L)
    (hom : ∀ g h : P, A.act g x=x → A.act h x=x → rho (g*h)=rho g*rho h)
    (onto : ∀ l : L, ∃ g : P, A.act g x=x ∧ rho g=l)
    (simple : Simple L)
    (nontrivial : ∃ n : P, N n ∧ A.act n x=x ∧ rho n ≠ 1) :
    ∀ l : L, ∃ n : P, N n ∧ A.act n x=x ∧ rho n=l := by
  have invFix (g : P) (fg : A.act g x=x) : A.act g⁻¹ x=x := by
    have := undo A g x
    rwa [fg] at this
  have mulFix (g h : P) (fg : A.act g x=x) (fh : A.act h x=x) :
      A.act (g*h) x=x := by rw [A.comp,fh,fg]
  have one : rho 1=1 := by
    have r := hom 1 1 (A.unit x) (A.unit x)
    rw [Grp.unitL] at r
    calc
      rho 1 = ((rho 1)⁻¹*rho 1)*rho 1 := by rw [Grp.invL, Grp.unitL]
      _ = 1 := by rw [Grp.assoc, ← r, Grp.invL]
  have inv (g : P) (fg : A.act g x=x) : rho g⁻¹=(rho g)⁻¹ := by
    have r := hom g⁻¹ g (invFix g fg) fg
    rw [Grp.invL,one] at r
    calc
      rho g⁻¹ = rho g⁻¹*(rho g*(rho g)⁻¹) := by rw [Grp.invR,Grp.unitR]
      _ = (rho g)⁻¹ := by rw [← Grp.assoc, ← r, Grp.unitL]
  let M := fun l : L => ∃ n : P, N n ∧ A.act n x=x ∧ rho n=l
  have hM : Normal M := by
    constructor
    · exact ⟨1,hN.one,A.unit x,one⟩
    · rintro _ _ ⟨n,hn,fn,rfl⟩ ⟨m,hm,fm,rfl⟩
      exact ⟨n*m,hN.mul hn hm,mulFix n m fn fm,hom n m fn fm⟩
    · rintro _ ⟨n,hn,fn,rfl⟩
      exact ⟨n⁻¹,hN.inv hn,invFix n fn,inv n fn⟩
    · rintro l _ ⟨n,hn,fn,rfl⟩
      obtain ⟨g,fg,eg⟩ := onto l
      refine ⟨g*n*g⁻¹,hN.conj g hn,mulFix _ _ (mulFix g n fg fn) (invFix g fg),?_⟩
      rw [hom _ _ (mulFix g n fg fn) (invFix g fg),hom g n fg fn,inv g fg,eg]
  obtain ⟨n,hn,fn,ne⟩ := nontrivial
  exact simple M hM ⟨rho n,⟨n,hn,fn,rfl⟩,ne⟩

#print axioms orbitStep
#print axioms transitive
#print axioms stabilizerImage
#print axioms six
#print axioms undo
#print axioms orbitAll
end Push
