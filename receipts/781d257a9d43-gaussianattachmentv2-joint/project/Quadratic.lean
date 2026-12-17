import Std
set_option autoImplicit false

namespace Quadratic
universe u v w

class Group (A : Type u) extends Mul A, One A where
  assoc : ∀ a b c : A, (a*b)*c = a*(b*c)
  left : ∀ a : A, 1*a = a
  right : ∀ a : A, a*1 = a
  inv : A → A
  cancel : ∀ a : A, inv a * a = 1

open Group
variable {H : Type u} {B : Type v} [Group H] [Group B]

def Central (x : B) : Prop := ∀ y, x*y = y*x

structure Action (H : Type u) [Group H] where
  s : H → H
  sq : ∀ h, s (s h) = h
  unit : s 1 = 1
  mul : ∀ h g, s (h*g) = s h * s g

structure Rep (H : Type u) (B : Type v) [Group H] [Group B] where
  r : H → B
  unit : r 1 = 1
  mul : ∀ h g, r (h*g) = r h * r g

def product (a : Action H) (x y : H × Bool) : H × Bool :=
  (x.1 * (if x.2 then a.s y.1 else y.1), x.2 ^^ y.2)

theorem product_assoc (a : Action H) (x y z : H × Bool) :
    product a (product a x y) z = product a x (product a y z) := by
  obtain ⟨h,i⟩ := x
  obtain ⟨g,j⟩ := y
  obtain ⟨t,k⟩ := z
  cases i <;> cases j <;> cases k <;> simp [product, assoc, a.mul, a.sq]

theorem product_unit (a : Action H) (x : H × Bool) :
    product a (1,false) x = x ∧ product a x (1,false) = x := by
  obtain ⟨h,i⟩ := x
  cases i <;> simp [product, left, right, a.unit]

theorem product_inv (a : Action H) (x : H × Bool) :
    ∃ y, product a y x = (1,false) := by
  obtain ⟨h,i⟩ := x
  cases i
  · exact ⟨(inv h, false),by simp [product, cancel]⟩
  · exact ⟨(inv (a.s h), true),by simp [product, cancel]⟩

def Intertwines (a : Action H) (r : Rep H B) (t : B) : Prop :=
  ∀ h, t * r.r h = r.r (a.s h) * t

theorem normalize (a : Action H) (r : Rep H B) (t : B) (ht : Intertwines a r t)
    (schur : ∀ z, (∀ h, z*r.r h = r.r h*z) → Central z)
    (roots : ∀ z : B, Central z → ∃ d : B, Central d ∧ d*d*z=1) :
    ∃ c : B, c*c=1 ∧ Intertwines a r c := by
  have hc : Central (t*t) := by
    apply schur
    intro h
    rw [assoc, ht h, ← assoc, ht (a.s h), a.sq, assoc]
  obtain ⟨d,hd,he⟩ := roots _ hc
  refine ⟨d*t,?_,?_⟩
  · rw [assoc, ← assoc t d t, ← hd t, assoc d t t, ← assoc, he]
  · intro h
    rw [assoc, ht h, ← assoc, hd (r.r (a.s h)), assoc]

def lift (r : Rep H B) (c : B) (x : H × Bool) :=
  if x.2 then r.r x.1 * c else r.r x.1

theorem lift_mul (a : Action H) (r : Rep H B) (c : B) (hc : c*c=1)
    (ht : Intertwines a r c) (x y : H × Bool) :
    lift r c (product a x y) = lift r c x * lift r c y := by
  obtain ⟨h,i⟩ := x
  obtain ⟨g,j⟩ := y
  cases i <;> cases j <;> simp [lift, product, r.mul, assoc]
  · rw [ht]
  · rw [← assoc c, ht, assoc (r.r (a.s g)), hc, right]

theorem fixed_extension (a : Action H) (r : Rep H B) (t : B) (ht : Intertwines a r t)
    (schur : ∀ z, (∀ h, z*r.r h = r.r h*z) → Central z)
    (roots : ∀ z : B, Central z → ∃ d : B, Central d ∧ d*d*z=1) :
    ∃ f : H × Bool → B, (∀ h, f (h,false)=r.r h) ∧ f (1,false)=1 ∧
      ∀ x y, f (product a x y) = f x * f y := by
  obtain ⟨c,hc,e⟩ := normalize a r t ht schur roots
  exact ⟨lift r c, fun _ => rfl, r.unit, lift_mul a r c hc e⟩

section Pair
variable {V : Type w}
def pair (a : Action H) (r : Rep H B) (act : B → V → V) (x : H × Bool) (v : V × V) :=
  let w := if x.2 then v.swap else v
  (act (r.r x.1) w.1, act (r.r (a.s x.1)) w.2)

theorem pair_restrict (a : Action H) (r : Rep H B) (act : B → V → V) (h : H) (v : V × V) :
    pair a r act (h,false) v = (act (r.r h) v.1, act (r.r (a.s h)) v.2) := rfl

theorem pair_unit (a : Action H) (r : Rep H B) (act : B → V → V)
    (hu : ∀ v, act 1 v = v) (v : V × V) :
    pair a r act (1,false) v = v := by
  simp [pair, r.unit, a.unit, hu]

theorem pair_mul (a : Action H) (r : Rep H B) (act : B → V → V)
    (hm : ∀ b c v, act (b*c) v = act b (act c v)) (x y : H × Bool) (v : V × V) :
    pair a r act (product a x y) v = pair a r act x (pair a r act y v) := by
  obtain ⟨h,i⟩ := x
  obtain ⟨g,j⟩ := y
  cases i <;> cases j <;> simp [product, pair, a.mul, a.sq, r.mul, hm]
end Pair

section Coefficients
variable {F : Type u} [Add F] [Mul F]
def Fr (x : F) := x*x

theorem split [Zero F] (x y a : F) (cancel2 : ∀ r s : F, r+s=0 → r=s)
    (sum : x+y=0) (prod : x*y=a) : Fr x = a ∧ Fr y = a := by
  have e := cancel2 _ _ sum
  subst y
  exact ⟨prod,prod⟩

def sym (x y z : F) : F × F × F := (x+y+z,x*y+x*z+y*z,x*y*z)
def sqCoeffs (u : F × F × F) := (Fr u.1,Fr u.2.1,Fr u.2.2)

theorem sym_fr (x y z : F) (ha : ∀ a b : F, Fr (a+b)=Fr a+Fr b)
    (hm : ∀ a b : F, Fr (a*b)=Fr a*Fr b) :
    sym (Fr x) (Fr y) (Fr z) = sqCoeffs (sym x y z) := by
  simp only [sym, sqCoeffs, ha, hm]

theorem inert (x y z a b c : F) (ha : ∀ r s : F, Fr (r+s)=Fr r+Fr s)
    (hm : ∀ r s : F, Fr (r*s)=Fr r*Fr s) (hi : ∀ r s : F, Fr r=Fr s → r=s)
    (up : sym (Fr x) (Fr y) (Fr z) = (Fr a,Fr b,Fr c)) :
    sym x y z = (a,b,c) := by
  rw [sym_fr x y z ha hm] at up
  simp only [sym, sqCoeffs, Prod.mk.injEq] at up ⊢
  exact ⟨hi _ _ up.1,hi _ _ up.2.1,hi _ _ up.2.2⟩
end Coefficients
end Quadratic
