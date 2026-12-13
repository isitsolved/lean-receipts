import CapResidue101

/-!
# The residue field of one discrete place, in core Lean

The class uses only exact reductions of integral inputs. A totalized
reduction is allowed for convenience, but every arithmetic compatibility
lemma states the relevant integrality conditions.
-/

namespace CapReduction101
open Lean.Grind CapVal101 CapResidue101 CapWide101
noncomputable section
open Classical
set_option maxHeartbeats 900000
variable {F : Type} [Field F] {v : Place F} {x y : F}


abbrev Ball (v : Place F) := {x : F // At v x 0}

def relation (v : Place F) : Setoid (Ball v) where
  r x y := At v (x.1-y.1) 1
  iseqv := by
    constructor
    · intro x;exact .inl (by grind)
    · intro x y h
      rw [show y.val-x.val= -(x.val-y.val) by grind]
      exact h.neg
    · intro x y z h h'
      rw [show x.val-z.val=(x.val-y.val)+(y.val-z.val) by grind]
      exact h.add h'

abbrev K (v : Place F) := Quotient (relation v)

def atom (x : F) (h : At v x 0) : K v := Quotient.mk (relation v) ⟨x,h⟩

theorem eq_iff {hx : At v x 0} {hy : At v y 0} :
    atom x hx=atom y hy ↔ At v (x-y) 1 :=
  ⟨fun h => Quotient.exact h,fun h => Quotient.sound h⟩

theorem eq_of {hx : At v x 0} {hy : At v y 0} (h : x=y) : atom x hx=atom y hy := by
  subst y
  rfl

def add (x y : K v) : K v :=
  Quotient.lift₂ (fun a b : Ball v => atom (a.1+b.1) (a.2.add b.2))
    (by
      intro a b c d ha hb
      apply eq_iff.mpr
      rw [show a.val+b.val-(c.val+d.val)=(a.val-c.val)+(b.val-d.val) by grind]
      exact At.add ha hb) x y

def mul (x y : K v) : K v :=
  Quotient.lift₂ (fun a b : Ball v => atom (a.1*b.1) (a.2.mul b.2))
    (by
      intro a b c d ha hb
      apply eq_iff.mpr
      rw [show a.val*b.val-(c.val*d.val)=(a.val-c.val)*b.val+c.val*(b.val-d.val) by grind]
      exact At.add (At.mul ha b.2) (At.mul c.2 hb)) x y

def neg (x : K v) : K v :=
  Quotient.lift (fun a : Ball v => atom (-a.1) a.2.neg)
    (by
      intro a b h
      apply eq_iff.mpr
      rw [show -a.val- -b.val= -(a.val-b.val) by grind]
      exact At.neg h) x

def natv (v : Place F) (n : Nat) : K v := atom (cnt F n) (cnt_at v n)

def intv (v : Place F) : Int → K v
  | .ofNat n => natv v n
  | .negSucc n => neg (natv v (n+1))

def pow (x : K v) : Nat → K v
  | 0 => natv v 1
  | n+1 => mul (pow x n) x

theorem neg_invol (a : K v) : neg (neg a)=a := by
  induction a using Quotient.inductionOn with
  | _ a => exact eq_of (hx := a.2.neg.neg) (hy := a.2) (by grind)

theorem intv_neg (v : Place F) (i : Int) : intv v (-i)=neg (intv v i) := by
  cases i with
  | ofNat n =>
    cases n with
    | zero => exact eq_of (hx:=cnt_at v 0) (hy:=(cnt_at v 0).neg) (by rw [cnt_zero];grind)
    | succ n => rfl
  | negSucc n => exact (neg_invol _).symm

instance (v : Place F) : CommRing (K v) where
  add := add
  mul := mul
  neg := neg
  sub := fun a b => add a (neg b)
  natCast := ⟨natv v⟩
  ofNat := fun n => ⟨natv v n⟩
  nsmul := ⟨fun n a => mul (natv v n) a⟩
  npow := ⟨pow⟩
  intCast := ⟨intv v⟩
  zsmul := ⟨fun n a => mul (intv v n) a⟩
  add_zero := by
    intro a
    induction a using Quotient.inductionOn with
    | _ a => exact eq_of (hx:=a.2.add (cnt_at v 0)) (hy:=a.2) (by rw [cnt_zero];grind)
  add_comm := by
    intro a b
    induction a,b using Quotient.inductionOn₂ with
    | _ a b => exact eq_of (hx:=a.2.add b.2) (hy:=b.2.add a.2) (by grind)
  add_assoc := by
    intro a b c
    induction a,b,c using Quotient.inductionOn₃ with
    | _ a b c => exact eq_of (hx:=(a.2.add b.2).add c.2) (hy:=a.2.add (b.2.add c.2)) (by grind)
  mul_assoc := by
    intro a b c
    induction a,b,c using Quotient.inductionOn₃ with
    | _ a b c => exact eq_of (hx:=(a.2.mul b.2).mul c.2) (hy:=a.2.mul (b.2.mul c.2)) (by grind)
  mul_one := by
    intro a
    induction a using Quotient.inductionOn with
    | _ a => exact eq_of (hx:=a.2.mul (cnt_at v 1)) (hy:=a.2) (by rw [cnt_succ,cnt_zero];grind)
  left_distrib := by
    intro a b c
    induction a,b,c using Quotient.inductionOn₃ with
    | _ a b c => exact eq_of (hx:=a.2.mul (b.2.add c.2)) (hy:=(a.2.mul b.2).add (a.2.mul c.2)) (by grind)
  zero_mul := by
    intro a
    induction a using Quotient.inductionOn with
    | _ a => exact eq_of (hx:=(cnt_at v 0).mul a.2) (hy:=cnt_at v 0) (by rw [cnt_zero];grind)
  pow_zero := fun _ => rfl
  pow_succ := fun _ _ => rfl
  ofNat_succ := fun n => eq_of (hx:=cnt_at v (n+1)) (hy:=(cnt_at v n).add (cnt_at v 1))
    (by rw [cnt_succ,cnt_succ,cnt_zero];grind)
  neg_add_cancel := by
    intro a
    induction a using Quotient.inductionOn with
    | _ a => exact eq_of (hx:=a.2.neg.add a.2) (hy:=cnt_at v 0) (by rw [cnt_zero];grind)
  sub_eq_add_neg := fun _ _ => rfl
  neg_zsmul := by
    intro i a
    change mul (intv v (-i)) a=neg (mul (intv v i) a)
    rw [intv_neg]
    generalize intv v i = b
    induction a,b using Quotient.inductionOn₂ with
    | _ a b => exact eq_of (hx:=b.2.neg.mul a.2) (hy:=(b.2.mul a.2).neg) (by grind)
  intCast_neg := intv_neg v
  mul_comm := by
    intro a b
    induction a,b using Quotient.inductionOn₂ with
    | _ a b => exact eq_of (hx:=a.2.mul b.2) (hy:=b.2.mul a.2) (by grind)
  one_mul := by
    intro a
    induction a using Quotient.inductionOn with
    | _ a => exact eq_of (hx:=(cnt_at v 1).mul a.2) (hy:=a.2) (by rw [cnt_succ,cnt_zero];grind)
  right_distrib := by
    intro a b c
    induction a,b,c using Quotient.inductionOn₃ with
    | _ a b c => exact eq_of (hx:=(a.2.add b.2).mul c.2) (hy:=(a.2.mul c.2).add (b.2.mul c.2)) (by grind)
  mul_zero := by
    intro a
    induction a using Quotient.inductionOn with
    | _ a => exact eq_of (hx:=a.2.mul (cnt_at v 0)) (hy:=cnt_at v 0) (by rw [cnt_zero];grind)

theorem atom_zero (v : Place F) : atom 0 (At.zero v 0)=0 := rfl

theorem atom_one (v : Place F) : atom 1 (At.one v)=1 :=
  eq_of (hy:=cnt_at v 1) (by rw [cnt_succ,cnt_zero];grind)

theorem zero_iff {hx : At v x 0} : atom x hx=0 ↔ At v x 1 := by
  rw [←atom_zero v,eq_iff,show x-0=x by grind]

theorem nontrivial (v : Place F) : (0:K v)≠1 := by
  intro h
  have he : Precise v 1 0 := ⟨by grind,v.one⟩
  exact he.notMore (zero_iff.mp ((atom_one v).trans h.symm))

theorem inverse_exists (a : K v) (hn : a ≠ 0) : ∃ b : K v, a*b=1 := by
  induction a using Quotient.inductionOn with
  | _ a =>
    have hp : Precise v a.1 0 := precise_of_gap a.2 (fun h => hn (zero_iff.mpr h))
    have ht : At v (1/a.1) 0 := div_at (At.one _) hp
    refine ⟨atom _ ht,?_⟩
    have he : 1/a.val*a.val=1 := Field.div_mul_cancel hp.nz
    rw [←atom_one v]
    exact eq_of (hx:=a.2.mul ht) (hy:=At.one v) (by grind)

def inv (a : K v) : K v := if h : a=0 then 0 else Classical.choose (inverse_exists a h)

theorem inv0 (v : Place F) : inv (0:K v)=0 := by simp [inv]

theorem mul_inv (a : K v) (hn : a ≠ 0) : a*inv a=1 := by
  rw [inv,dif_neg hn]
  exact Classical.choose_spec (inverse_exists a hn)

theorem inv1 (v : Place F) : inv (1:K v)=1 := by
  have h := mul_inv (1:K v) (Ne.symm (nontrivial v))
  rwa [Semiring.one_mul] at h

theorem inv_invol (a : K v) : inv (inv a)=a := by
  by_cases h : a=0
  · rw [h,inv0,inv0]
  have he := mul_inv a h
  have h' : inv a ≠ 0 := by
    intro hh
    rw [hh,Semiring.mul_zero] at he
    exact nontrivial v he
  have he' := mul_inv (inv a) h'
  calc inv (inv a)
    _ = (a*inv a)*inv (inv a) := by rw [he,Semiring.one_mul]
    _ = a := by rw [Semiring.mul_assoc,he',Semiring.mul_one]

def zpow (a : K v) : Int → K v
  | .ofNat n => a^n
  | .negSucc n => inv (a^(n+1))

theorem zpow_neg (a : K v) (i : Int) : zpow a (-i)=inv (zpow a i) := by
  cases i with
  | ofNat n =>
    cases n with
    | zero =>
      change a^(0:Nat)=inv (a^(0:Nat))
      rw [Semiring.pow_zero,inv1]
    | succ n => rfl
  | negSucc n => exact (inv_invol _).symm

instance (v : Place F) : Field (K v) where
  inv := inv
  div := fun a b => a*inv b
  zpow := ⟨zpow⟩
  div_eq_mul_inv := fun _ _ => rfl
  zero_ne_one := nontrivial v
  inv_zero := inv0 v
  mul_inv_cancel := fun {a} h => mul_inv a h
  zpow_zero := fun _ => rfl
  zpow_succ := fun _ _ => rfl
  zpow_neg := zpow_neg

def red (v : Place F) (x : F) : K v := if h : At v x 0 then atom x h else 0

theorem red_eq (h : At v x 0) : red v x=atom x h := by rw [red,dif_pos h]

theorem red_iff (hx : At v x 0) (hy : At v y 0) :
    red v x=red v y ↔ At v (x-y) 1 := by rw [red_eq hx,red_eq hy,eq_iff]

theorem red_zero (v : Place F) : red v 0=0 := by rw [red_eq (At.zero v 0),atom_zero]

theorem red_one (v : Place F) : red v 1=1 := by rw [red_eq (At.one v),atom_one]

theorem red_deep (h : At v x 1) : red v x=0 := by
  rw [red_eq (h.lower (by decide : (0:Int)≤1)),zero_iff];exact h

theorem red_nz (h : Precise v x 0) : red v x≠0 := by
  rw [red_eq h.atLeast,Ne,zero_iff]
  exact h.notMore

theorem red_add (hx : At v x 0) (hy : At v y 0) :
    red v (x+y)=red v x+red v y := by
  rw [red_eq (hx.add hy),red_eq hx,red_eq hy];rfl

theorem red_mul (hx : At v x 0) (hy : At v y 0) :
    red v (x*y)=red v x*red v y := by
  rw [red_eq (hx.mul hy),red_eq hx,red_eq hy];rfl

theorem red_neg (hx : At v x 0) : red v (-x)= -red v x := by
  rw [red_eq hx.neg,red_eq hx];rfl

theorem red_sub (hx : At v x 0) (hy : At v y 0) :
    red v (x-y)=red v x-red v y := by
  rw [show x-y=x+ -y by grind,red_add hx hy.neg,red_neg hy]
  exact (Ring.sub_eq_add_neg _ _).symm

theorem red_div (hx : At v x 0) (hy : Precise v y 0) :
    red v (x/y)=red v x/red v y := by
  have ht : At v (x/y) 0 := div_at hx hy
  have h := red_mul ht hy.atLeast
  rw [Field.div_mul_cancel hy.nz] at h
  have hh : red v x/red v y*red v y=red v x := Field.div_mul_cancel (red_nz hy)
  have := red_nz hy
  grind

theorem red_cnt (v : Place F) (n : Nat) :
    red v (cnt F n)=(OfNat.ofNat n : K v) := by rw [red_eq (cnt_at v n)];rfl

theorem nat_ne (h : ResidueZero v) {a b : Nat} (hab : a<b) :
    (OfNat.ofNat a : K v) ≠ (OfNat.ofNat b : K v) := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hab)
  have hn := red_nz (h d (by omega))
  rw [←red_cnt,←red_cnt,hd,cnt_add,red_add (cnt_at _ _) (cnt_at _ _)]
  grind

theorem residue_char (h : ResidueZero v) : IsCharP (K v) 0 := by
  constructor
  intro a b
  rw [Nat.mod_zero,Nat.mod_zero]
  constructor
  · intro he
    by_cases h' : a<b
    · exact False.elim (nat_ne h h' he)
    by_cases h'' : b<a
    · exact False.elim (nat_ne h h'' he.symm)
    omega
  · intro he;rw [he]

end
end CapReduction101

#print axioms CapReduction101.residue_char
#print axioms CapReduction101.red_div
#print axioms CapReduction101.red_iff

