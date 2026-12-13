import Fixed104
import M2Labels104

/-!
# Ordered bearing traces from the physical two-curve bound

Fin q.1 is used in all three slots. The labels do not need to be
physically disjoint at the level of domains; the roles on retained
records already are. No triangle alias and no enlargement of the
relation are introduced. This file works over the field signature of
Fixed104, without Mathlib.
-/
namespace Erdos104.M2
open UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4
set_option autoImplicit false

variable {F : Type} [Lean.Grind.Field F] {S : RealSlice F} {q : Key}
    {X : Nat → Pt F} {C : Row Nat → Pt F} {d u : Nat}

def rel (q : Key) (i j k : Fin q.1) := table q i.val j.val k.val

def chart (h : Backing q Triple X C) : Realization F (rel q) where
  p i := X i.val
  q j := X j.val
  r k := X k.val
  c i j k := C (i.val,j.val,k.val)
  tri i j k e := h.rows (i.val,j.val,k.val) e
  distinct := by
    intro i j k x y z a b e
    have t := h.centers (i.val,j.val,k.val) a (x.val,y.val,z.val) b e
    exact ⟨Fin.ext (congrArg Prod.fst t), Fin.ext (congrArg Prod.fst (congrArg Prod.snd t)),
      Fin.ext (congrArg Prod.snd (congrArg Prod.snd t))⟩

theorem chart_table (p : Proper q) (pos : 0 < q.1) (h : Backing q Triple X C)
    (real : ∀ i, i < q.1 → (X i).2=S.star (X i).1) :
    QE.Table (chart h) S q.1 := by
  have axis (b : Bool) : Function.Injective (fun i : Fin q.1 =>
      Strata.coord b (X i.val)) := by
    intro i j e
    have x : (X i.val).1=(X j.val).1 := by
      cases b with
      | true => exact e
      | false =>
        change (X i.val).2=(X j.val).2 at e
        rw [real _ i.isLt,real _ j.isLt] at e
        simpa only [S.twice] using congrArg S.star e
    exact Fin.ext (h.vertices _ _ i.isLt j.isLt
      (Prod.ext x (by rw [real _ i.isLt,real _ j.isLt,x])))
  have a : Latin (rel q) := by
    refine ⟨?_,?_,?_⟩
    · intro i j l r x y
      exact Fin.ext (p.lat.x (p:=i.val) (p':=j.val) (q:=l.val) (r:=r.val) x y)
    · intro i j l r x y
      exact Fin.ext (p.lat.y (p:=i.val) (q:=j.val) (q':=l.val) (r:=r.val) x y)
    · intro i j l r x y
      exact Fin.ext (p.lat.z (p:=i.val) (q:=j.val) (r:=l.val) (r':=r.val) x y)
  have lab : Nonempty (Labels (Fin q.1) q.1) := ⟨id,fun _ _ e => e⟩
  exact ⟨⟨axis,axis,axis⟩,fun i => real _ i.isLt,fun i => real _ i.isLt,
    fun i => real _ i.isLt,a,lab,lab,lab,pos⟩

def OnBoth (q : Key) (X : Nat → Pt F) (r s : Fin 3) (f g : Pt F → F) (e : Row Nat) :=
  e∈q.2 ∧ f (X (slot e r))=0 ∧ g (X (slot e s))=0

def InPair (q : Key) (X : Nat → Pt F) (r s : Fin 3) (f g : Pt F → F)
    (e : Row (Fin q.1)) :=
  rel q e.1 e.2.1 e.2.2 ∧ f (X (slot e r).val)=0 ∧ g (X (slot e s).val)=0

theorem cast_pair (p : Proper q) (r s : Fin 3) (f g : Pt F → F)
    (bound : AtMost (InPair q X r s f g) u) : AtMost (OnBoth q X r s f g) u := by
  let L := {e : Row Nat // OnBoth q X r s f g e}
  let pack := fun t : L =>
    let le := p.ground _ t.property.1
    ((⟨t.val.1,le _ (.inl rfl)⟩ : Fin q.1),
     (⟨t.val.2.1,le _ (.inr (.inl rfl))⟩ : Fin q.1),
     (⟨t.val.2.2,le _ (.inr (.inr rfl))⟩ : Fin q.1))
  have lookup (t : L) (i : Fin 3) : (slot (pack t) i).val=slot t.val i := by
    unfold slot
    split <;> try split
    all_goals rfl
  have good (t : L) : InPair q X r s f g (pack t) := by
    unfold InPair
    rw [lookup,lookup]
    exact t.property
  obtain ⟨k,inj⟩ := bound
  refine ⟨fun t => k ⟨pack t,good t⟩,?_⟩
  intro i j h
  have eq : pack i=pack j := congrArg Subtype.val (inj h)
  exact Subtype.ext (congrArg (liftRow Fin.val) eq)

theorem switch_pair {g f : Pt F→F} {r s : Fin 3}
    (a : AtMost (InPair q X s r g f) u) : AtMost (InPair q X r s f g) u :=
  a.weaken fun _ b => ⟨b.1,b.2.2,b.2.1⟩

theorem all_slots (h : Backing q Triple X C)
    (b : Strata.TwoBound (Strata.restrict (chart h) (QE.planes id d)) (rel q) u)
    (r s : Fin 3) (ne : r ≠ s) (f g : Pt F → F)
    (pf : Plane d f) (nf : ∃ z, f z≠0) (pg : Plane d g) (ng : ∃ z, g z≠0) :
    AtMost (InPair q X r s f g) u := by
  let G := Strata.restrict (chart h) (QE.planes id d)
  let test := fun t : Pt F → F => fun i : Fin q.1 => t (X i.val)=0
  have x (t : Pt F → F) (p : Plane d t) (n : ∃ z,t z≠0) : G.p (test t) :=
    ⟨fun a => t a=0,⟨t,p,n,rfl⟩,rfl⟩
  have y (t : Pt F → F) (p : Plane d t) (n : ∃ z,t z≠0) : G.q (test t) :=
    ⟨fun a => t a=0,⟨t,p,n,rfl⟩,rfl⟩
  have z (t : Pt F → F) (p : Plane d t) (n : ∃ z,t z≠0) : G.r (test t) :=
    ⟨fun a => t a=0,⟨t,p,n,rfl⟩,rfl⟩
  have cs : r=0 ∧ s=1 ∨ r=0 ∧ s=2 ∨ r=1 ∧ s=2 ∨
      r=1 ∧ s=0 ∨ r=2 ∧ s=0 ∨ r=2 ∧ s=1 := by omega
  rcases cs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact b _ (.pq (x f pf nf) (y g pg ng))
  · exact b _ (.pr (x f pf nf) (z g pg ng))
  · exact b _ (.qr (y f pf nf) (z g pg ng))
  · apply switch_pair
    exact b _ (.pq (x g pg ng) (y f pf nf))
  · apply switch_pair
    exact b _ (.pr (x g pg ng) (z f pf nf))
  · apply switch_pair
    exact b _ (.qr (y g pg ng) (z f pf nf))

set_option exponentiation.threshold 2048 in
/-- Tests in the two roles may have different degrees, including zero;
constants are fixed before the sample, roles, and plane coefficients. -/
theorem ordered_bound {k M : Nat} (out : QE.Output S (max d k) M)
    (p : Proper q) (pos : 0<q.1) (h : Backing q Triple X C)
    (real : ∀ i, i<q.1 → (X i).2=S.star (X i).1) :
    ∃ u : Nat, u ≤ q.1^2 ∧ u^512 * q.1 ≤ M^512 * (q.1^2)^512 ∧
      ∀ r s : Fin 3, r≠s → ∀ f g : Pt F → F, Plane d f → (∃ z, f z≠0) →
        Plane k g → (∃ z, g z≠0) → AtMost (OnBoth q X r s f g) u := by
  obtain ⟨t,b,le,rate⟩ := out (chart_table p pos h real)
  refine ⟨t,le,rate,?_⟩
  intro r s ne f g pf nf pg ng
  exact cast_pair p r s f g (all_slots h b r s ne f g
    (QE.upPlane pf (Nat.le_max_left d k)) nf (QE.upPlane pg (Nat.le_max_right d k)) ng)

set_option exponentiation.threshold 2048 in
/-- Integer cutoff. There is no loss at the threshold, even for M=0. -/
theorem power_factor {u m p M : Nat} (hm : 0<m) (big : (p*M)^512 ≤ m)
    (rate : u^512 * m ≤ M^512 * (m^2)^512) : p*u ≤ m^2 := by
  have h : (p*u)^512 * m ≤ (m^2)^512 * m := by
    calc
      (p*u)^512 * m = p^512 * (u^512 * m) := by rw [Nat.mul_pow,Nat.mul_assoc]
      _ ≤ p^512 * (M^512 * (m^2)^512) := Nat.mul_le_mul_left _ rate
      _ = (m^2)^512 * (p*M)^512 := by rw [← Nat.mul_assoc,← Nat.mul_pow,Nat.mul_comm]
      _ ≤ (m^2)^512 * m := Nat.mul_le_mul_left _ big
  have step := Nat.le_of_mul_le_mul_right h hm
  exact Nat.le_of_not_lt fun bad => Nat.not_lt.mpr step (Nat.pow_lt_pow_left bad (by decide))

set_option exponentiation.threshold 2048 in
/-- Casting a collision of two role-bearing sets back to the two
specified slots. No unmentioned support, distinct-edge or orientation
hypothesis. The list is of actual surviving edge IDs. -/
theorem bearing_trace {k M : Nat} (out : QE.Output S (max d k) M)
    (p : Proper q) (pos : 0<q.1) (h : Backing q Triple X C)
    (real : ∀ i, i<q.1 → (X i).2=S.star (X i).1)
    (t : Nat) (large : (t*M)^512 ≤ q.1) (c : Nat → Fin 3)
    (r s : Fin 3) (ne : r ≠ s) (f g : Pt F → F)
    (pf : Plane d f) (nf : ∃ z,f z≠0) (pg : Plane k g) (ng : ∃ z,g z≠0)
    (l : List (Row Nat)) (nd : l.Nodup)
    (rows : ∀ e∈l, e∈q.2 ∧ Tags c e ∧
      (∃ x, Has e x ∧ c x = r ∧ f (X x)=0) ∧
      (∃ y, Has e y ∧ c y = s ∧ g (X y)=0)) :
    t*l.length ≤ q.1^2 := by
  obtain ⟨u,_,rate,b⟩ := ordered_bound out p pos h real
  apply Nat.le_trans _ (power_factor pos large rate)
  apply Nat.mul_le_mul_left
  apply (b r s ne f g pf nf pg ng).list l nd
  intro e he
  obtain ⟨a,b,⟨x,hx,i,fx⟩,⟨y,hy,j,gy⟩⟩ := rows e he
  refine ⟨a,?_,?_⟩
  · rwa [← i,slot_recovers b hx]
  · rwa [← j,slot_recovers b hy]

end Erdos104.M2
