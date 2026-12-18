import Product
import JointLift
set_option autoImplicit false
namespace Smith
universe u v w z
variable {C : Nat → Type u} [∀ i, Zero (C i)] [∀ i, Add (C i)]
variable (b : Data C) {R : Type v} {L : Type w} [Zero L]
def kills (i : Nat) (a : Operator b) :=
  ∀ x, b.Z i x → ∃ y, b.d i y = a.act i x

theorem packet (A : R → Operator b) (target : R → L)
    (hi : ∀ i, 7 ≤ i → i ≤ 9 → ∀ x, b.Z i x → ∃ y, b.d i y = x)
    (top : ∀ x, b.Z 10 x → b.N 10 x = 0 → bounds b 10 x)
    (f : C 3 → L) (closed : ∀ y, b.N 4 y = 0 → f (b.d 3 y) = 0)
    (pres : ∀ r x, b.Z 3 x → b.Z 3 ((A r).act 3 x))
    (eigen : ∀ r x, target r ≠ 0 → b.Z 3 x → b.N 3 x = 0 → f x ≠ 0 →
       f ((A r).act 3 x) ≠ 0)
    (x : C 3) (hz : b.Z 3 x) (hn : b.N 3 x = 0) (nz : f x ≠ 0) :
    ∃ j, 3 ≤ j ∧ j ≤ 6 ∧ ∀ r, kills b j (A r) → target r = 0 := by
  apply Classical.byContradiction
  intro neg
  have bad (j : Nat) (lo : 3 ≤ j) (up : j ≤ 6) :
      ∃ r, kills b j (A r) ∧ target r ≠ 0 := by
    apply Classical.byContradiction
    intro no
    apply neg
    refine ⟨j,lo,up,?_⟩
    intro r hr
    exact Classical.byContradiction fun t => no ⟨r,hr,t⟩
  let good (y : C 3) := b.Z 3 y ∧ b.N 3 y = 0 ∧ f y ≠ 0
  have push (r : R) (u : target r ≠ 0) (y : C 3) (g : good y) :
      good ((A r).act 3 y) :=
    ⟨pres r y g.1, by rw [(A r).Nact,g.2.1,(A r).zero],eigen r y u g.1 g.2.1 g.2.2⟩
  obtain ⟨a,ha,ua⟩ := bad 3 (by decide) (by decide)
  obtain ⟨c,hc,uc⟩ := bad 4 (by decide) (by decide)
  obtain ⟨d,hd,ud⟩ := bad 5 (by decide) (by decide)
  obtain ⟨e,he,ue⟩ := bad 6 (by decide) (by decide)
  obtain ⟨y,hy,hdy⟩ := gaussian b (A a) (A c) (A d) (A e) ha hc hd he hi top x hz hn
  have h := push e ue _ (push d ud _ (push c uc _ (push a ua x ⟨hz,hn,nz⟩)))
  exact h.2.2 ((congrArg f hdy.symm).trans (closed y hy))

variable {X : Type u} [Zero X] [Sub X] [Sub R] [Sub L] {I : Type z}

theorem realize (xs : List X) (all : ∀ x, x ∈ xs)
    (self : ∀ x : X, x-x=0) (subzero : ∀ y : L, y-0=y)
    (diff : ∀ a c : L, a-c=0 → a=c)
    (image : R → X) (surj : ∀ x, ∃ r, image r = x)
    (lin : ∀ a c, image (a-c) = image a - image c)
    (target : R → L) (sub : ∀ a c, target (a-c) = target a - target c)
    (kernel : ∀ r, image r = 0 → target r = 0)
    (one : R) (nz : target one ≠ 0)
    (D : I → X → X) (add : ∀ i x y, D i (x-y)=D i x-D i y)
    (comm : ∀ i j x, D i (D j x)=D j (D i x))
    (gap : ∀ i x, ∃ r, image r = D i x ∧ target r = 0) :
    ∃ y : X, y ≠ 0 ∧ ∀ i, D i y = 0 := by
  let rep (x : X) := Classical.choose (surj x)
  have pick (x : X) : image (rep x) = x := Classical.choose_spec (surj x)
  let π (x : X) := target (rep x)
  have ev (r : R) : π (image r) = target r := by
    apply diff
    change target (rep (image r)) - target r = 0
    rw [← sub]
    apply kernel
    rw [lin,pick,self]
  have map (x y : X) : π (x-y) = π x - π y := by
    have h := ev (rep x - rep y)
    rw [lin,pick,pick,sub] at h
    exact h
  have z : π 0 = 0 := kernel _ (pick 0)
  apply JointLift.joint xs all self subzero D add comm π map z (target one) nz
    ⟨image one,ev one⟩
  intro i x _
  obtain ⟨r,h,t⟩ := gap i x
  rw [← h,ev,t]

theorem evaluate {V : Type w} [Zero V] (D : I → X → X) (G : I → V → V)
    (act : X → V → V) (faithful : ∀ a, (∀ v, act a v = 0) → a = 0)
    (zero : ∀ v, act 0 v = 0)
    (compose : ∀ i a v, act (D i a) v = G i (act a v))
    (h : ∃ a : X, a ≠ 0 ∧ ∀ i, D i a = 0) :
    ∃ v : V, v ≠ 0 ∧ ∀ i, G i v = 0 := by
  obtain ⟨a,ha,da⟩ := h
  apply Classical.byContradiction
  intro neg
  apply ha
  apply faithful
  intro v
  apply Classical.byContradiction
  intro nz
  apply neg
  refine ⟨act a v,nz,?_⟩
  intro i
  rw [← compose,da,zero]

#print axioms evaluate
#print axioms packet
#print axioms realize
end Smith
