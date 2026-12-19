import CapBackedAD101

/- Function-field coefficient windows without a trace basis, extension
degree estimates or Riemann-Roch. Constant scalars mean exactly height
zero; the rank argument only needs finite linear combinations over them. -/

namespace CapWindowIX101
open Lean.Grind Classical CapAD101 CapVal101
noncomputable section
set_option maxHeartbeats 1800000
variable {F ω : Type} [Field F] {v : ω → Place F} {d : Divisors v}
  {s t : List F} {x y c z : F} {w : ω} {k : Int}
  {P Q U : F → Prop} {n m : Nat}

/-- For a function field on a curve with algebraically closed constants,
this is just cancellation of the residue of x/y. -/
def ConstantResidue (d : Divisors v) :=
  ∀ w, ∀ x y : F, x ≠ 0 → y ≠ 0 → (v w).ord x=(v w).ord y →
    ∃ c, sizeH d c=0 ∧ At (v w) (x-c*y) ((v w).ord x+1)

structure Linear (d : Divisors v) (P : F → Prop) : Prop where
  zero : P 0
  submul : ∀ {x y c : F}, P x → P y → sizeH d c=0 → P (x-c*y)

theorem Linear.sub (hp : Linear d P) (hx : P x) (hy : P y) : P (x-y) := by
  have h := hp.submul hx hy (sizeH_one d)
  rwa [show (x - (1:F)*y)=x-y by grind] at h

theorem Linear.scale (hp : Linear d P) (hx : P x) (hc : sizeH d c=0) : P (c*x) := by
  have h := hp.sub hp.zero (hp.submul hp.zero hx hc)
  rwa [show ((0:F)-(0-c*x))=c*x by grind] at h

theorem Linear.add (hp : Linear d P) (hx : P x) (hy : P y) : P (x+y) := by
  have h := hp.sub hx (hp.sub hp.zero hy)
  rwa [show x-(0-y)=x+y by grind] at h

theorem Linear.meet (hp : Linear d P) (hq : Linear d Q) :
    Linear d (fun x => P x ∧ Q x) :=
  ⟨⟨hp.zero,hq.zero⟩,fun hx hy hc =>
    ⟨hp.submul hx.1 hy.1 hc,hq.submul hx.2 hy.2 hc⟩⟩

theorem Linear.place (d : Divisors v) (w : ω) (k : Int) :
    Linear d (fun x => At (v w) x k) := by
  refine ⟨At.zero _ _,?_⟩
  intro x y c hx hy hc
  have h : At (v w) c 0 := by
    by_cases hz : c=0
    · exact Or.inl hz
    · exact Or.inr (Int.le_of_eq (zero_height_orders d hz hc w).symm)
  exact hx.sub ((h.mul hy).lower (by omega))

def Span (d : Divisors v) (s : List F) (x : F) :=
  ∀ P : F → Prop, Linear d P → (∀ y ∈ s, P y) → P x

theorem Span.self (d : Divisors v) (h : x∈s) : Span d s x :=
  fun _ _ mem => mem _ h

theorem Span.linear (d : Divisors v) (s : List F) : Linear d (Span d s) :=
  ⟨fun _ hp _ => hp.zero,fun hx hy hc _ hp hm => hp.submul (hx _ hp hm) (hy _ hp hm) hc⟩

theorem Span.mono (h : Span d s x) (hs : s ⊆ t) : Span d t x :=
  fun _ hp hm => h _ hp (fun _ he => hm _ (hs he))

/-- A codimension certificate: every old vector is a vector in the
new space plus a constant-linear combination of at most n old vectors. -/
def Cut (d : Divisors v) (P Q : F → Prop) (n : Nat) :=
  (∀ x, Q x → P x) ∧ ∃ s : List F, s.length ≤ n ∧ (∀ x ∈ s, P x) ∧
    ∀ x, P x → ∃ y, Q y ∧ Span d s (x-y)

theorem Cut.same (d : Divisors v) (hp : ∀ x, P x ↔ Q x) (n : Nat) : Cut d P Q n := by
  refine ⟨fun x hx => (hp x).mpr hx,[],by simp,by simp,?_⟩
  intro x hx
  refine ⟨x,(hp x).mp hx,?_⟩
  rw [show x-x=0 by grind]
  exact (Span.linear d []).zero

theorem Cut.trans (h : Cut d P Q n) (h' : Cut d Q U m) : Cut d P U (n+m) := by
  obtain ⟨h₁,s,hs,hs',ps⟩ := h
  obtain ⟨h₂,t,ht,ht',pt⟩ := h'
  refine ⟨fun x hu => h₁ x (h₂ x hu),s++t,by rw [List.length_append]; omega,?_,?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with hm|hm
    · exact hs' _ hm
    · exact h₁ x (ht' _ hm)
  · intro x hx
    obtain ⟨y,hy,he⟩ := ps _ hx
    obtain ⟨z,hz,he'⟩ := pt _ hy
    refine ⟨z,hz,?_⟩
    rw [show x-z=(x-y)+(y-z) by grind]
    exact (Span.linear d _).add (he.mono (List.subset_append_left _ _))
      (he'.mono (List.subset_append_right _ _))


theorem Cut.rename (h : Cut d P Q n) (eq : ∀ x, Q x ↔ U x) : Cut d P U n := by
  simpa using h.trans (Cut.same d eq 0)

theorem Cut.one (res : ConstantResidue d) (hp : Linear d P)
    (base : ∀ x, P x → At (v w) x k) :
    Cut d P (fun x => P x ∧ At (v w) x (k+1)) 1 := by
  by_cases hex : ∃ y, P y ∧ y≠0 ∧ (v w).ord y=k
  · obtain ⟨y,hy,hn,hk⟩ := hex
    refine ⟨fun _ h => h.1,[y],by simp,by simpa using hy,?_⟩
    intro x hx
    by_cases hd : At (v w) x (k+1)
    · refine ⟨x,⟨hx,hd⟩,?_⟩
      rw [show x-x=0 by grind]
      exact (Span.linear d _).zero
    have hxn : x≠0 := fun h => hd (Or.inl h)
    have hxk : (v w).ord x=k := by
      have h₁ := (base _ hx).resolve_left hxn
      have h₂ : ¬ k+1 ≤ (v w).ord x := fun h => hd (Or.inr h)
      omega
    obtain ⟨c,hc,hh⟩ := res w x y hxn hn (hxk.trans hk.symm)
    rw [hxk] at hh
    refine ⟨x-c*y,⟨hp.submul hx hy hc,hh⟩,?_⟩
    rw [show x-(x-c*y)=c*y by grind]
    exact (Span.linear d _).scale (Span.self d (by simp)) hc
  · apply Cut.same
    intro x
    refine ⟨fun hx => ⟨hx,?_⟩,fun h => h.1⟩
    by_cases hxn : x=0
    · exact Or.inl hxn
    have hk : (v w).ord x≠k := fun hh => hex ⟨x,hx,hxn,hh⟩
    have h₁ := (base _ hx).resolve_left hxn
    exact Or.inr (by omega)

theorem Cut.layers (res : ConstantResidue d) (hp : Linear d P)
    (base : ∀ x, P x → At (v w) x k) (m : Nat) :
    Cut d P (fun x => P x ∧ At (v w) x (k+m)) m := by
  induction m with
  | zero => exact Cut.same d (fun x => ⟨fun h => ⟨h,by simpa using base x h⟩,fun h => h.1⟩) _
  | succ m ih =>
    have step := Cut.one res (hp.meet (Linear.place d w (k+m))) (fun _ hx => hx.2)
    apply (ih.trans step).rename
    intro x
    constructor
    · intro h
      exact ⟨h.1.1,h.2.lower (by omega)⟩
    · intro h
      exact ⟨⟨h.1,h.2.lower (by omega)⟩,h.2.lower (by omega)⟩

def Box (v : ω → Place F) (b : ω → Int) (x : F) := ∀ w, At (v w) x (b w)

theorem linear_box (d : Divisors v) (b : ω → Int) : Linear d (Box v b) :=
  ⟨fun _ => At.zero _ _,fun hx hy hc w =>
    (Linear.place d w _).submul (hx w) (hy w) hc⟩

def Slice (v : ω → Place F) (P : F → Prop) (b : ω → Int) (r : F)
    (l : List ω) (x : F) :=
  P x ∧ ∀ w ∈ l, At (v w) x (b w+debt (v w) r)

theorem linear_slice (hp : Linear d P) (b : ω → Int) (r : F) (l : List ω) :
    Linear d (Slice v P b r l) :=
  ⟨⟨hp.zero,fun _ _ => At.zero _ _⟩,fun hx hy hc =>
    ⟨hp.submul hx.1 hy.1 hc,fun w hw =>
      (Linear.place d w _).submul (hx.2 w hw) (hy.2 w hw) hc⟩⟩

theorem Cut.many (res : ConstantResidue d) (hp : Linear d P) {b : ω → Int}
    (base : ∀ x, P x → Box v b x) (r : F) (l : List ω) :
    Cut d P (Slice v P b r l) (mass l (fun w => debt (v w) r)) := by
  induction l with
  | nil => exact Cut.same d (fun x => by simp [Slice]) _
  | cons w l ih =>
    have step := Cut.layers (w:=w) (k:=b w) res (linear_slice hp b r l)
      (fun x hx => base _ hx.1 w) (debt (v w) r)
    rw [mass_cons,Nat.add_comm]
    apply (ih.trans step).rename
    intro x
    simp [Slice]
    grind


theorem slice_product {b : ω → Int} {r g : F} (d : Divisors v)
    (base : ∀ x, P x → Box v b x)
    (h : Slice v P b r (d.supp r) g) : Box v b (g*r) := by
  intro w
  have hg : At (v w) g (b w+debt (v w) r) := by
    by_cases hw : w ∈ d.supp r
    · exact h.2 w hw
    have hc : debt (v w) r=0 := by
      by_cases hr : r=0
      · simp [debt,hr]
      · simp [debt,pole,hr,d.off r hr w hw]
    rw [hc]; simpa using base g h.1 w
  exact (hg.mul (debt_at _ _)).lower (by omega)

def Common (P : F → Prop) (r t g : F) := P g ∧ P (g*r) ∧ P (g*t)

theorem Cut.common (res : ConstantResidue d) (b : ω → Int) (r t : F) :
    Cut d (Box v b) (Common (Box v b) r t) (sizeH d r+sizeH d t) := by
  have h₁ := Cut.many res (linear_box d b) (fun _ h => h) r (d.supp r)
  have h₂ := Cut.many res (linear_slice (linear_box d b) b r (d.supp r))
    (b:=b) (fun _ h => h.1) t (d.supp t)
  obtain ⟨_,s,hs,hs',hall⟩ := h₁.trans h₂
  refine ⟨fun _ h => h.1,s,hs,hs',?_⟩
  intro x hx
  obtain ⟨g,hg,hspan⟩ := hall x hx
  exact ⟨g,⟨hg.1.1,slice_product d (fun _ h => h) hg.1,
    slice_product d (fun _ h => h.1) hg⟩,hspan⟩

def allowance (v : ω → Place F) (z : F) (n : Nat) (w : ω) : Int :=
  -((n*debt (v w) z : Nat):Int)

theorem box_cost (d : Divisors v) (h : Box v (allowance v z n) x) :
    sizeH d x ≤ n*sizeH d z := by
  apply Nat.le_trans _ (Nat.mul_le_mul_left n (debt_le d (d.nd x) z))
  rw [←mass_mul]
  exact mass_mono (fun w _ => debt_of_at _ _ (h w))

theorem box_finite (res : ConstantResidue d) (z : F) (n : Nat) (w : ω) :
    ∃ s : List F, s.length ≤ n*sizeH d z + n*debt (v w) z + 1 ∧
      (∀ y ∈ s, Box v (allowance v z n) y) ∧
      ∀ x, Box v (allowance v z n) x → Span d s x := by
  let b := allowance v z n
  have step := Cut.layers (w:=w) (k:=b w) res (linear_box d b) (fun _ h => h w)
    (n*sizeH d z + n*debt (v w) z + 1)
  obtain ⟨_,s,hs,hs',hx⟩ := step
  refine ⟨s,hs,hs',?_⟩
  intro x h
  obtain ⟨y,⟨hy,hord⟩,hspan⟩ := hx x h
  have hyz : y=0 := by
    apply Classical.byContradiction; intro hn
    have hp := hord.resolve_left hn
    have h₁ := credit_le d (show [w].Nodup by simp) hn
    have h₂ := box_cost d hy
    simp only [mass_cons,mass_nil] at h₁
    unfold b allowance at hp
    omega
  rwa [hyz,show x-(0:F)=x by grind] at hspan


def Independent (d : Divisors v) : List F → Prop
  | [] => True
  | y::s => ¬ Span d s y ∧ Independent d s

def powers (z : F) : Nat → List F
  | 0 => []
  | n+1 => z^n :: powers z n

theorem powers_len (z : F) (n : Nat) : (powers z n).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [powers,ih]

theorem powers_mem {z x : F} (hx : x∈powers z n) :
    ∃ j : Nat, j<n ∧ x=z^j := by
  induction n with
  | zero => simp [powers] at hx
  | succ n ih =>
    rw [powers,List.mem_cons] at hx
    rcases hx with h|h
    · exact ⟨n,by omega,h⟩
    · obtain ⟨i,hi,he⟩ := ih h
      exact ⟨i,by omega,he⟩

theorem power_precise (p : Place F) (hz : z ≠ 0) (n : Nat) :
    z^n ≠ 0 ∧ p.ord (z^n) = (n:Int)*p.ord z := by
  induction n with
  | zero => rw [Semiring.pow_zero,p.one]; simp; grind
  | succ n ih =>
    rw [Semiring.pow_succ,p.prod _ _ ih.1 hz,ih.2]
    have := ih.1
    grind

theorem power_box (v : ω → Place F) (hz : z ≠ 0) (hj : m ≤ n) :
    Box v (allowance v z n) (z^m) := by
  intro w
  apply Or.inr
  rw [(power_precise _ hz _).2]
  have h₁ : -((debt (v w) z):Int) ≤ (v w).ord z := (debt_at _ _).resolve_left hz
  have h₂ := Int.mul_le_mul_of_nonneg_left h₁ (Int.natCast_nonneg m)
  have h₃ := Nat.mul_le_mul_right (debt (v w) z) hj
  unfold allowance
  rw [Int.mul_neg] at h₂
  rw [←Int.natCast_mul] at h₂
  omega

theorem powers_independent (d : Divisors v) (hz : z ≠ 0)
    (hv : (v w).ord z < 0) (m : Nat) : Independent d (powers z m) := by
  induction m with
  | zero => trivial
  | succ n ih =>
    rw [powers,Independent]
    refine ⟨?_,ih⟩
    intro h
    have hl : ∀ y ∈ powers z n, At (v w) y ((n:Int)*(v w).ord z+1) := by
      intro y hy
      obtain ⟨j,hj,rfl⟩ := powers_mem hy
      apply Or.inr
      rw [(power_precise _ hz _).2]
      have h₁ := Int.mul_lt_mul_of_neg_right (show (j:Int)<(n:Int) by omega) hv
      omega
    have h' := h _ (Linear.place d w _) hl
    obtain ⟨hne,he⟩ := power_precise (v w) hz n
    have := h'.resolve_left hne
    omega

theorem polar_place (d : Divisors v) (hz : 0<sizeH d z) :
    z ≠ 0 ∧ ∃ w, (v w).ord z < 0 := by
  have hn : z≠0 := by intro he; simp [he] at hz
  refine ⟨hn,?_⟩
  apply Classical.byContradiction; intro hno
  have hh : sizeH d z=0 := by
    apply mass_zero
    intro w _
    have hv : 0 ≤ (v w).ord z := Int.le_of_not_gt fun h => hno ⟨w,h⟩
    simp only [debt,if_neg hn,pole]
    omega
  omega


structure Window (d : Divisors v) (n H : Nat) (P : F → Prop) : Prop where
  linear : Linear d P
  height : ∀ x, P x → sizeH d x ≤ H
  finite : ∃ s : List F, s.length ≤ 2*H+1 ∧ (∀ x ∈ s, P x) ∧ ∀ x, P x → Span d s x
  large : ∃ t : List F, t.length=n ∧ (∀ x ∈ t, P x) ∧ Independent d t
  common : ∀ r t, Cut d P (Common P r t) (sizeH d r+sizeH d t)

/-- Fix any nonconstant element once. At each scale n the common
coefficient space has dimension at least n and height ≤n·h(z).
Simultaneous good multipliers lose at most h(r)+h(t) dimensions. -/
theorem pole_window (res : ConstantResidue d) (hz : 0<sizeH d z) (n : Nat) :
    Window d n (n*sizeH d z) (Box v (allowance v z n)) := by
  obtain ⟨hn,w,hv⟩ := polar_place d hz
  refine ⟨linear_box d _,fun _ h => box_cost d h,?_,?_,Cut.common res _⟩
  · obtain ⟨s,hs,hs',hall⟩ := box_finite res z n w
    have hb := debt_le d (show [w].Nodup by simp) z
    simp only [mass_cons,mass_nil,Nat.add_zero] at hb
    have := Nat.mul_le_mul_left n hb
    exact ⟨s,by omega,hs',hall⟩
  · refine ⟨powers z n,powers_len _ _,?_,powers_independent d hn hv n⟩
    intro x hx
    obtain ⟨j,hj,rfl⟩ := powers_mem hx
    exact power_box v hn (Nat.le_of_lt hj)

end
end CapWindowIX101
#print axioms CapWindowIX101.Cut.layers
#print axioms CapWindowIX101.Cut.common
#print axioms CapWindowIX101.box_finite
#print axioms CapWindowIX101.powers_independent
#print axioms CapWindowIX101.pole_window
