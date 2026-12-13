import CapDetField101
import CapWide101

/-!
# Finite orientation over a valued field of residue characteristic zero

A finite set of nonzero differences can be signed coherently with multiplication
by every unit congruent to 1.  In particular, no linear order on the residue
field and no choice of a vector-space basis or valued extension is needed.
-/

namespace CapResidue101
open Lean.Grind CapVal101 CapWide101 CapBinary101
noncomputable section

variable {F V : Type} [Field F] {v : Place F} {x y z : F} {k m : Int}


/-- An exact finite valuation, as distinct from the lower bound including zero. -/
structure Precise (v : Place F) (x : F) (k : Int) : Prop where
  nz : x ≠ 0
  value : v.ord x=k

theorem Precise.atLeast (h : Precise v x k) : At v x k := .inr (by rw [h.value]; omega)

theorem Precise.notMore (h : Precise v x k) : ¬At v x (k+1) := by
  intro h'
  have := h'.resolve_left h.nz
  rw [h.value] at this
  omega

theorem precise_of_gap (h : At v x k) (h' : ¬At v x (k+1)) : Precise v x k := by
  have hn : x ≠ 0 := fun he => h' (.inl he)
  have := h.resolve_left hn
  have he : v.ord x ≤ k := by
    by_cases hs : k < v.ord x
    · exact False.elim (h' (.inr (by omega)))
    · omega
  exact ⟨hn,by omega⟩

theorem Precise.mul (hx : Precise v x k) (hy : Precise v y m) :
    Precise v (x*y) (k+m) :=
  ⟨by have := hx.nz; have := hy.nz; grind,by rw [v.prod _ _ hx.nz hy.nz,hx.value,hy.value]⟩

theorem Precise.neg (hx : Precise v x k) : Precise v (-x) k := by
  apply precise_of_gap hx.atLeast.neg
  intro h
  have h' := h.neg
  rw [show - -x = x by grind] at h'
  exact hx.notMore h'

theorem Precise.div (hx : Precise v x k) (hy : Precise v y m) :
    Precise v (x/y) (k-m) := by
  have he : x/y*y=x := Field.div_mul_cancel hy.nz
  have hn : x/y ≠ 0 := by have := hx.nz; grind
  have h := v.prod _ _ hn hy.nz
  rw [he,hx.value,hy.value] at h
  exact ⟨hn,by omega⟩

theorem cancel_at (hx : At v (x*y) k) (hy : Precise v y m) : At v x (k-m) := by
  rw [show x*y=y*x by grind] at hx
  exact hx.cancel hy.nz hy.value

theorem div_at (hx : At v x k) (hy : Precise v y m) : At v (x/y) (k-m) := by
  apply cancel_at _ hy
  rw [Field.div_mul_cancel hy.nz]
  exact hx

theorem Precise.perturb (hx : Precise v x k) (hy : At v (y-x) (k+1)) : Precise v y k := by
  have he : (y-x)+x=y := by grind
  have hl := (hy.lower (by omega : k ≤ k+1)).add hx.atLeast
  rw [he] at hl
  apply precise_of_gap hl
  intro h
  have hh := h.sub hy
  rw [show y-(y-x)=x by grind] at hh
  exact hx.notMore hh

theorem Precise.subtract (hx : Precise v x k) (hy : At v y (k+1)) :
    Precise v (x-y) k := by
  apply hx.perturb
  rw [show x-y-x= -y by grind]
  exact hy.neg

theorem cnt_cast (n : Nat) : cnt F n=(OfNat.ofNat n : F) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [cnt_succ,Semiring.ofNat_succ n,ih]

theorem cnt_at (v : Place F) (n : Nat) : At v (cnt F n) 0 := by
  induction n with
  | zero => rw [cnt_zero]; exact At.zero _ _
  | succ n ih => rw [cnt_succ]; exact ih.add (At.one _)

/-- Every positive integer maps to a unit of the valuation ring. -/
def ResidueZero (v : Place F) := ∀ n : Nat, 0<n → Precise v (cnt F n) 0

theorem residue_of_cast (h : ∀ n : Nat, 0<n → (OfNat.ofNat n : F) ≠ 0 ∧ v.ord (OfNat.ofNat n : F) = 0) :
    ResidueZero v := by
  intro n hn
  rw [cnt_cast]
  exact ⟨(h n hn).1,(h n hn).2⟩

def NearPositive (v : Place F) (r : F) : Prop :=
  ∃ n : Nat, 0<n ∧ At v (r-cnt F n) 1

theorem near_one (h : At v (x-1) 1) : NearPositive v x := by
  exact ⟨1,by decide,by rw [cnt_succ,cnt_zero,show (0:F)+1=1 by grind]; exact h⟩

theorem near_unit (v : Place F) : NearPositive v 1 := by
  apply near_one
  exact .inl (by grind)

theorem NearPositive.nonzero (hx : NearPositive v x) (h : ResidueZero v) : x ≠ 0 := by
  obtain ⟨n,hn,hx'⟩ := hx
  exact ((h n hn).perturb hx').nz

theorem NearPositive.integral (hx : NearPositive v x) : At v x 0 := by
  obtain ⟨n,_,hn⟩ := hx
  have := (hn.lower (by decide : (0:Int) ≤ 1)).add (cnt_at v n)
  rw [show x-cnt F n+cnt F n=x by grind] at this
  exact this

theorem NearPositive.add (hx : NearPositive v x) (hy : NearPositive v y) :
    NearPositive v (x+y) := by
  obtain ⟨n,hn,he⟩ := hx
  obtain ⟨m,hm,hf⟩ := hy
  refine ⟨n+m,by omega,?_⟩
  rw [cnt_add,show x+y-(cnt F n+cnt F m)=(x-cnt F n)+(y-cnt F m) by grind]
  exact he.add hf

theorem NearPositive.mul (hx : NearPositive v x) (hy : NearPositive v y) :
    NearPositive v (x*y) := by
  have hy' := hy.integral
  obtain ⟨n,hn,he⟩ := hx
  obtain ⟨m,hm,hf⟩ := hy
  refine ⟨n*m,Nat.mul_pos hn hm,?_⟩
  rw [cnt_mul,show x*y-cnt F n*cnt F m=(x-cnt F n)*y+cnt F n*(y-cnt F m) by grind]
  exact (he.mul hy').add ((cnt_at v n).mul hf)

theorem residue_of_order [IsCharP F 0]
    (h : ∀ n : Nat, 0<n → v.ord (OfNat.ofNat n : F) = 0) : ResidueZero v := by
  apply residue_of_cast
  intro n hn
  refine ⟨?_,h n hn⟩
  intro he
  have hh : n % 0 = 0 % 0 := (IsCharP.ofNat_ext_iff (α := F) (p := 0) (x := n) (y := 0)).mp he
  simp at hh
  omega

/-- A partial strict cone. Totality is requested only on a finite set. -/
structure Cone (v : Place F) (P : F → Prop) : Prop where
  zero : ¬ P 0
  add : ∀ {a b}, P a → P b → P (a+b)
  scale : ∀ {a b}, NearPositive v a → P b → P (a*b)

variable {P : F → Prop}

def push (v : Place F) (P : F → Prop) (x y : F) : Prop :=
  P y ∨ ∃ c a, NearPositive v c ∧ (a=0 ∨ P a) ∧ y=a+c*x

theorem pushed (v : Place F) (P : F → Prop) (x : F) : push v P x x :=
  .inr ⟨1,0,near_unit v,.inl rfl,by grind⟩

theorem Cone.free_add (h : Cone v P) (ha : x=0 ∨ P x) (hb : y=0 ∨ P y) :
    x+y=0 ∨ P (x+y) := by
  rcases ha with rfl|ha
  · rw [show (0:F)+y=y by grind]
    exact hb
  rcases hb with rfl|hb
  · rw [show x+0=x by grind]
    exact .inr ha
  exact .inr (h.add ha hb)

theorem Cone.enlarge (h : Cone v P) (h0 : ¬ push v P x 0) :
    Cone v (push v P x) := by
  refine ⟨h0,?_,?_⟩
  · intro y z hy hz
    rcases hy with hy|⟨c,a,hc,ha,rfl⟩ <;> rcases hz with hz|⟨d,b,hd,hb,rfl⟩
    · exact .inl (h.add hy hz)
    · exact .inr ⟨d,y+b,hd,h.free_add (.inr hy) hb,by grind⟩
    · exact .inr ⟨c,a+z,hc,h.free_add ha (.inr hz),by grind⟩
    · exact .inr ⟨c+d,a+b,hc.add hd,h.free_add ha hb,by grind⟩
  · intro r z hr hz
    rcases hz with hz|⟨c,a,hc,ha,rfl⟩
    · exact .inl (h.scale hr hz)
    · refine .inr ⟨r*c,r*a,hr.mul hc,?_,by grind⟩
      rcases ha with rfl|ha
      · exact .inl (by grind)
      · exact .inr (h.scale hr ha)

theorem Cone.obstruction (h : Cone v P) (hv : ResidueZero v) (hx : x ≠ 0)
    (hb : push v P x 0) : ∃ c, NearPositive v c ∧ P (-(c*x)) := by
  rcases hb with h₀|⟨c,a,hc,ha,he⟩
  · exact False.elim (h.zero h₀)
  have hh := hc.nonzero hv
  have heq : a= -(c*x) := by grind
  rcases ha with h₀|ha
  · grind
  · exact ⟨c,hc,heq ▸ ha⟩

theorem Cone.sign (h : Cone v P) (hv : ResidueZero v) (hx : x ≠ 0) :
    ¬push v P x 0 ∨ ¬push v P (-x) 0 := by
  by_cases hb : push v P x 0
  · right
    intro hc
    obtain ⟨r,hr,h₁⟩ := h.obstruction hv hx hb
    obtain ⟨s,hs,h₂⟩ := h.obstruction hv (by grind : -x ≠ 0) hc
    have hh := h.add (h.scale hs h₁) (h.scale hr h₂)
    rw [show s * -(r*x) + r * -(s * -x) = 0 by grind] at hh
    exact h.zero hh
  · exact .inl hb

theorem orient (hv : ResidueZero v) (s : List F) :
    ∃ P : F → Prop, Cone v P ∧ ∀ x ∈ s, x ≠ 0 → P x ∨ P (-x) := by
  induction s with
  | nil => exact ⟨fun _ => False,⟨id,fun h => False.elim h,fun _ h => h⟩,by simp⟩
  | cons x s ih =>
    obtain ⟨P,h,hp⟩ := ih
    by_cases hx : x=0
    · exact ⟨P,h,List.forall_mem_cons.mpr ⟨fun h' => False.elim (h' hx),hp⟩⟩
    have old (y : F) : ∀ z ∈ s, z ≠ 0 → push v P y z ∨ push v P y (-z) := by
      intro z hz hn
      exact (hp z hz hn).imp Or.inl Or.inl
    rcases h.sign hv hx with he|he
    · exact ⟨_,h.enlarge he,List.forall_mem_cons.mpr
        ⟨fun _ => .inl (pushed _ _ _),old x⟩⟩
    · exact ⟨_,h.enlarge he,List.forall_mem_cons.mpr
        ⟨fun _ => .inr (pushed _ _ _),old (-x)⟩⟩

def below (s : List V) (P : F → Prop) (f : V → F) (x : V) :=
  choose s (fun y => P (f x-f y))

theorem Cone.rank_sub (h : Cone v P) (s : List V) {f : V → F} {a b : V}
    (hc : P (f b-f a)) : (below s P f a).Sublist (below s P f b) := by
  classical
  have he : choose (below s P f b) (fun y => P (f a-f y)) = below s P f a := by
    unfold below choose
    rw [List.filter_filter]
    apply List.filter_congr
    intro y _
    by_cases hy : P (f a-f y)
    · have hh := h.add hc hy
      rw [show f b-f a+(f a-f y)=f b-f y by grind] at hh
      simp [hy,hh]
    · simp [hy]
  rw [← he]
  exact sub_choose _ _

theorem Cone.rank_lt (h : Cone v P) {s : List V} {f : V → F} {a b : V}
    (ha : a ∈ s) (hc : P (f b-f a)) : (below s P f a).length < (below s P f b).length := by
  by_cases he : (below s P f b).length ≤ (below s P f a).length
  · have heq := (h.rank_sub s hc).eq_of_length_le he
    have hb : a ∈ below s P f b := (mem_choose _ _).mpr ⟨ha,hc⟩
    rw [← heq] at hb
    have hz : P (f a-f a) := ((mem_choose _ _).mp hb).2
    rw [show f a-f a=0 by grind] at hz
    exact False.elim (h.zero hz)
  · omega

variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

def rank (R : Type) [Field R] (s : List V) (P : F → Prop) (f : V → F) (x : V) : R :=
  cnt R (below s P f x).length

theorem Cone.ascend (h : Cone v P) {s : List V} {f : V → F} {a b : V}
    (ha : a ∈ s) (hc : P (f b-f a)) : rank R s P f a < rank R s P f b := by
  have hh := cnt_mono (R := R) (h.rank_lt ha hc)
  rw [cnt_succ] at hh
  unfold rank
  grind

theorem cone_rank (hv : ResidueZero v) (s : List V) (f : V → F) :
    ∃ P : F → Prop, Cone v P ∧
      ∀ a ∈ s, ∀ b ∈ s, f a ≠ f b → P (f b-f a) ∨ P (f a-f b) := by
  obtain ⟨P,h,hp⟩ := orient hv ((CapRank101.cart s s).map (fun p => f p.2-f p.1))
  refine ⟨P,h,?_⟩
  intro a ha b hb hn
  have hh := hp (f b-f a) (List.mem_map.mpr ⟨(a,b),CapRank101.cart_mem ha hb,rfl⟩)
    (by grind)
  rw [show -(f b-f a)=f a-f b by grind] at hh
  exact hh

end
end CapResidue101

#print axioms CapResidue101.residue_of_order
#print axioms CapResidue101.Cone.sign
#print axioms CapResidue101.Cone.ascend
#print axioms CapResidue101.cone_rank

