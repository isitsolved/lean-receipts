import Std
/-!
# A finite two-cluster obstruction: geometric splitting step

All coordinates are in an arbitrary linearly ordered field (Lean.Grind
interfaces). No compactness or asymptotic coordinate limits are used.

* project_all: one point-independent finite projectivity carries every
  designated wide incidence into the two prescribed narrow clusters.
  Only within-pair names can be swapped independently for each edge.
  The width is independent of the input points.
* hereditary_split: after any coherent choice of four roles, the
  graph cap and cluster bounds give a proper matched-label partition
  with opposite strict block orders on every eligible restriction.
* split_of_nonflat: the same conclusion from nonflatness alone on the
  restriction, useful when a separate auxiliary representation is used.

No combinatorial density increment or weighted contradiction is assumed
or claimed here. The count of surviving colored edges and the choice of
a bounded-size high-density subconfiguration are separate obligations.
-/

namespace CapChart101
open Lean.Grind

variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]

def Box (r x : R) : Prop := -r ≤ x ∧ x ≤ r

private theorem box_product {x y a b : R} (hx : Box a x) (hy : Box b y) :
    Box (a*b) (x*y) := by
  unfold Box at *
  have h₁ := OrderedRing.mul_nonneg (by grind : 0 ≤ a+x) (by grind : 0 ≤ b+y)
  have h₂ := OrderedRing.mul_nonneg (by grind : 0 ≤ a-x) (by grind : 0 ≤ b-y)
  have h₃ := OrderedRing.mul_nonneg (by grind : 0 ≤ a+x) (by grind : 0 ≤ b-y)
  have h₄ := OrderedRing.mul_nonneg (by grind : 0 ≤ a-x) (by grind : 0 ≤ b+y)
  grind

private theorem div_bound {x m : R} (hm : 0 < m) (h : Box m x) : Box 1 (x/m) := by
  have h' : x/m*m=x := Field.div_mul_cancel (by grind)
  unfold Box at *
  constructor
  · apply Classical.byContradiction
    intro hc
    have h₁ := OrderedRing.mul_lt_mul_of_pos_right (by grind : x/m < -1) hm
    grind
  · apply Classical.byContradiction
    intro hc
    have h₁ := OrderedRing.mul_lt_mul_of_pos_right (by grind : 1 < x/m) hm
    grind

variable {V : Type}

private theorem max_abs (s : List V) (f : V → R) :
    ∃ m : R, 0 ≤ m ∧ (∀ v ∈ s, Box m (f v)) ∧
      (m = 0 ∨ ∃ v ∈ s, f v = m ∨ f v = -m) := by
  induction s with
  | nil =>
    exact ⟨0, by grind, by simp, .inl rfl⟩
  | cons a s ih =>
    obtain ⟨m, hm, h, ht⟩ := ih
    by_cases hi : Box m (f a)
    · refine ⟨m, hm, List.forall_mem_cons.mpr ⟨hi,h⟩, ?_⟩
      rcases ht with h0 | ⟨v,hv,he⟩
      · exact .inl h0
      · exact .inr ⟨v,List.mem_cons_of_mem a hv,he⟩
    · unfold Box at *
      by_cases hp : m < f a
      · exact ⟨f a, by grind, List.forall_mem_cons.mpr ⟨by grind,
          fun v hv => by have := h v hv; grind⟩,
          .inr ⟨a, List.mem_cons_self, .inl rfl⟩⟩
      · exact ⟨-f a, by grind, List.forall_mem_cons.mpr ⟨by grind,
          fun v hv => by have := h v hv; grind⟩,
          .inr ⟨a, List.mem_cons_self, .inr (by grind)⟩⟩

/-- The finite set is not contained in the graph of any affine function.
For a no-five cap this holds on every restriction with at least five vertices. -/
def Nonflat (s : List V) (x y : V → R) : Prop :=
  ∀ m b : R, ∃ v ∈ s, y v ≠ m * x v + b

/-- A common affine subtraction and vertical dilation, nondegenerate at the chosen anchors. -/
structure Normal (s : List V) (x y : V → R) (a c : V) (Y : V → R) : Prop where
  bounded : ∀ v ∈ s, Box 1 (Y v)
  zeroA : Y a = 0
  zeroC : Y c = 0
  unit : ∃ v ∈ s, Y v = 1 ∨ Y v = -1
  chart : ∃ m b r : R, 0 < r ∧ ∀ v, Y v * r = y v - (m * x v + b)

theorem normalize {s : List V} {x y : V → R} {a c : V} (h : Nonflat s x y)
    (hac : x a ≠ x c) : ∃ Y, Normal s x y a c Y := by
  let m := (y c - y a)/(x c - x a)
  let b := y a - m*x a
  let f := fun v => y v - (m*x v+b)
  have hid : m*(x c-x a)=y c-y a := Field.div_mul_cancel (by grind)
  have ha : f a = 0 := by unfold f b; grind
  have hc : f c = 0 := by unfold f b; grind
  obtain ⟨r,hr,hmax,hu⟩ := max_abs s f
  have hr' : 0 < r := by
    obtain ⟨v,hv,hne⟩ := h m b
    have hbound := hmax v hv
    unfold Box f at hbound
    grind
  let Y := fun v => f v / r
  have hY (v : V) : Y v * r = f v := Field.div_mul_cancel (by grind)
  have hcancel (a b : R) (he : a * r = b * r) : a = b := by
    have h₁ := OrderedRing.mul_lt_mul_of_pos_right (a := a) (b := b) (c := r)
    have h₂ := OrderedRing.mul_lt_mul_of_pos_right (a := b) (b := a) (c := r)
    grind
  refine ⟨Y, fun v hv => div_bound hr' (hmax v hv), ?_, ?_, ?_, ⟨m,b,r,hr',hY⟩⟩
  · apply hcancel
    rw [hY,ha]
    grind
  · apply hcancel
    rw [hY,hc]
    grind
  · rcases hu with he | ⟨v,hv,he | he⟩
    · grind
    · exact ⟨v,hv,.inl (hcancel _ _ (by rw [hY,he]; grind))⟩
    · exact ⟨v,hv,.inr (hcancel _ _ (by rw [hY,he]; grind))⟩

/-- A forbidden positive distance interval. -/
private def InBand (h x : R) : Prop := h < x ∧ x ≤ 100*h

private theorem empty_band (n : Nat) (r : R) (hr : 0 < r)
    (s : List R) (hs : s.length ≤ n) :
    ∃ h, r ≤ h ∧ h ≤ 100^n*r ∧ ∀ x ∈ s, ¬ InBand h x := by
  induction n generalizing r s with
  | zero =>
    have he : s = [] := List.eq_nil_of_length_eq_zero (by omega)
    refine ⟨r, by grind, ?_, ?_⟩
    · grind
    · rw [he]
      simp
  | succ n ih =>
    have h100 : 0 < 100*r := by grind
    have hr100 : r ≤ 100*r := by grind
    have hid : (100:R)^(n+1)*r = 100^n*(100*r) := by grind
    by_cases he : ∃ x ∈ s, InBand r x
    · obtain ⟨x,hx,hb⟩ := he
      obtain ⟨u,v,rfl⟩ := List.append_of_mem hx
      have hv : (u ++ v).length ≤ n := by simp at hs ⊢; omega
      obtain ⟨h,hh,hu,hno⟩ := ih _ h100 (u ++ v) hv
      refine ⟨h, by grind, by rw [hid]; exact hu, ?_⟩
      intro y hy
      by_cases hyx : y = x
      · unfold InBand at *
        grind
      · exact hno y (by simp at hy ⊢; grind)
    · obtain ⟨h,hh,hu,_⟩ := ih _ h100 [] (by simp)
      exact ⟨r, by grind, by grind, fun x hx hb => he ⟨x,hx,hb⟩⟩

/-- List of directed differences. Duplicates are intentional. -/
def differences (s : List V) (Y : V → R) : List R :=
  s.flatMap fun a => s.map fun b => Y a - Y b

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
private theorem diff_len (s : List V) (Y : V → R) :
    (differences s Y).length = s.length*s.length := by
  have h (t : List V) :
      (t.flatMap fun a => s.map fun b => Y a - Y b).length = t.length*s.length := by
    induction t with
    | nil => simp
    | cons a t ih => simp [ih,Nat.succ_mul,Nat.add_comm]
  exact h s

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
private theorem diff_mem {s : List V} (Y : V → R) {a b : V} (ha : a ∈ s) (hb : b ∈ s) :
    Y a - Y b ∈ differences s Y :=
  List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨b,hb,rfl⟩⟩

/-- The label relation on the actual vertices of the chart. -/
def Same (Y : V → R) (h : R) (a b : V) : Prop := Box h (Y a - Y b)

/-- Uniform dichotomy, simultaneously for all vertex pairs. -/
def Gap (s : List V) (Y : V → R) (h : R) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, Same Y h a b ∨ Y b + 100*h < Y a ∨ Y a + 100*h < Y b

theorem gap_exists (s : List V) (Y : V → R) {r : R} (hr : 0 < r)
    (hs : 100^(s.length*s.length)*r < 1) :
    ∃ h, r ≤ h ∧ h < 1 ∧ Gap s Y h := by
  obtain ⟨h,lo,hi,hg⟩ := empty_band (s.length*s.length) r hr
    (differences s Y) (Nat.le_of_eq (diff_len s Y))
  refine ⟨h,lo,by grind,?_⟩
  intro a ha b hb
  have h₁ := hg _ (diff_mem Y ha hb)
  have h₂ := hg _ (diff_mem Y hb ha)
  unfold Same Box InBand at *
  grind

theorem Gap.trans {s : List V} {Y : V → R} {h : R} (hg : Gap s Y h) (hp : 0 < h)
    {a b c : V} (ha : a ∈ s) (hc : c ∈ s)
    (hab : Same Y h a b) (hbc : Same Y h b c) : Same Y h a c := by
  have hf := hg a ha c hc
  unfold Same Box at hab hbc hf ⊢
  grind

theorem Same.symm {Y : V → R} {h : R} {a b : V} (he : Same Y h a b) : Same Y h b a := by
  unfold Same Box at he ⊢
  grind

/-- Actual affine four-point incidence with the two prescribed orders.
Any affine line meeting two disjoint abscissa clusters is nonvertical. -/
structure Four (s : List V) (x y : V → R) (ε : R) (a b c d : V) : Prop where
  ha : a ∈ s
  hb : b ∈ s
  hc : c ∈ s
  hd : d ∈ s
  xa : Box ε (x a)
  xb : Box ε (x b)
  xc : Box ε (x c - 1)
  xd : Box ε (x d - 1)
  left : x a < x b
  right : x c < x d
  incidence : ∃ m k : R, y a = m*x a+k ∧ y b = m*x b+k ∧
      y c = m*x c+k ∧ y d = m*x d+k

/-- Common slope identity on three differences. -/
def Slope (x Y : V → R) (a b c d : V) (M : R) : Prop :=
  Y b - Y a = M * (x b - x a) ∧ Y d - Y c = M * (x d - x c) ∧
  Y c - Y a = M * (x c - x a)

private theorem cancel_right {r x y : R} (hr : 0 < r) (h : x * r = y * r) : x = y := by
  have h₁ := OrderedRing.mul_lt_mul_of_pos_right (a := x) (b := y) (c := r)
  have h₂ := OrderedRing.mul_lt_mul_of_pos_right (a := y) (b := x) (c := r)
  grind

variable {s : List V} {x y Y : V → R} {ε h : R} {i j a b c d : V}

theorem Normal.slope (hn : Normal s x y i j Y) (he : Four s x y ε a b c d) :
    ∃ M, Slope x Y a b c d M := by
  obtain ⟨m,k,r,hr,hc⟩ := hn.chart
  obtain ⟨M,l,ha,hb,hc',hd⟩ := he.incidence
  let t := (M-m)/r
  have ht : t*r=M-m := Field.div_mul_cancel (by grind)
  have eq (u v : V) (hu : y u = M*x u+l) (hv : y v = M*x v+l) :
      Y u-Y v = t*(x u-x v) := by
    apply cancel_right hr
    have h₁ := hc u
    have h₂ := hc v
    grind
  exact ⟨t,eq b a hb ha,eq d c hd hc',eq c a hc' ha⟩

theorem Normal.slope_estimates (hn : Normal s x y i j Y) (he : Four s x y ε a b c d)
    (heps : 8*ε < 1) :
    ∃ M, Slope x Y a b c d M ∧ Box (8*ε) (Y b-Y a) ∧
      Box (8*ε) (Y d-Y c) ∧ Box (8*ε) (M - (Y c-Y a)) := by
  obtain ⟨M,hM⟩ := hn.slope he
  have xa := he.xa
  have xb := he.xb
  have xc := he.xc
  have xd := he.xd
  have ya := hn.bounded _ he.ha
  have yc := hn.bounded _ he.hc
  have hid := hM.2.2
  unfold Box at xa xb xc xd ya yc
  have hp : 0 < x c-x a := by grind
  have hbound : Box 4 M := by
    have hlo := OrderedRing.mul_lt_mul_of_pos_right (a := M) (b := -4) (c := x c-x a)
    have hhi := OrderedRing.mul_lt_mul_of_pos_right (a := 4) (b := M) (c := x c-x a)
    unfold Box
    grind
  have h₁ := box_product hbound (show Box (2*ε) (x b-x a) by unfold Box; grind)
  have h₂ := box_product hbound (show Box (2*ε) (x d-x c) by unfold Box; grind)
  have h₃ := box_product hbound (show Box (2*ε) (1-(x c-x a)) by unfold Box; grind)
  refine ⟨M,hM,?_⟩
  rw [hM.1,hM.2.1]
  unfold Box at h₁ h₂ h₃ ⊢
  grind

theorem Normal.edge_match (hn : Normal s x y i j Y) (he : Four s x y ε a b c d)
    (hr : 8*ε ≤ h) (hs : h < 1) : Same Y h a b ∧ Same Y h c d := by
  obtain ⟨_,_,h₁,h₂,_⟩ := hn.slope_estimates he (by grind)
  unfold Same
  unfold Box at h₁ h₂ ⊢
  grind

theorem Normal.center (hn : Normal s x y i j Y) (he : Four s x y ε a b c d)
    (hr : 8*ε ≤ h) (hs : h < 1)
    {u v : V} (hu : Same Y h a u) (hv : Same Y h c v) :
    ∃ M, Slope x Y a b c d M ∧ Box (3*h) (M - (Y v - Y u)) := by
  obtain ⟨M,hM,_,_,hb⟩ := hn.slope_estimates he (by grind)
  refine ⟨M,hM,?_⟩
  unfold Same at hu hv
  unfold Box at hu hv hb ⊢
  grind

variable {E : V → V → V → V → Prop}

/-- A real or ordered-field ranking of both prescribed pairs, on a whole block. -/
def Ascends (E : V → V → V → V → Prop) (rel : V → V → Prop) (u v : V) (f : V → R) :
    Prop :=
  ∀ a b c d, E a b c d → rel a u → rel c v → f a < f b ∧ f c < f d

/-- A common ranking of two blocks with opposite strict signs. -/
def Opposite (R : Type) [Field R] [LT R] (E : V → V → V → V → Prop)
    (rel : V → V → Prop) (u v u' v' : V) : Prop :=
  ∃ f : V → R, Ascends E rel u v f ∧ Ascends E rel u' v' (fun a => -f a)

theorem Opposite.symm {rel : V → V → Prop} {u v u' v' : V}
    (ho : Opposite R E rel u v u' v') : Opposite R E rel u' v' u v := by
  obtain ⟨f,h₁,h₂⟩ := ho
  refine ⟨fun a => -f a,h₂,?_⟩
  intro a b c d he ha hc
  have h := h₁ a b c d he ha hc
  grind

private theorem rise {M t : R} (he : Four s x y ε a b c d)
    (hM : Slope x Y a b c d M) (hlt : M < t) :
    t*x a-Y a < t*x b-Y b ∧ t*x c-Y c < t*x d-Y d := by
  have h₁ := OrderedRing.mul_lt_mul_of_pos_right hlt (show 0 < x b-x a by have := he.left; grind)
  have h₂ := OrderedRing.mul_lt_mul_of_pos_right hlt (show 0 < x d-x c by have := he.right; grind)
  unfold Slope at hM
  grind

private theorem fall {M t : R} (he : Four s x y ε a b c d)
    (hM : Slope x Y a b c d M) (hlt : t < M) :
    -(t*x a-Y a) < -(t*x b-Y b) ∧ -(t*x c-Y c) < -(t*x d-Y d) := by
  have h₁ := OrderedRing.mul_lt_mul_of_pos_right hlt (show 0 < x b-x a by have := he.left; grind)
  have h₂ := OrderedRing.mul_lt_mul_of_pos_right hlt (show 0 < x d-x c by have := he.right; grind)
  unfold Slope at hM
  grind

/-- A slope threshold usable simultaneously on every edge in both blocks. -/
theorem Normal.opposite_of_sep (hn : Normal s x y i j Y)
    (he : ∀ a b c d, E a b c d → Four s x y ε a b c d)
    (hp : 0 < h) (hr : 8*ε ≤ h) (hs : h < 1)
    {u v u' v' : V} (hsep : Y v - Y u + 8*h < Y v' - Y u') :
    Opposite R E (Same Y h) u v u' v' := by
  let t := Y v - Y u + 4*h
  refine ⟨fun a => t*x a-Y a, ?_, ?_⟩
  · intro a b c d hE ha hc
    have h₀ := he a b c d hE
    obtain ⟨M,hM,hc₁⟩ := hn.center h₀ hr hs ha hc
    apply rise h₀ hM
    unfold Box at hc₁
    unfold t
    grind
  · intro a b c d hE ha hc
    have h₀ := he a b c d hE
    obtain ⟨M,hM,hc₁⟩ := hn.center h₀ hr hs ha hc
    apply fall h₀ hM
    unfold Box at hc₁
    unfold t
    grind

theorem Normal.opposite (hn : Normal s x y i j Y)
    (he : ∀ a b c d, E a b c d → Four s x y ε a b c d)
    (hp : 0 < h) (hr : 8*ε ≤ h) (hs : h < 1) (hg : Gap s Y h)
    {u v u' v' : V} (hu : u ∈ s) (hv : v ∈ s) (hu' : u' ∈ s) (hv' : v' ∈ s)
    (hdiff : (Same Y h u u' ∧ ¬ Same Y h v v') ∨
      (¬ Same Y h u u' ∧ Same Y h v v')) :
    Opposite R E (Same Y h) u v u' v' := by
  have h₁ := hg u hu u' hu'
  have h₂ := hg v hv v' hv'
  have sep : Y v - Y u + 8*h < Y v' - Y u' ∨ Y v' - Y u' + 8*h < Y v - Y u := by
    unfold Same Box at h₁ h₂ hdiff
    grind
  rcases sep with h | h
  · exact hn.opposite_of_sep he hp hr hs h
  · exact (hn.opposite_of_sep he hp hr hs h).symm

inductive Role where
  | A | B | C | D
deriving DecidableEq

def Positioned (r : V → Role) (a b c d : V) : Prop :=
  r a = .A ∧ r b = .B ∧ r c = .C ∧ r d = .D

private theorem different_labels {role : V → Role}
    (hn : Normal s x y a c Y) (he : Four s x y ε a b c d) (hr : Positioned role a b c d)
    (hp : 0 < h) (hε : 8*ε ≤ h) (hs : h < 1) (hg : Gap s Y h) :
    ∃ p ∈ s, ∃ q ∈ s, role p = role q ∧ ¬Same Y h p q := by
  obtain ⟨v,hv,hu⟩ := hn.unit
  obtain ⟨ha,hc⟩ := hn.edge_match he hε hs
  have hna : ¬ Same Y h v a := by
    have := hn.zeroA
    unfold Same Box
    grind
  have hnc : ¬ Same Y h v c := by
    have := hn.zeroC
    unfold Same Box
    grind
  obtain ⟨ra,rb,rc,rd⟩ := hr
  refine ⟨v,hv,?_⟩
  cases hrole : role v with
  | A => exact ⟨a,he.ha,by grind,hna⟩
  | B => exact ⟨b,he.hb,by grind,fun h₁ => hna (hg.trans hp hv he.ha h₁ ha.symm)⟩
  | C => exact ⟨c,he.hc,by grind,hnc⟩
  | D => exact ⟨d,he.hd,by grind,fun h₁ => hnc (hg.trans hp hv he.hc h₁ hc.symm)⟩

/-- Finite combinatorial conclusion. Labels are equivalence classes on s;
there need not be globally separated x-coordinates inside a role. -/
structure Split (R : Type) [Field R] [LT R] (s : List V) (role : V → Role)
    (E : V → V → V → V → Prop) (rel : V → V → Prop) : Prop where
  refl : ∀ p ∈ s, rel p p
  symm : ∀ p ∈ s, ∀ q ∈ s, rel p q → rel q p
  trans : ∀ p ∈ s, ∀ q ∈ s, ∀ r ∈ s, rel p q → rel q r → rel p r
  nontrivial : ∃ p ∈ s, ∃ q ∈ s, role p = role q ∧ ¬rel p q
  matched : ∀ a b c d, E a b c d → rel a b ∧ rel c d
  opp : ∀ u ∈ s, ∀ v ∈ s, ∀ u' ∈ s, ∀ v' ∈ s,
    ((rel u u' ∧ ¬rel v v') ∨ (¬rel u u' ∧ rel v v')) → Opposite R E rel u v u' v'

/-- A finite geometric split on any nonflat restriction. The input
x-coordinates are clustered about 0,0,1,1 with possibly arbitrarily
small positive in-pair gaps. All normalized residuals and all label
comparisons use one common chart. -/
theorem split_of_nonflat (s : List V) (x y : V → R) (role : V → Role)
    (E : V → V → V → V → Prop) (ε : R)
    (ho : 0 < ε) (heps : 100^(s.length*s.length)*(8*ε) < 1)
    (hn : Nonflat s x y) (hE : ∃ a b c d, E a b c d)
    (hI : ∀ a b c d, E a b c d → Four s x y ε a b c d)
    (hR : ∀ a b c d, E a b c d → Positioned role a b c d) :
    ∃ Y : V → R, ∃ h, 8*ε ≤ h ∧ h < 1 ∧ Gap s Y h ∧ Split R s role E (Same Y h) := by
  obtain ⟨a,b,c,d,he⟩ := hE
  have hfour := hI _ _ _ _ he
  have hpos : 0 < 8*ε := by grind
  have hsmall : 8*ε < 1 := by
    obtain ⟨_,hl,hu,_⟩ := gap_exists s y hpos heps
    grind
  have hne : x a ≠ x c := by
    have ha := hfour.xa
    have hc := hfour.xc
    unfold Box at ha hc
    grind
  obtain ⟨Y,hy⟩ := normalize hn hne
  obtain ⟨h,hl,hu,hg⟩ := gap_exists s Y hpos heps
  have hp : 0 < h := by grind
  refine ⟨Y,h,hl,hu,hg,?_,?_,?_,?_,?_,?_⟩
  · intro p _
    unfold Same Box
    grind
  · exact fun _ _ _ _ h => h.symm
  · exact fun _ hv _ _ _ hw => hg.trans hp hv hw
  · exact different_labels hy hfour (hR a b c d he) hp hl hu hg
  · exact fun a b c d he => hy.edge_match (hI a b c d he) hl hu
  · exact fun _ h₁ _ h₂ _ h₃ _ h₄ => hy.opposite hI hp hl hu hg h₁ h₂ h₃ h₄

/-- The only part of no-five needed is the cap on nonvertical graphs.
The short witness lists need not be subsets of s. -/
def Cap (s : List V) (x y : V → R) : Prop :=
  ∀ m k : R, ∃ l : List V, l.length ≤ 4 ∧ ∀ v ∈ s, y v = m*x v+k → v ∈ l

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem Cap.nonflat {t : List V} (hc : Cap s x y) (ht : t ⊆ s) (hd : t.Nodup)
    (hl : 5 ≤ t.length) : Nonflat t x y := by
  intro m k
  obtain ⟨l,hn,hg⟩ := hc m k
  apply Classical.byContradiction
  intro h
  have hl' : t ⊆ l := by
    intro v hv
    apply hg v (ht hv)
    exact Classical.byContradiction fun h' => h ⟨v,hv,h'⟩
  have hlen := hd.length_le_of_subset hl'
  omega

private theorem power_le {n m : Nat} {r : R} (hr : 0 < r) (h : n ≤ m) :
    100^n*r ≤ 100^m*r := by
  induction m generalizing n r with
  | zero =>
    have : n = 0 := by omega
    rw [this]
    grind
  | succ m ih =>
    have hid : (100:R)^(m+1)*r = 100^m*(100*r) := by grind
    cases n with
    | zero =>
      have h₁ := ih (n := 0) (by grind : 0 < 100*r) (by omega)
      grind
    | succ n =>
      have h₁ := ih (n := n) (by grind : 0 < 100*r) (by omega)
      have hid' : (100:R)^(n+1)*r = 100^n*(100*r) := by grind
      grind

/-- A restriction of vertices and/or edges; isolated vertices are allowed. -/
def Restricts (s : List V) (E F : V → V → V → V → Prop) : Prop :=
  ∀ a b c d, F a b c d → a ∈ s ∧ b ∈ s ∧ c ∈ s ∧ d ∈ s ∧ E a b c d

/-- The geometric hypotheses on the input suffice for the finite split on
every later restriction with an edge and at least five distinct vertices. -/
theorem hereditary_split (s : List V) (x y : V → R) (role : V → Role)
    (E : V → V → V → V → Prop) (ε : R)
    (ho : 0 < ε) (heps : 100^(s.length*s.length)*(8*ε) < 1)
    (hcap : Cap s x y)
    (hI : ∀ a b c d, E a b c d → Four s x y ε a b c d)
    (hR : ∀ a b c d, E a b c d → Positioned role a b c d)
    (t : List V) (ht : t ⊆ s) (hd : t.Nodup) (hl : 5 ≤ t.length)
    (F : V → V → V → V → Prop) (hf : Restricts t E F)
    (hF : ∃ a b c d, F a b c d) :
    ∃ rel, Split R t role F rel := by
  have hle := hd.length_le_of_subset ht
  have hmul := Nat.mul_le_mul hle hle
  have hp := power_le (r := 8*ε) (by grind) hmul
  have hi (a b c d : V) (he : F a b c d) : Four t x y ε a b c d := by
    obtain ⟨ha,hb,hc,hd,hei⟩ := hf a b c d he
    have h := hI a b c d hei
    exact ⟨ha,hb,hc,hd,h.xa,h.xb,h.xc,h.xd,h.left,h.right,h.incidence⟩
  have hr (a b c d : V) (he : F a b c d) : Positioned role a b c d :=
    hR a b c d (hf a b c d he).2.2.2.2
  obtain ⟨Y,r,_,_,_,hs⟩ := split_of_nonflat t x y role F ε ho
    (by grind) (hcap.nonflat ht hd hl) hF hi hr
  exact ⟨Same Y r,hs⟩

/-! A single projective chart for the 2+1+1 to 2+2 reduction. -/

def projX (x : V → R) (z t : R) (v : V) : R := (x v-z)/(x v-z+t)
def projY (x y : V → R) (z t : R) (v : V) : R := y v/(x v-z+t)

private theorem cancel_ne {r a b : R} (hr : r ≠ 0) (h : a*r = b*r) : a = b := by
  have hinv := Field.mul_inv_cancel hr
  have hmul := congrArg (fun y => y * r⁻¹) h
  grind

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem Cap.project (hc : Cap s x y) {z t : R} (h : ∀ v ∈ s, x v-z+t ≠ 0) :
    Cap s (projX x z t) (projY x y z t) := by
  intro m b
  obtain ⟨l,hl,hl'⟩ := hc (m+b) (b*t-(m+b)*z)
  refine ⟨l,hl,?_⟩
  intro v hv hy
  have hx' : projX x z t v * (x v-z+t) = x v-z := Field.div_mul_cancel (h v hv)
  have hy' : projY x y z t v * (x v-z+t) = y v := Field.div_mul_cancel (h v hv)
  have hm := congrArg (fun w => w * (x v-z+t)) hy
  apply hl' v hv
  grind

/-- Every affine graph is carried into one affine graph on the whole selected set. -/
theorem project_graph (s : List V) (x y : V → R) {z t : R} (ht : 0 < t)
    (h : ∀ v ∈ s, x v-z+t ≠ 0) (m b : R) :
    ∃ M B : R, ∀ v ∈ s, y v = m*x v+b →
      projY x y z t v = M*projX x z t v+B := by
  let B := (m*z+b)/t
  have hid : B*t = m*z+b := Field.div_mul_cancel (by grind)
  refine ⟨m-B,B,?_⟩
  intro v hv hy
  have hx' : projX x z t v * (x v-z+t) = x v-z := Field.div_mul_cancel (h v hv)
  have hy' : projY x y z t v * (x v-z+t) = y v := Field.div_mul_cancel (h v hv)
  apply cancel_ne (h v hv)
  grind

theorem project_injective_x {z t : R} (ht : 0 < t)
    (h : ∀ v ∈ s, x v-z+t ≠ 0) (ha : a ∈ s) (hb : b ∈ s)
    (he : projX x z t a = projX x z t b) : x a = x b := by
  have ha' : projX x z t a * (x a-z+t) = x a-z := Field.div_mul_cancel (h a ha)
  have hb' : projX x z t b * (x b-z+t) = x b-z := Field.div_mul_cancel (h b hb)
  apply cancel_right ht
  grind

private theorem avoid_list (s : List R) {a b : R} (h : a < b) :
    ∃ t, a < t ∧ t < b ∧ t ∉ s := by
  induction s generalizing b with
  | nil =>
    let t := (a+b)/2
    have hid : t*2=a+b := Field.div_mul_cancel (by grind)
    exact ⟨t,by grind,by grind,by simp⟩
  | cons x s ih =>
    by_cases hx : a < x ∧ x < b
    · obtain ⟨t,ha,hb,hn⟩ := ih hx.1
      exact ⟨t,ha,by grind,by simp; grind⟩
    · obtain ⟨t,ha,hb,hn⟩ := ih h
      exact ⟨t,ha,hb,by simp; grind⟩

private theorem box_ratio {a b ε x : R} (hb : 0 < b) (hx : x*b=a)
    (ha : Box (ε*b) a) : Box ε x := by
  have h₁ := OrderedRing.mul_lt_mul_of_pos_right (a := x) (b := -ε) (c := b)
  have h₂ := OrderedRing.mul_lt_mul_of_pos_right (a := ε) (b := x) (c := b)
  unfold Box at ha ⊢
  grind

/-- Uniform inner width, independent of the cap and the chosen center. -/
def width (H ε : R) : R := H*ε/8*ε/4

/-- Two cluster windows can be specified without any comparison among points
inside the far cluster. The pole is avoided simultaneously at all vertices. -/
theorem project_clusters (s : List V) (x : V → R) (z H ε : R)
    (hH : 0 < H) (hp : 0 < ε) (hε : ε ≤ 1) :
    0 < width H ε ∧ ∃ t : R, 0 < t ∧ (∀ v ∈ s, x v-z+t ≠ 0) ∧
      (∀ v ∈ s, Box (width H ε) (x v-z) → Box ε (projX x z t v)) ∧
      (∀ v ∈ s, (x v-z ≤ -H ∨ H ≤ x v-z) → Box ε (projX x z t v-1)) := by
  let q := H*ε/8
  let η := q*ε/4
  have hq : q*8 = H*ε := Field.div_mul_cancel (by grind)
  have hη : η*4 = q*ε := Field.div_mul_cancel (by grind)
  have hpq : 0 < q := by have := OrderedRing.mul_pos hH hp; grind
  have hpη : 0 < η := by have := OrderedRing.mul_pos hpq hp; grind
  have hq₁ := OrderedRing.mul_le_mul_of_nonneg_left hε (by grind : 0 ≤ H)
  have hη₁ := OrderedRing.mul_le_mul_of_nonneg_left hε (by grind : 0 ≤ q)
  obtain ⟨t,ht₁,ht₂,hd⟩ := avoid_list (s.map fun v => z-x v) (by grind : q < 2*q)
  have hne : ∀ v ∈ s, x v-z+t ≠ 0 := by
    intro v hv he
    exact hd (List.mem_map.mpr ⟨v,hv,by grind⟩)
  refine ⟨hpη,t,by grind,hne,?_,?_⟩
  · intro v hv h
    change Box η (x v-z) at h
    have hid : projX x z t v * (x v-z+t) = x v-z := Field.div_mul_cancel (hne v hv)
    unfold Box at h
    have hm := OrderedRing.mul_le_mul_of_nonneg_right
      (by grind : q ≤ 2*(x v-z+t)) (by grind : 0 ≤ ε)
    apply box_ratio (by grind : 0 < x v-z+t) hid
    unfold Box
    grind
  · intro v hv h
    have hid : projX x z t v * (x v-z+t) = x v-z := Field.div_mul_cancel (hne v hv)
    rcases h with h | h
    · have hm := OrderedRing.mul_le_mul_of_nonneg_right
        (by grind : H ≤ 2*(-(x v-z+t))) (by grind : 0 ≤ ε)
      apply box_ratio (a := t) (by grind : 0 < -(x v-z+t)) (by grind)
      unfold Box
      grind
    · have hm := OrderedRing.mul_le_mul_of_nonneg_right
        (by grind : H ≤ 2*(x v-z+t)) (by grind : 0 ≤ ε)
      apply box_ratio (a := -t) (by grind : 0 < x v-z+t) (by grind)
      unfold Box
      grind

/-- An unordered cluster incidence in the input. The far pair need not
be close to each other, nor on the same side of z. -/
structure Wide (s : List V) (x y : V → R) (z H η : R) (a b c d : V) : Prop where
  ha : a ∈ s
  hb : b ∈ s
  hc : c ∈ s
  hd : d ∈ s
  xa : Box η (x a-z)
  xb : Box η (x b-z)
  xc : x c-z ≤ -H ∨ H ≤ x c-z
  xd : x d-z ≤ -H ∨ H ≤ x d-z
  left : x a ≠ x b
  right : x c ≠ x d
  incidence : ∃ m k : R, y a = m*x a+k ∧ y b = m*x b+k ∧
      y c = m*x c+k ∧ y d = m*x d+k

/-- The four options are per-edge names for the two unordered pairs.
Part selection, if not already coherent, must be applied afterwards. -/
def Reorders (s : List V) (x y : V → R) (ε : R) (a b c d : V) : Prop :=
  Four s x y ε a b c d ∨ Four s x y ε b a c d ∨
  Four s x y ε a b d c ∨ Four s x y ε b a d c

/-- One projectivity preserves the cap and sends every designated wide
incidence to an ordered pair of near-zero points and an ordered pair of
near-one points, allowing the pairwise renaming explicitly displayed above. -/
theorem project_all (s : List V) (x y : V → R) (z H ε : R)
    (hcap : Cap s x y) (hH : 0 < H) (hp : 0 < ε) (hε : ε ≤ 1) :
    0 < width H ε ∧ ∃ t : R, 0 < t ∧ (∀ v ∈ s, x v-z+t ≠ 0) ∧
      Cap s (projX x z t) (projY x y z t) ∧
      ∀ a b c d, Wide s x y z H (width H ε) a b c d →
        Reorders s (projX x z t) (projY x y z t) ε a b c d := by
  obtain ⟨hη,t,ht,hne,h₁,h₂⟩ := project_clusters s x z H ε hH hp hε
  refine ⟨hη,t,ht,hne,hcap.project hne,?_⟩
  intro a b c d he
  have ha := h₁ a he.ha he.xa
  have hb := h₁ b he.hb he.xb
  have hc := h₂ c he.hc he.xc
  have hd := h₂ d he.hd he.xd
  obtain ⟨m,k,ga,gb,gc,gd⟩ := he.incidence
  obtain ⟨M,K,hg⟩ := project_graph s x y ht hne m k
  have hga := hg a he.ha ga
  have hgb := hg b he.hb gb
  have hgc := hg c he.hc gc
  have hgd := hg d he.hd gd
  have hab : projX x z t a ≠ projX x z t b :=
    fun hz => he.left (project_injective_x ht hne he.ha he.hb hz)
  have hcd : projX x z t c ≠ projX x z t d :=
    fun hz => he.right (project_injective_x ht hne he.hc he.hd hz)
  unfold Reorders
  by_cases hl : projX x z t a < projX x z t b
  · by_cases hr : projX x z t c < projX x z t d
    · exact .inl ⟨he.ha,he.hb,he.hc,he.hd,ha,hb,hc,hd,hl,hr,M,K,hga,hgb,hgc,hgd⟩
    · exact .inr (.inr (.inl
        ⟨he.ha,he.hb,he.hd,he.hc,ha,hb,hd,hc,hl,by grind,M,K,hga,hgb,hgd,hgc⟩))
  · by_cases hr : projX x z t c < projX x z t d
    · exact .inr (.inl
        ⟨he.hb,he.ha,he.hc,he.hd,hb,ha,hc,hd,by grind,hr,M,K,hgb,hga,hgc,hgd⟩)
    · exact .inr (.inr (.inr
        ⟨he.hb,he.ha,he.hd,he.hc,hb,ha,hd,hc,by grind,by grind,M,K,hgb,hga,hgd,hgc⟩))

end CapChart101

#print axioms CapChart101.normalize
#print axioms CapChart101.gap_exists
#print axioms CapChart101.Normal.slope_estimates
#print axioms CapChart101.Normal.opposite
#print axioms CapChart101.split_of_nonflat
#print axioms CapChart101.Cap.nonflat
#print axioms CapChart101.hereditary_split
#print axioms CapChart101.Cap.project
#print axioms CapChart101.project_graph
#print axioms CapChart101.project_injective_x
#print axioms CapChart101.project_clusters
#print axioms CapChart101.project_all
