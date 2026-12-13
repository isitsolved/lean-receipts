import CapRoles101

/-!
# Finite weighted opposite-order obstruction

The test rank is the lower cumulative mass of the A slot only. The far
block has strictly positive expected rank gap by pair uniqueness; the
reverse block has nonpositive expected gap pointwise. No equidistribution,
analytic estimates, limits, or external combinatorics are used.
-/

namespace CapRank101
open Lean.Grind CapRoles101 CapChart101

variable {R V W I : Type} [Field R]

def mass (l : List V) (f : V → R) : R := (l.map f).sum

theorem mass_nil (f : V → R) : mass [] f = 0 := by simp [mass]

theorem mass_cons (l : List V) (x : V) (f : V → R) :
    mass (x::l) f = f x + mass l f := by simp [mass]

theorem mass_zero (l : List V) : mass l (fun _ => (0:R)) = 0 := by
  induction l with
  | nil => exact mass_nil _
  | cons x l ih => rw [mass_cons,ih]; grind

theorem mass_add (l : List V) (f g : V → R) :
    mass l (fun x => f x+g x) = mass l f+mass l g := by
  induction l with
  | nil => simp only [mass_nil]; grind
  | cons x l ih => rw [mass_cons,mass_cons,mass_cons,ih]; grind

theorem mass_sub (l : List V) (f g : V → R) :
    mass l (fun x => f x-g x) = mass l f-mass l g := by
  induction l with
  | nil => simp only [mass_nil]; grind
  | cons x l ih => rw [mass_cons,mass_cons,mass_cons,ih]; grind

theorem mass_mul (l : List V) (a : R) (f : V → R) :
    mass l (fun x => a*f x) = a*mass l f := by
  induction l with
  | nil => simp only [mass_nil]; grind
  | cons x l ih => rw [mass_cons,mass_cons,ih]; grind

theorem mass_mul_right (l : List V) (a : R) (f : V → R) :
    mass l (fun x => f x*a) = mass l f*a := by
  induction l with
  | nil => simp only [mass_nil]; grind
  | cons x l ih => rw [mass_cons,mass_cons,ih]; grind

theorem mass_congr (l : List V) {f g : V → R} (h : ∀ x ∈ l, f x = g x) :
    mass l f = mass l g := by
  have he := List.map_congr_left h
  exact congrArg List.sum he

theorem mass_append (l l' : List V) (f : V → R) :
    mass (l++l') f = mass l f + mass l' f := by
  induction l with
  | nil => rw [List.nil_append,mass_nil]; grind
  | cons x l ih => rw [List.cons_append,mass_cons,mass_cons,ih]; grind

def cart (a b : List V) : List (V × V) := b.flatMap fun y => a.map fun x => (x,y)

theorem cart_mem {x y : V} {a b : List V} (hx : x ∈ a) (hy : y ∈ b) :
    (x,y) ∈ cart a b :=
  List.mem_flatMap.mpr ⟨y,hy,List.mem_map.mpr ⟨x,hx,rfl⟩⟩

theorem mass_cart (a b : List V) (f : V × V → R) :
    mass (cart a b) f = mass b (fun y => mass a (fun x => f (x,y))) := by
  induction b with
  | nil => simp [cart,mass]
  | cons y b ih =>
    have he : cart a (y::b) = (a.map fun x => (x,y)) ++ cart a b := by simp [cart]
    rw [he,mass_append,mass_cons,ih]
    simp [mass,List.map_map,Function.comp_def]

variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]

theorem sq_nonneg (x : R) : 0 ≤ x*x := by
  by_cases hx : 0 ≤ x
  · exact OrderedRing.mul_nonneg hx hx
  · have h := OrderedRing.mul_nonneg (by grind : 0 ≤ -x) (by grind : 0 ≤ -x)
    grind

theorem mass_le (l : List V) {f g : V → R} (h : ∀ x ∈ l, f x ≤ g x) :
    mass l f ≤ mass l g := by
  induction l with
  | nil => rw [mass_nil,mass_nil]; grind
  | cons x l ih =>
    rw [List.forall_mem_cons] at h
    have he := ih h.2
    rw [mass_cons,mass_cons]
    grind

theorem mass_nonneg (l : List V) {f : V → R} (h : ∀ x ∈ l, 0 ≤ f x) :
    0 ≤ mass l f := by
  have he := mass_le l (f := fun _ => 0) (g := f) h
  rw [mass_zero] at he
  exact he

/-- An injection into a target list need not preserve ordering. -/
theorem mass_inj (es : List I) (s : List V) (p : I → V) (f : V → R)
    (hf : ∀ v, 0 ≤ f v) (hd : es.Nodup)
    (hs : ∀ e ∈ es, p e ∈ s)
    (hi : ∀ e ∈ es, ∀ e' ∈ es, p e = p e' → e=e') :
    mass es (fun e => f (p e)) ≤ mass s f := by
  induction es generalizing s with
  | nil => rw [mass_nil]; exact mass_nonneg _ (fun v _ => hf v)
  | cons e es ih =>
    rw [List.nodup_cons] at hd
    obtain ⟨a,b,rfl⟩ := List.append_of_mem (hs e List.mem_cons_self)
    have hs' (u : I) (hu : u ∈ es) : p u ∈ a++b := by
      have hu' := List.mem_cons_of_mem e hu
      have hne : p u ≠ p e := by
        intro he
        have heu := hi u hu' e List.mem_cons_self he
        exact hd.1 (heu ▸ hu)
      have hm := hs u hu'
      simp at hm ⊢
      grind
    have hi' := fun a (ha : a ∈ es) b (hb : b ∈ es) =>
      hi a (List.mem_cons_of_mem e ha) b (List.mem_cons_of_mem e hb)
    have h := ih (a++b) hd.2 hs' hi'
    rw [mass_append] at h
    rw [mass_cons,mass_append,mass_cons]
    grind

def UnitWeight (s : List V) (w : V → R) : Prop :=
  (∀ v, 0 ≤ w v) ∧ mass s (fun v => w v*w v) = 1

def QuadWeight (q : Quad V) (a b c d : V → R) : R :=
  (a q.a*b q.b)*(c q.c*d q.d)

theorem weight_nonneg {s : List V} {a b c d : V → R}
    (ha : UnitWeight s a) (hb : UnitWeight s b) (hc : UnitWeight s c) (hd : UnitWeight s d)
    (q : Quad V) : 0 ≤ QuadWeight q a b c d :=
  OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (ha.1 _) (hb.1 _))
    (OrderedRing.mul_nonneg (hc.1 _) (hd.1 _))

/-- A condition on two slots; it need not be rectangular. -/
noncomputable def mask (p : Prop) (x : R) : R := by
  classical
  exact if p then x else 0

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem mask_true {p : Prop} (h : p) (x : R) : mask p x = x := by simp [mask,h]

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem mask_false {p : Prop} (h : ¬p) (x : R) : mask p x = 0 := by simp [mask,h]

theorem mask_nonneg (p : Prop) {x : R} (h : 0 ≤ x) : 0 ≤ mask p x := by
  unfold mask
  split <;> grind

/-- Exactly the pair injectivity needed from the original incidence records. -/
structure Linear (s : List V) (es : List I) (q : I → Quad V) : Prop where
  nodup : es.Nodup
  members : ∀ e ∈ es, (q e).InList s
  ab : ∀ e ∈ es, ∀ e' ∈ es,
    ((q e).a,(q e).b) = ((q e').a,(q e').b) → e = e'
  cd : ∀ e ∈ es, ∀ e' ∈ es,
    ((q e).c,(q e).d) = ((q e').c,(q e').d) → e = e'

theorem linear_of_pair_unique {s : List V} {es : List I} {q : I → Quad V}
    (hp : PairUnique es q) (hd : es.Nodup) (hm : ∀ e ∈ es, (q e).InList s)
    (hr : ∀ e ∈ es, (q e).Distinct) : Linear s es q := by
  refine ⟨hd,hm,?_,?_⟩
  · intro e he e' he' h
    obtain ⟨ha,hb⟩ := Prod.mk.inj h
    exact hp e he e' he' _ _ (hr e he).1 (.inl rfl) (.inr (.inl rfl))
      (.inl ha) (.inr (.inl hb))
  · intro e he e' he' h
    obtain ⟨hc,hd⟩ := Prod.mk.inj h
    exact hp e he e' he' _ _ (hr e he).2.2.2.2.2
      (.inr (.inr (.inl rfl))) (.inr (.inr (.inr rfl)))
      (.inr (.inr (.inl hc))) (.inr (.inr (.inr hd)))

variable {s : List V} {es : List I} {q : I → Quad V} {a b c d : V → R}

noncomputable def joint (a b : V → R) (P : V → V → Prop) (z : V × V) : R :=
  mask (P z.1 z.2) ((a z.1*a z.1)*(b z.2*b z.2))

theorem Linear.ab_mass (hl : Linear s es q) (a b : V → R) (P : V → V → Prop) :
    mass es (fun e => joint a b P ((q e).a,(q e).b)) ≤ mass (cart s s) (joint a b P) := by
  apply mass_inj es (cart s s) (fun e => ((q e).a,(q e).b)) (joint a b P)
  · intro z
    exact mask_nonneg _ (OrderedRing.mul_nonneg (sq_nonneg _) (sq_nonneg _))
  · exact hl.nodup
  · intro e he
    have hm := hl.members e he
    exact cart_mem hm.1 hm.2.1
  · exact hl.ab

theorem Linear.cd_mass (hl : Linear s es q) (hc : UnitWeight s c) (hd : UnitWeight s d) :
    mass es (fun e => (c (q e).c*c (q e).c)*(d (q e).d*d (q e).d)) ≤ 1 := by
  let f := fun z : V × V => (c z.1*c z.1)*(d z.2*d z.2)
  have hi := mass_inj es (cart s s) (fun e => ((q e).c,(q e).d)) f
    (fun _ => OrderedRing.mul_nonneg (sq_nonneg _) (sq_nonneg _)) hl.nodup
    (fun e he => cart_mem (hl.members e he).2.2.1 (hl.members e he).2.2.2) hl.cd
  rw [mass_cart] at hi
  have hf (y : V) : mass s (fun x => f (x,y)) = d y*d y := by
    unfold f
    simp only
    rw [mass_mul_right,hc.2]
    grind
  simp only [hf,hd.2] at hi
  exact hi

private theorem young (x y z : R) :
    2*z*(x*y) ≤ x*x + z*z*(y*y) := by
  have h := sq_nonneg (x-z*y)
  grind

theorem pair_mass (hl : Linear s es q) (a b : V → R)
    (hc : UnitWeight s c) (hd : UnitWeight s d)
    (P : V → V → Prop) (z : R) :
    2*z * mass es (fun e => mask (P (q e).a (q e).b) (QuadWeight (q e) a b c d)) ≤
      mass (cart s s) (joint a b P) + z*z := by
  let lhs := fun e => mask (P (q e).a (q e).b) (QuadWeight (q e) a b c d)
  let rhs := fun e => joint a b P ((q e).a,(q e).b)
  let comp := fun e => (c (q e).c*c (q e).c)*(d (q e).d*d (q e).d)
  have hp (e : I) : 2*z*lhs e ≤ rhs e + z*z*comp e := by
    unfold lhs rhs joint comp QuadWeight
    simp only
    by_cases h : P (q e).a (q e).b
    · rw [mask_true h,mask_true h]
      have hy := young (a (q e).a*b (q e).b) (c (q e).c*d (q e).d) z
      grind
    · rw [mask_false h,mask_false h]
      have hq := OrderedRing.mul_nonneg (sq_nonneg z)
        (OrderedRing.mul_nonneg (sq_nonneg (c (q e).c)) (sq_nonneg (d (q e).d)))
      grind
  have hsum := mass_le es (f := fun e => 2*z*lhs e)
    (g := fun e => rhs e + z*z*comp e) (fun e _ => hp e)
  rw [mass_add,mass_mul,mass_mul] at hsum
  have hr : mass es rhs ≤ mass (cart s s) (joint a b P) := hl.ab_mass a b P
  have hj : mass es comp ≤ 1 := hl.cd_mass hc hd
  have hs := OrderedRing.mul_le_mul_of_nonneg_left hj (sq_nonneg z)
  change 2*z*mass es lhs ≤ _
  grind

noncomputable def rank (s : List V) (a f : V → R) (y : V) : R :=
  mass s (fun x => mask (f x < f y) (a x*a x))

theorem rank_unit (ha : UnitWeight s a) (f : V → R) (y : V) :
    0 ≤ rank s a f y ∧ rank s a f y ≤ 1 := by
  constructor
  · exact mass_nonneg _ (fun _ _ => mask_nonneg _ (sq_nonneg _))
  · have h (x : V) : mask (f x < f y) (a x*a x) ≤ a x*a x := by
      have := sq_nonneg (a x)
      unfold mask
      split <;> grind
    unfold rank
    rw [← ha.2]
    exact mass_le _ (fun x _ => h x)

theorem rank_le (s : List V) (a f : V → R) {x y : V} (h : f x ≤ f y) :
    rank s a f x ≤ rank s a f y := by
  apply mass_le
  intro v _
  have := sq_nonneg (a v)
  unfold mask
  split <;> split <;> grind

def Near (s : List V) (a f : V → R) (t : R) (x y : V) : Prop :=
  f x < f y ∧ rank s a f y - rank s a f x ≤ t

private theorem first_of_list (s : List V) (f : V → R) (P : V → Prop)
    (h : ∃ x ∈ s, P x) :
    ∃ x ∈ s, P x ∧ ∀ u ∈ s, P u → f x ≤ f u := by
  induction s with
  | nil => simp at h
  | cons a s ih =>
    by_cases hs : ∃ x ∈ s, P x
    · obtain ⟨x,hx,hp,hm⟩ := ih hs
      by_cases ha : P a ∧ f a < f x
      · refine ⟨a,List.mem_cons_self,ha.1,?_⟩
        intro u hu hpu
        rcases List.mem_cons.mp hu with rfl | hu
        · grind
        · have := hm u hu hpu
          grind
      · refine ⟨x,List.mem_cons_of_mem a hx,hp,?_⟩
        intro u hu hpu
        rcases List.mem_cons.mp hu with rfl | hu
        · grind
        · exact hm u hu hpu
    · have hpa : P a := by
        obtain ⟨x,hx,hp⟩ := h
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hp
        · exact False.elim (hs ⟨x,hx,hp⟩)
      refine ⟨a,List.mem_cons_self,hpa,?_⟩
      intro u hu hpu
      rcases List.mem_cons.mp hu with rfl | hu
      · grind
      · exact False.elim (hs ⟨u,hu,hpu⟩)

theorem near_fibre (s : List V) (a f : V → R) {t : R} (ht : 0 ≤ t) (y : V) :
    mass s (fun x => mask (Near s a f t x y) (a x*a x)) ≤ t := by
  by_cases h : ∃ x ∈ s, Near s a f t x y
  · obtain ⟨x,_,hx,hmin⟩ := first_of_list s f _ h
    have hle (u : V) (hu : u ∈ s) :
        mask (Near s a f t u y) (a u*a u) ≤
        mask (f u < f y) (a u*a u) - mask (f u < f x) (a u*a u) := by
      by_cases he : Near s a f t u y
      · rw [mask_true he,mask_true he.1,mask_false (show ¬f u < f x by
          have := hmin u hu he; grind)]
        grind
      · rw [mask_false he]
        have := sq_nonneg (a u)
        have hxy := hx.1
        unfold mask
        split <;> split <;> grind
    have hj := mass_le s (f := fun u => mask (Near s a f t u y) (a u*a u))
      (g := fun u => mask (f u < f y) (a u*a u) - mask (f u < f x) (a u*a u)) hle
    rw [mass_sub] at hj
    exact Std.le_trans hj hx.2
  · have hz := mass_congr s (f := fun x => mask (Near s a f t x y) (a x*a x))
      (g := fun _ => 0) (fun x hx => mask_false (fun h' => h ⟨x,hx,h'⟩) _)
    rw [hz,mass_zero]
    exact ht

theorem near_joint (a : V → R) (hb : UnitWeight s b) (f : V → R) {t : R} (ht : 0 ≤ t) :
    mass (cart s s) (joint a b (Near s a f t)) ≤ t := by
  have h (y : V) :
      mass s (fun x => joint a b (Near s a f t) (x,y)) ≤ t*(b y*b y) := by
    have he (x : V) : joint a b (Near s a f t) (x,y) =
        mask (Near s a f t x y) (a x*a x) * (b y*b y) := by
      unfold joint mask
      simp only
      split <;> grind
    simp only [he]
    rw [mass_mul_right]
    exact OrderedRing.mul_le_mul_of_nonneg_right (near_fibre s a f ht y) (sq_nonneg _)
  rw [mass_cart]
  have hu := mass_le s (f := fun y => mass s (fun x => joint a b (Near s a f t) (x,y)))
    (g := fun y => t*(b y*b y)) (fun y _ => h y)
  rw [mass_mul,hb.2] at hu
  grind

def total (es : List I) (q : I → Quad V) (a b c d : V → R) : R :=
  mass es (fun e => QuadWeight (q e) a b c d)

def gap (es : List I) (q : I → Quad V) (a b c d : V → R) (g : V → R) : R :=
  mass es (fun e => QuadWeight (q e) a b c d * (g (q e).b - g (q e).a))

theorem total_le_one (hl : Linear s es q)
    (ha : UnitWeight s a) (hb : UnitWeight s b)
    (hc : UnitWeight s c) (hd : UnitWeight s d) : total es q a b c d ≤ 1 := by
  have h := pair_mass hl a b hc hd (fun _ _ => True) 1
  have h₁ (y : V) : mass s (fun x => (a x*a x)*(b y*b y)) = b y*b y := by
    rw [mass_mul_right,ha.2]
    grind
  rw [mass_cart] at h
  simp only [joint,mask_true True.intro,h₁,hb.2] at h
  unfold total
  grind

theorem near_edge_mass (hl : Linear s es q) (a : V → R)
    (hb : UnitWeight s b) (hc : UnitWeight s c) (hd : UnitWeight s d)
    (f : V → R) {k : R} (hk : 0 < k) :
    mass es (fun e => mask (Near s a f (k*k) (q e).a (q e).b)
      (QuadWeight (q e) a b c d)) ≤ k := by
  have he := pair_mass hl a b hc hd (Near s a f (k*k)) k
  have hu := near_joint a hb f (sq_nonneg k)
  apply Classical.byContradiction
  intro h
  have hp := OrderedRing.mul_lt_mul_of_pos_left
    (by grind : k < mass es (fun e => mask (Near s a f (k*k) (q e).a (q e).b)
      (QuadWeight (q e) a b c d))) hk
  grind

theorem positive_gap (hl : Linear s es q)
    (ha : UnitWeight s a) (hb : UnitWeight s b)
    (hc : UnitWeight s c) (hd : UnitWeight s d)
    (f : V → R) {k : R} (hk : 0 < k)
    (ho : ∀ e ∈ es, f (q e).a < f (q e).b) :
    k*k * (total es q a b c d - k) ≤ gap es q a b c d (rank s a f) := by
  let G := rank s a f
  let w := fun e => QuadWeight (q e) a b c d
  let bad := fun e => mask (Near s a f (k*k) (q e).a (q e).b) (w e)
  have hh (e : I) (he : e ∈ es) :
      k*k*(w e-bad e) ≤ w e * (G (q e).b - G (q e).a) := by
    have hw : 0 ≤ w e := weight_nonneg ha hb hc hd _
    have he' := ho e he
    have hle := rank_le s a f (x := (q e).a) (y := (q e).b) (by grind)
    unfold bad
    by_cases hn : Near s a f (k*k) (q e).a (q e).b
    · rw [mask_true hn]
      have hp := OrderedRing.mul_nonneg hw (by unfold G; grind : 0 ≤ G (q e).b - G (q e).a)
      grind
    · rw [mask_false hn]
      have hp : k*k ≤ G (q e).b - G (q e).a := by unfold G; unfold Near at hn; grind
      have := OrderedRing.mul_le_mul_of_nonneg_left hp hw
      grind
  have hsum := mass_le es (f := fun e => k*k*(w e-bad e))
    (g := fun e => w e * (G (q e).b - G (q e).a)) hh
  rw [mass_mul,mass_sub] at hsum
  have hb' : mass es bad ≤ k := near_edge_mass hl a hb hc hd f hk
  have hmul := OrderedRing.mul_le_mul_of_nonneg_left hb' (sq_nonneg k)
  change k*k * (mass es w - k) ≤ mass es (fun e => w e * (G (q e).b - G (q e).a))
  grind

theorem reverse_gap (s : List V) (es : List I) (q : I → Quad V)
    (ha : UnitWeight s a) (hb : UnitWeight s b)
    (hc : UnitWeight s c) (hd : UnitWeight s d)
    (f : V → R) (ho : ∀ e ∈ es, f (q e).b < f (q e).a) :
    gap es q a b c d (rank s a f) ≤ 0 := by
  have hh (e : I) (he : e ∈ es) :
      QuadWeight (q e) a b c d * (rank s a f (q e).b - rank s a f (q e).a) ≤ 0 := by
    have hw := weight_nonneg ha hb hc hd (q e)
    have hle := rank_le s a f (x := (q e).b) (y := (q e).a) (by have := ho e he; grind)
    have h' := OrderedRing.mul_le_mul_of_nonneg_left hle hw
    grind
  have hsum := mass_le es (f := fun e => QuadWeight (q e) a b c d *
    (rank s a f (q e).b - rank s a f (q e).a)) (g := fun _ => 0) hh
  rw [mass_zero] at hsum
  exact hsum

/-- Unnormalized marginal discrepancy of one slot on a bounded test. -/
def error (s : List V) (es : List I) (w : I → R) (π : I → V) (u φ : V → R) : R :=
  mass es (fun e => w e*φ (π e)) - mass es w * mass s (fun x => u x*u x*φ x)

def Witness (s : List V) (es : List I) (q : I → Quad V)
    (a b c d : V → R) (p : R) : Prop :=
  ∃ φ : V → R, (∀ v, -1 ≤ φ v ∧ φ v ≤ 1) ∧
    (p ≤ error s es (fun e => QuadWeight (q e) a b c d) (fun e => (q e).a) a φ ∨
     p ≤ error s es (fun e => QuadWeight (q e) a b c d) (fun e => (q e).b) b φ)

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
private theorem gap_error (s : List V) (es : List I) (q : I → Quad V)
    (a b c d f : V → R) :
    gap es q a b c d f =
      error s es (fun e => QuadWeight (q e) a b c d) (fun e => (q e).b) b f -
      error s es (fun e => QuadWeight (q e) a b c d) (fun e => (q e).a) a f +
      total es q a b c d * (mass s (fun v => b v*b v*f v) - mass s (fun v => a v*a v*f v)) := by
  let w := fun e => QuadWeight (q e) a b c d
  have hh (e : I) : w e*(f (q e).b-f (q e).a) = w e*f (q e).b - w e*f (q e).a := by grind
  have hs := mass_congr es (f := fun e => w e*(f (q e).b-f (q e).a))
    (g := fun e => w e*f (q e).b - w e*f (q e).a) (fun e _ => hh e)
  rw [mass_sub] at hs
  unfold error total gap
  unfold w at hs
  grind

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
private theorem error_neg (s : List V) (es : List I) (w : I → R) (π : I → V) (u φ : V → R) :
    error s es w π u (fun v => -φ v) = -error s es w π u φ := by
  have he (e : I) : w e*(-φ (π e)) = -1*(w e*φ (π e)) := by grind
  have hv (v : V) : u v*u v*(-φ v) = -1*(u v*u v*φ v) := by grind
  unfold error
  simp only [he,hv]
  rw [mass_mul,mass_mul]
  grind

private theorem gap_close {p : R} (hn : ¬Witness s es q a b c d p)
    (f : V → R) (hf : ∀ v, 0 ≤ f v ∧ f v ≤ 1) :
    Box (2*p) (gap es q a b c d f -
      total es q a b c d * (mass s (fun v => b v*b v*f v) - mass s (fun v => a v*a v*f v))) := by
  let w := fun e => QuadWeight (q e) a b c d
  have h₁ : ∀ v, -1 ≤ f v ∧ f v ≤ 1 := fun v => by have := hf v; grind
  have h₂ : ∀ v, -1 ≤ -f v ∧ -f v ≤ 1 := fun v => by have := hf v; grind
  have hA : ¬p ≤ error s es w (fun e => (q e).a) a f := fun he => hn ⟨f,h₁,.inl he⟩
  have hB : ¬p ≤ error s es w (fun e => (q e).b) b f := fun he => hn ⟨f,h₁,.inr he⟩
  have hA' : ¬p ≤ error s es w (fun e => (q e).a) a (fun v => -f v) :=
    fun he => hn ⟨_,h₂,.inl he⟩
  have hB' : ¬p ≤ error s es w (fun e => (q e).b) b (fun v => -f v) :=
    fun he => hn ⟨_,h₂,.inr he⟩
  rw [error_neg] at hA' hB'
  rw [gap_error s]
  unfold Box
  unfold w at hA hB hA' hB'
  grind

/-- The two blocks may have different C,D weight functions. Their
squared-weight laws for A and B, and their order test, are common. -/
theorem opposing_witness {es' : List I} {c' d' : V → R}
    (hl : Linear s es q) (ha : UnitWeight s a) (hb : UnitWeight s b)
    (hc : UnitWeight s c) (hd : UnitWeight s d)
    (hc' : UnitWeight s c') (hd' : UnitWeight s d')
    (f : V → R) (hpos : ∀ e ∈ es, f (q e).a < f (q e).b)
    (hneg : ∀ e ∈ es', f (q e).b < f (q e).a)
    {k p : R} (hk : 0 < k) (hp : 4*p = k*k*k)
    (he : 4*k ≤ total es q a b c d) (he' : 4*k ≤ total es' q a b c' d') :
    Witness s es q a b c d p ∨ Witness s es' q a b c' d' p := by
  apply Classical.byContradiction
  intro hn
  have h₁ := gap_close (fun h => hn (.inl h)) (rank s a f) (rank_unit ha f)
  have h₂ := gap_close (fun h => hn (.inr h)) (rank s a f) (rank_unit ha f)
  have h₃ := positive_gap hl ha hb hc hd f hk hpos
  have h₄ := reverse_gap s es' q ha hb hc' hd' f hneg
  let diff := mass s (fun v => b v*b v*rank s a f v) -
    mass s (fun v => a v*a v*rank s a f v)
  have hpp := OrderedRing.mul_pos (OrderedRing.mul_pos hk hk) hk
  have hm := OrderedRing.mul_le_mul_of_nonneg_left he (sq_nonneg k)
  have hm' := OrderedRing.mul_le_mul_of_nonneg_left he' (sq_nonneg k)
  unfold Box at h₁ h₂
  by_cases h : 2*diff ≤ k*k
  · have hw := OrderedRing.mul_le_mul_of_nonneg_left h (by grind : 0 ≤ total es q a b c d)
    unfold diff at hw
    grind
  · have hw := OrderedRing.mul_le_mul_of_nonneg_left (by grind : k*k ≤ 2*diff)
      (by grind : 0 ≤ total es' q a b c' d')
    unfold diff at hw
    grind

/-- Explicit ordered-field hypothesis used only to normalize the new slot.
It holds for the real weights in the application. -/
def PositiveRoots (R : Type) [Field R] [LE R] : Prop :=
  ∀ x : R, 0 ≤ x → ∃ r : R, 0 ≤ r ∧ r*r=x

private theorem square_le {x y : R} (hx : 0 ≤ x) (hy : x ≤ y) : x*x ≤ y*y := by
  have h := OrderedRing.mul_nonneg (by grind : 0 ≤ y-x) (by grind : 0 ≤ y+x)
  grind

private theorem le_of_square {x y : R} (hy : 0 ≤ y) (h : x*x ≤ y*y) : x ≤ y := by
  apply Classical.byContradiction
  intro hne
  have hp := OrderedRing.mul_pos (by grind : 0 < x-y) (by grind : 0 < x+y)
  grind

private theorem cancel {r a b : R} (hr : 0 < r) (h : a*r=b*r) : a=b := by
  have h₁ := OrderedRing.mul_lt_mul_of_pos_right (a := a) (b := b) (c := r)
  have h₂ := OrderedRing.mul_lt_mul_of_pos_right (a := b) (b := a) (c := r)
  grind

private theorem le_cancel {r a b : R} (hr : 0 < r) (h : a*r ≤ b*r) : a ≤ b := by
  apply Classical.byContradiction
  intro he
  have h' := OrderedRing.mul_lt_mul_of_pos_right (by grind : b < a) hr
  grind

structure Tilt (s : List V) (a φ : V → R) (t r : R) (u : V → R) : Prop where
  pos : 0 < r
  le_two : r ≤ 2
  upper : r ≤ 1+t*mass s (fun x => a x*a x*φ x)+t*t
  unit : UnitWeight s u
  bound : ∀ v, u v ≤ 2*a v
  formula : ∀ v, u v*r=(1+t*φ v)*a v

private theorem tilt_sq (a z t : R) (hz : -1 ≤ z ∧ z ≤ 1) (ht : 0 < t)
    (ht' : 4*t ≤ 1) :
    (1-t)*(1-t)*(a*a) ≤ ((1+t*z)*a)*((1+t*z)*a) ∧
    ((1+t*z)*a)*((1+t*z)*a) ≤ (1+t)*(1+t)*(a*a) ∧
    ((1+t*z)*a)*((1+t*z)*a) ≤ (1+t*t)*(a*a)+2*t*(a*a*z) := by
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_left hz.1 (by grind : 0 ≤ t)
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_left hz.2 (by grind : 0 ≤ t)
  have h₃ := OrderedRing.mul_le_mul_of_nonneg_right
    (square_le (by grind : 0 ≤ 1-t) (by grind : 1-t ≤ 1+t*z)) (sq_nonneg a)
  have h₄ := OrderedRing.mul_le_mul_of_nonneg_right
    (square_le (by grind : 0 ≤ 1+t*z) (by grind : 1+t*z ≤ 1+t)) (sq_nonneg a)
  have h₅ := OrderedRing.mul_nonneg (by grind : 0 ≤ 1-z) (by grind : 0 ≤ 1+z)
  have h₆ := OrderedRing.mul_nonneg (sq_nonneg (t*a)) h₅
  grind

theorem tilt_exists (hr : PositiveRoots R) (ha : UnitWeight s a)
    {φ : V → R} (hφ : ∀ v, -1 ≤ φ v ∧ φ v ≤ 1)
    {t : R} (ht : 0 < t) (ht' : 4*t ≤ 1) :
    ∃ r u, Tilt s a φ t r u := by
  let g := fun v => (1+t*φ v)*a v
  have h₁ := mass_le s (f := fun v => (1-t)*(1-t)*(a v*a v)) (g := fun v => g v*g v)
    (fun v _ => (tilt_sq (a v) _ _ (hφ v) ht ht').1)
  have h₂ := mass_le s (f := fun v => g v*g v) (g := fun v => (1+t)*(1+t)*(a v*a v))
    (fun v _ => (tilt_sq (a v) _ _ (hφ v) ht ht').2.1)
  have h₃ := mass_le s (f := fun v => g v*g v)
    (g := fun v => (1+t*t)*(a v*a v)+2*t*(a v*a v*φ v))
    (fun v _ => (tilt_sq (a v) _ _ (hφ v) ht ht').2.2)
  rw [mass_mul,ha.2] at h₁ h₂
  rw [mass_add,mass_mul,mass_mul,ha.2] at h₃
  obtain ⟨r,hp,hid⟩ := hr (mass s (fun v => g v*g v)) (mass_nonneg _ (fun v _ => sq_nonneg _))
  have hlo := le_of_square hp (by grind : (1-t)*(1-t) ≤ r*r)
  have hhi := le_of_square (by grind : 0 ≤ 1+t) (by grind : r*r ≤ (1+t)*(1+t))
  have hr' : 0 < r := by grind
  let μ := mass s (fun v => a v*a v*φ v)
  have hμ : r*r ≤ 1+2*t*μ+t*t := by unfold μ; grind
  have hu : r ≤ 1+t*μ+t*t := by
    have hs := sq_nonneg (t*μ+t*t)
    have hsq := sq_nonneg t
    have hsr := sq_nonneg r
    apply le_of_square (by grind)
    grind
  let u := fun v => g v/r
  have hu' (v : V) : u v*r = g v := Field.div_mul_cancel (by grind)
  have bounds (v : V) : 0 ≤ u v ∧ u v ≤ 2*a v := by
    have h₁ := OrderedRing.mul_le_mul_of_nonneg_left (hφ v).1 (by grind : 0 ≤ t)
    have h₂ := OrderedRing.mul_le_mul_of_nonneg_left (hφ v).2 (by grind : 0 ≤ t)
    have h₃ := OrderedRing.mul_nonneg (by grind : 0 ≤ 1+t*φ v) (ha.1 v)
    have h₄ := OrderedRing.mul_le_mul_of_nonneg_right (by grind : 1+t*φ v ≤ 2*r) (ha.1 v)
    have he : u v*r = (1+t*φ v)*a v := hu' v
    constructor <;> apply le_cancel hr' <;> grind
  have hn : mass s (fun v => u v*u v) = 1 := by
    apply cancel (OrderedRing.mul_pos hr' hr')
    rw [← mass_mul_right]
    have hf (v : V) : u v*u v*(r*r)=g v*g v := by
      rw [← hu' v]
      grind
    simp only [hf]
    grind
  exact ⟨r,u,hr',by grind,hu,⟨fun v => (bounds v).1,hn⟩,fun v => (bounds v).2,hu'⟩

theorem Tilt.gain {u φ : V → R} {r t : R} {π : I → V}
    {w w' : I → R} (h : Tilt s a φ t r u)
    (ht : 0 < t) (hw : 0 ≤ mass es w) (hw' : mass es w ≤ 1)
    (he : 4*t ≤ error s es w π a φ)
    (hf : ∀ e ∈ es, w' e*r = (1+t*φ (π e))*w e) :
    mass es w + t*t ≤ mass es w' := by
  have hm := OrderedRing.mul_le_mul_of_nonneg_left h.upper hw
  have hn := OrderedRing.mul_le_mul_of_nonneg_right hw' (sq_nonneg t)
  have hr := OrderedRing.mul_le_mul_of_nonneg_right h.le_two (sq_nonneg t)
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_left he (by grind : 0 ≤ t)
  have hh (e : I) (hv : e ∈ es) : w' e*r = w e + t*(w e*φ (π e)) := by
    rw [hf e hv]; grind
  have hsum := mass_congr es (f := fun e => w' e*r)
    (g := fun e => w e+t*(w e*φ (π e))) hh
  rw [mass_mul_right,mass_add,mass_mul] at hsum
  unfold error at h₁
  have hsq := sq_nonneg t
  apply le_cancel h.pos
  grind

/-- Changing exactly one of the two common slots suffices. The pointwise
bound is needed to keep diffuse starting weights diffuse after iteration. -/
def Improve (s : List V) (es : List I) (q : I → Quad V)
    (a b c d : V → R) (t : R) : Prop :=
  ∃ a' b', UnitWeight s a' ∧ UnitWeight s b' ∧
    (a'=a ∨ b'=b) ∧ (∀ v, a' v ≤ 2*a v) ∧ (∀ v, b' v ≤ 2*b v) ∧
    total es q a b c d + t*t ≤ total es q a' b' c d

theorem improve_of_witness (hr : PositiveRoots R) (hl : Linear s es q)
    (ha : UnitWeight s a) (hb : UnitWeight s b)
    (hc : UnitWeight s c) (hd : UnitWeight s d)
    {t : R} (ht : 0 < t) (ht' : 4*t ≤ 1)
    (hg : Witness s es q a b c d (4*t)) :
    Improve s es q a b c d t := by
  have hpos : 0 ≤ total es q a b c d :=
    mass_nonneg _ (fun e _ => weight_nonneg ha hb hc hd (q e))
  have hhi := total_le_one hl ha hb hc hd
  obtain ⟨φ,hφ,hg|hg⟩ := hg
  · obtain ⟨r,u,hu⟩ := tilt_exists hr ha hφ ht ht'
    refine ⟨u,b,hu.unit,hb,.inr rfl,hu.bound,fun v => by have := hb.1 v; grind,?_⟩
    apply hu.gain ht hpos hhi hg
    intro e _
    have h := hu.formula (q e).a
    unfold QuadWeight
    grind
  · obtain ⟨r,u,hu⟩ := tilt_exists hr hb hφ ht ht'
    refine ⟨a,u,ha,hu.unit,.inl rfl,fun v => by have := ha.1 v; grind,hu.bound,?_⟩
    apply hu.gain ht hpos hhi hg
    intro e _
    have h := hu.formula (q e).b
    unfold QuadWeight
    grind

/-- A fully quantitative density increment for two macroscopic opposite
blocks. Their ordered A,B labels are measured by one common f. -/
theorem opposing_increment {es' : List I} {c' d' : V → R}
    (hr : PositiveRoots R) (hl : Linear s es q) (hl' : Linear s es' q)
    (ha : UnitWeight s a) (hb : UnitWeight s b)
    (hc : UnitWeight s c) (hd : UnitWeight s d)
    (hc' : UnitWeight s c') (hd' : UnitWeight s d')
    (f : V → R) (hpos : ∀ e ∈ es, f (q e).a < f (q e).b)
    (hneg : ∀ e ∈ es', f (q e).b < f (q e).a)
    {k t : R} (hk : 0 < k) (ht : 4*(4*t) = k*k*k)
    (he : 4*k ≤ total es q a b c d) (he' : 4*k ≤ total es' q a b c' d') :
    Improve s es q a b c d t ∨ Improve s es' q a b c' d' t := by
  have h₁ := total_le_one hl ha hb hc hd
  have h₂ := OrderedRing.mul_pos (OrderedRing.mul_pos hk hk) hk
  have h₃ := OrderedRing.mul_le_mul_of_nonneg_right (by grind : k ≤ 1) (sq_nonneg k)
  have h₄ := square_le (by grind : 0 ≤ k) (by grind : k ≤ 1)
  have ht₁ : 0 < t := by grind
  have ht₂ : 4*t ≤ 1 := by grind
  rcases opposing_witness hl ha hb hc hd hc' hd' f hpos hneg hk ht he he' with h|h
  · exact .inl (improve_of_witness hr hl ha hb hc hd ht₁ ht₂ h)
  · exact .inr (improve_of_witness hr hl' ha hb hc' hd' ht₁ ht₂ h)

omit [Field R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem linear_of_aligned {role : V → Role} (hp : PairUnique es q) (hd : es.Nodup)
    (hm : ∀ e ∈ es, (q e).InList s) (ha : ∀ e ∈ es, (q e).Aligned role) :
    Linear s es q := by
  refine linear_of_pair_unique hp hd hm ?_
  intro e he
  have hr := ha e he
  unfold Quad.Aligned Positioned at hr
  unfold Quad.Distinct
  grind

theorem Linear.sublist {ls : List I} (hl : Linear s es q) (hs : ls.Sublist es) :
    Linear s ls q :=
  ⟨hl.nodup.sublist hs,fun e he => hl.members e (hs.subset he),
    fun e he e' he' => hl.ab e (hs.subset he) e' (hs.subset he'),
    fun e he e' he' => hl.cd e (hs.subset he) e' (hs.subset he')⟩

def switch (q : I → Quad V) (e : I) : Quad V :=
  ⟨(q e).c,(q e).d,(q e).a,(q e).b⟩

theorem Linear.switch (hl : Linear s es q) : Linear s es (CapRank101.switch q) := by
  refine ⟨hl.nodup,?_,hl.cd,hl.ab⟩
  intro e he
  have hm := hl.members e he
  exact ⟨hm.2.2.1,hm.2.2.2,hm.1,hm.2.1⟩

/-- Two genuine sublists of the geometrically split records. Neither
sublist is required to contain all the edges of its block. -/
def Block (all es : List I) (q : I → Quad V) (rel : V → V → Prop) (u v : V) : Prop :=
  es.Sublist all ∧ ∀ e ∈ es, rel (q e).a u ∧ rel (q e).c v

theorem blocks_opposite {all es' : List I} {rel : V → V → Prop} {u v u' v' : V}
    (ho : Opposite R (Edges all q) rel u v u' v')
    (hp : Block all es q rel u v) (hn : Block all es' q rel u' v') :
    ∃ f : V → R, (∀ e ∈ es, f (q e).a < f (q e).b ∧ f (q e).c < f (q e).d) ∧
      ∀ e ∈ es', f (q e).b < f (q e).a ∧ f (q e).d < f (q e).c := by
  obtain ⟨f,hf,hg⟩ := ho
  refine ⟨f,?_,?_⟩
  · intro e he
    exact hf _ _ _ _ ⟨e,hp.1.subset he,rfl⟩ (hp.2 e he).1 (hp.2 e he).2
  · intro e he
    have hg' := hg (q e).a (q e).b (q e).c (q e).d ⟨e,hn.1.subset he,rfl⟩
      (hn.2 e he).1 (hn.2 e he).2
    grind

/-- Geometric increment for the common A,B pair. -/
theorem common_left {all es' : List I} {rel : V → V → Prop} {u v v' : V}
    {c' d' : V → R} {role : V → Role}
    (hs : Split R s role (Edges all q) rel) (hl : Linear s all q)
    (hu : u ∈ s) (hv : v ∈ s) (hv' : v' ∈ s) (hne : ¬rel v v')
    (hp : Block all es q rel u v) (hn : Block all es' q rel u v')
    (hr : PositiveRoots R)
    (ha : UnitWeight s a) (hb : UnitWeight s b)
    (hc : UnitWeight s c) (hd : UnitWeight s d)
    (hc' : UnitWeight s c') (hd' : UnitWeight s d')
    {k t : R} (hk : 0 < k) (ht : 4*(4*t) = k*k*k)
    (he : 4*k ≤ total es q a b c d) (he' : 4*k ≤ total es' q a b c' d') :
    Improve s es q a b c d t ∨ Improve s es' q a b c' d' t := by
  have ho := hs.opp u hu v hv u hu v' hv' (.inl ⟨hs.refl u hu,hne⟩)
  obtain ⟨f,hf,hg⟩ := blocks_opposite ho hp hn
  exact opposing_increment hr (hl.sublist hp.1) (hl.sublist hn.1)
    ha hb hc hd hc' hd' f (fun e h => (hf e h).1) (fun e h => (hg e h).1) hk ht he he'

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem switch_total (es : List I) (q : I → Quad V) (a b c d : V → R) :
    total es (switch q) c d a b = total es q a b c d := by
  apply mass_congr
  intro e _
  unfold QuadWeight switch
  simp only
  grind

/-- Geometric increment for the common C,D pair, with switched output. -/
theorem common_right {all es' : List I} {rel : V → V → Prop} {u u' v : V}
    {a' b' : V → R} {role : V → Role}
    (hs : Split R s role (Edges all q) rel) (hl : Linear s all q)
    (hu : u ∈ s) (hu' : u' ∈ s) (hv : v ∈ s) (hne : ¬rel u u')
    (hp : Block all es q rel u v) (hn : Block all es' q rel u' v)
    (hr : PositiveRoots R)
    (ha : UnitWeight s a) (hb : UnitWeight s b)
    (hc : UnitWeight s c) (hd : UnitWeight s d)
    (ha' : UnitWeight s a') (hb' : UnitWeight s b')
    {k t : R} (hk : 0 < k) (ht : 4*(4*t) = k*k*k)
    (he : 4*k ≤ total es q a b c d) (he' : 4*k ≤ total es' q a' b' c d) :
    Improve s es (switch q) c d a b t ∨ Improve s es' (switch q) c d a' b' t := by
  have ho := hs.opp u hu v hv u' hu' v hv (.inr ⟨hne,hs.refl v hv⟩)
  obtain ⟨f,hf,hg⟩ := blocks_opposite ho hp hn
  rw [← switch_total] at he he'
  exact opposing_increment hr (hl.sublist hp.1).switch (hl.sublist hn.1).switch
    hc hd ha hb ha' hb' f (fun e h => (hf e h).2) (fun e h => (hg e h).2) hk ht he he'

end CapRank101

#print axioms CapRank101.linear_of_pair_unique
#print axioms CapRank101.linear_of_aligned
#print axioms CapRank101.pair_mass
#print axioms CapRank101.total_le_one
#print axioms CapRank101.near_fibre
#print axioms CapRank101.near_joint
#print axioms CapRank101.positive_gap
#print axioms CapRank101.reverse_gap
#print axioms CapRank101.opposing_witness
#print axioms CapRank101.tilt_exists
#print axioms CapRank101.Tilt.gain
#print axioms CapRank101.improve_of_witness
#print axioms CapRank101.opposing_increment
#print axioms CapRank101.blocks_opposite
#print axioms CapRank101.common_left
#print axioms CapRank101.common_right
