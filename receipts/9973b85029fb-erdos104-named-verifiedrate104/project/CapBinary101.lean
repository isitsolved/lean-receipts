import CapRank101

/-!
# Binary cut estimates for the weighted geometric obstruction

No maximal-density compactness argument is needed. The arithmetic weight
(A+B)(C+D) is additive for a matched binary cut on either side. A small
discarded sibling is charged to its *opposite* edge-pair square sum and the
lost mass of a partner in the cut side. The potential is inherited for
each binary cut, even a cut chosen from a large union of labels.
-/

namespace CapBinary101
open Lean.Grind CapRoles101 CapChart101 CapRank101

variable {R V I : Type} [Field R]

structure Side (V R : Type) where
  a : V → R
  b : V → R

structure Box4 (I V R : Type) where
  l : Side V R
  r : Side V R
  es : List I

def sq (s : List V) (f : V → R) := mass s (fun v => f v*f v)
def Side.A (u : Side V R) (s : List V) := sq s u.a
def Side.B (u : Side V R) (s : List V) := sq s u.b
def Side.size (u : Side V R) (s : List V) := u.A s+u.B s
def Box4.flip (x : Box4 I V R) : Box4 I V R := ⟨x.r,x.l,x.es⟩
def Box4.F (x : Box4 I V R) (q : I → Quad V) := total x.es q x.l.a x.l.b x.r.a x.r.b
def Box4.E (x : Box4 I V R) (q : I → Quad V) :=
  mass x.es (fun e => (x.l.a (q e).a*x.l.a (q e).a)*(x.l.b (q e).b*x.l.b (q e).b))
def Box4.Q (x : Box4 I V R) (s : List V) (q : I → Quad V) :=
  x.l.size s + x.r.size s + x.E q + x.flip.E (switch q)
def Box4.W (x : Box4 I V R) (s : List V) := x.l.size s*x.r.size s

noncomputable def choose (l : List I) (P : I → Prop) : List I := by
  classical
  exact l.filter (fun e => decide (P e))

theorem mem_choose (l : List I) (P : I → Prop) {e : I} :
    e ∈ choose l P ↔ e ∈ l ∧ P e := by simp [choose]

theorem sub_choose (l : List I) (P : I → Prop) : (choose l P).Sublist l := List.filter_sublist

theorem mass_choose (l : List I) (P : I → Prop) (f : I → R) :
    mass (choose l P) f = mass l (fun e => mask (P e) (f e)) := by
  classical
  induction l with
  | nil => simp [choose,mass]
  | cons e l ih =>
    unfold choose at *
    by_cases hp : P e
    · simp only [List.filter_cons,decide_eq_true hp, ↓reduceIte,mass_cons,ih,mask_true hp]
    · simp only [List.filter_cons,decide_eq_false hp,Bool.false_eq_true,↓reduceIte,
        mass_cons,ih,mask_false hp]; grind

theorem mass_partition (l : List I) (P : I → Prop) (f : I → R) :
    mass (choose l P) f + mass (choose l (fun e => ¬P e)) f = mass l f := by
  rw [mass_choose,mass_choose,← mass_add]
  apply mass_congr
  intro e _
  by_cases h : P e
  · rw [mask_true h,mask_false (show ¬¬P e from fun hh => hh h)]; grind
  · rw [mask_false h,mask_true h]; grind

noncomputable def Side.cut (u : Side V R) (P : V → Prop) : Side V R :=
  ⟨fun v => mask (P v) (u.a v),fun v => mask (P v) (u.b v)⟩

noncomputable def Box4.cut (x : Box4 I V R) (q : I → Quad V) (P : V → Prop) :
    Box4 I V R := ⟨x.l.cut P,x.r,choose x.es (fun e => P (q e).a)⟩

def Matched (x : Box4 I V R) (q : I → Quad V) (P : V → Prop) : Prop :=
  ∀ e ∈ x.es, P (q e).a ↔ P (q e).b

omit [Field R] in
theorem Matched.neg {x : Box4 I V R} {q : I → Quad V} {P : V → Prop} (h : Matched x q P) :
    Matched x q (fun v => ¬P v) := fun e he => not_congr (h e he)

theorem switch_switch (q : I → Quad V) : switch (switch q)=q := rfl

theorem sq_cut (s : List V) (a : V → R) (P : V → Prop) :
    sq s (fun v => mask (P v) (a v)) = mass (choose s P) (fun v => a v*a v) := by
  rw [mass_choose]
  apply mass_congr
  intro v _
  simp only
  by_cases h : P v
  · rw [mask_true h,mask_true h]
  · rw [mask_false h,mask_false h]; grind

theorem size_part (s : List V) (u : Side V R) (P : V → Prop) :
    (u.cut P).size s+(u.cut (fun v => ¬P v)).size s=u.size s := by
  unfold Side.size Side.A Side.B Side.cut
  simp only [sq_cut]
  have ha := mass_partition s P (fun v => u.a v*u.a v)
  have hb := mass_partition s P (fun v => u.b v*u.b v)
  unfold sq
  grind

variable {s : List V} {es : List I} {x : Box4 I V R} {q : I → Quad V}
  {P : V → Prop} {ω γ G r d : R}

theorem F_flip (x : Box4 I V R) (q : I → Quad V) :
    x.flip.F (switch q) = x.F q := switch_total _ _ _ _ _ _

theorem Q_flip (x : Box4 I V R) (s : List V) (q : I → Quad V) :
    x.flip.Q s (switch q) = x.Q s q := by
  unfold Box4.Q
  change x.r.size s+x.l.size s+x.flip.E (switch q)+x.E q = _
  grind

theorem W_flip (x : Box4 I V R) (s : List V) :
    x.flip.W s = x.W s := by
  change x.r.size s*x.l.size s = _
  unfold Box4.W
  grind

theorem cut_mem (x : Box4 I V R) (q : I → Quad V) (P : V → Prop) {e : I} :
    e ∈ (x.cut q P).es ↔ e ∈ x.es ∧ P (q e).a := mem_choose _ _

theorem cut_sub (x : Box4 I V R) (q : I → Quad V) (P : V → Prop) :
    (x.cut q P).es.Sublist x.es := sub_choose _ _

theorem Matched.F_cut (h : Matched x q P) :
    (x.cut q P).F q =
    mass (choose x.es (fun e => P (q e).a)) (fun e => QuadWeight (q e) x.l.a x.l.b x.r.a x.r.b) := by
  apply mass_congr
  intro e he
  have h₁ := (cut_mem _ _ _).mp he
  have h₂ := (h e h₁.1).mp h₁.2
  simp only [QuadWeight,Box4.cut,Side.cut,mask_true h₁.2,mask_true h₂]

theorem Matched.E_cut (h : Matched x q P) :
    (x.cut q P).E q = mass (choose x.es (fun e => P (q e).a))
      (fun e => (x.l.a (q e).a*x.l.a (q e).a)*(x.l.b (q e).b*x.l.b (q e).b)) := by
  apply mass_congr
  intro e he
  have h₁ := (cut_mem _ _ _).mp he
  have h₂ := (h e h₁.1).mp h₁.2
  simp only [Box4.cut,Side.cut,mask_true h₁.2,mask_true h₂]

theorem Matched.parts (h : Matched x q P) (s : List V) :
    let X := x.cut q P
    let Y := x.cut q (fun v => ¬P v)
    X.F q+Y.F q=x.F q ∧ X.W s + Y.W s = x.W s ∧
      X.Q s q + (Y.l.size s+Y.E q+Y.flip.E (switch q)) = x.Q s q := by
  let X := x.cut q P
  let Y := x.cut q (fun v => ¬P v)
  have h₁ : X.E q+Y.E q=x.E q := by
    unfold X Y
    rw [h.E_cut,h.neg.E_cut]
    exact mass_partition _ _ _
  have h₂ : X.flip.E (switch q)+Y.flip.E (switch q)=x.flip.E (switch q) :=
    mass_partition x.es (fun e => P (q e).a)
      (fun e => (x.r.a (q e).c*x.r.a (q e).c)*(x.r.b (q e).d*x.r.b (q e).d))
  have h₃ : X.l.size s+Y.l.size s=x.l.size s := size_part _ _ _
  have hr : X.r=x.r := rfl
  have hr' : Y.r=x.r := rfl
  refine ⟨?_,?_,?_⟩
  · rw [h.F_cut,h.neg.F_cut]
    exact mass_partition _ _ _
  · change X.W s + Y.W s = x.W s
    unfold Box4.W
    rw [hr,hr',← h₃]
    grind
  · change X.Q s q + (Y.l.size s+Y.E q+Y.flip.E (switch q)) = x.Q s q
    unfold Box4.Q
    rw [hr]
    grind

variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]

theorem sq_pos (s : List V) (a : V → R) : 0 ≤ sq s a :=
  mass_nonneg _ (fun _ _ => sq_nonneg _)

theorem E_pos (x : Box4 I V R) (q : I → Quad V) : 0 ≤ x.E q :=
  mass_nonneg _ (fun _ _ => OrderedRing.mul_nonneg (sq_nonneg _) (sq_nonneg _))

theorem A_pos (u : Side V R) (s : List V) : 0 ≤ u.A s := sq_pos _ _
theorem B_pos (u : Side V R) (s : List V) : 0 ≤ u.B s := sq_pos _ _

theorem size_pos (u : Side V R) (s : List V) : 0 ≤ u.size s := by
  have ha := A_pos u s
  have hb := B_pos u s
  unfold Side.size
  grind

theorem Q_pos (x : Box4 I V R) (s : List V) (q : I → Quad V) : 0 ≤ x.Q s q := by
  have h₁ := E_pos x q
  have h₂ := E_pos x.flip (switch q)
  have hl := size_pos x.l s
  have hr := size_pos x.r s
  unfold Box4.Q
  grind

theorem W_pos (x : Box4 I V R) (s : List V) : 0 ≤ x.W s :=
  OrderedRing.mul_nonneg (size_pos _ _) (size_pos _ _)

theorem E_le (hl : Linear s x.es q) : x.E q ≤ x.l.A s*x.l.B s := by
  let f := fun z : V×V => (x.l.a z.1*x.l.a z.1)*(x.l.b z.2*x.l.b z.2)
  have hi := mass_inj x.es (cart s s) (fun e => ((q e).a,(q e).b)) f
    (fun _ => OrderedRing.mul_nonneg (sq_nonneg _) (sq_nonneg _)) hl.nodup
    (fun e he => cart_mem (hl.members e he).1 (hl.members e he).2.1) hl.ab
  rw [mass_cart] at hi
  have hf (v : V) : mass s (fun w => f (w,v)) = x.l.A s*(x.l.b v*x.l.b v) := by
    unfold f
    simp only
    rw [mass_mul_right]
    rfl
  simp only [hf,mass_mul] at hi
  exact hi

theorem young (x : Box4 I V R) (q : I → Quad V) (z : R) :
    2*z*x.F q ≤ x.E q+z*z*x.flip.E (switch q) := by
  unfold Box4.F total Box4.E Box4.flip
  simp only
  rw [← mass_mul,← mass_mul,← mass_add]
  apply mass_le
  intro e _
  have h := sq_nonneg (x.l.a (q e).a*x.l.b (q e).b-z*(x.r.a (q e).c*x.r.b (q e).d))
  simp only [switch,QuadWeight]
  grind

theorem le_mul_cancel {a b c : R} (h : 0 < c) (he : c*a ≤ c*b) : a ≤ b := by
  apply Classical.byContradiction
  intro hn
  have hp := OrderedRing.mul_lt_mul_of_pos_left (by grind : b < a) h
  grind

theorem mul_le {a b c d : R} (ha : 0 ≤ a) (hb : 0 ≤ b) (hac : a ≤ c) (hbd : b ≤ d) :
    a*b ≤ c*d := by
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_right hac hb
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_left hbd (by grind : 0 ≤ c)
  grind

theorem young_small (hl : Linear s x.es q) (hr : 0 < r)
    (ht : x.l.A s ≤ r*r ∨ x.l.B s ≤ r*r) :
    x.F q ≤ r*(x.l.size s+x.E q+x.flip.E (switch q)) := by
  have h₁ := A_pos x.l s
  have h₂ := B_pos x.l s
  have h₃ := E_pos x q
  have h₄ := E_pos x.flip (switch q)
  have h₅ := E_le hl
  have h₆ := young x q r
  have h₇ : x.E q ≤ r*r*x.l.size s := by
    unfold Side.size
    rcases ht with h|h
    · have := OrderedRing.mul_le_mul_of_nonneg_right h h₂
      have := OrderedRing.mul_nonneg (sq_nonneg r) h₁
      grind
    · have := OrderedRing.mul_le_mul_of_nonneg_left h h₁
      have := OrderedRing.mul_nonneg (sq_nonneg r) h₂
      grind
  have h₈ := OrderedRing.mul_nonneg (sq_nonneg r)
    (by have := size_pos x.l s; grind : 0 ≤ x.l.size s+2*x.E q+x.flip.E (switch q))
  apply le_mul_cancel hr
  grind

structure Legal (s : List V) (ω : R) (u : Side V R) : Prop where
  lo : ∀ v, 0 ≤ u.a v ∧ 0 ≤ u.b v
  hi : ∀ v, u.a v ≤ ω ∧ u.b v ≤ ω
  a : u.A s ≤ 1
  b : u.B s ≤ 1

structure Valid (s : List V) (es : List I) (ω : R) (x : Box4 I V R) : Prop where
  sub : x.es.Sublist es
  l : Legal s ω x.l
  r : Legal s ω x.r

structure Unit (s : List V) (u : Side V R) : Prop where
  a : UnitWeight s u.a
  b : UnitWeight s u.b

def Limit (γ ω : R) (u : Side V R) := ∀ v, γ*u.a v ≤ 2*ω ∧ γ*u.b v ≤ 2*ω

def Ceiling (s : List V) (es : List I) (q : I → Quad V) (γ ω G : R) : Prop :=
  ∀ y : Box4 I V R, y.es.Sublist es → Unit s y.l → Unit s y.r →
    Limit γ ω y.l → Limit γ ω y.r → y.F q ≤ G

def Large (s : List V) (γ : R) (u : Side V R) := γ*γ ≤ u.A s ∧ γ*γ ≤ u.B s

omit [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem Ceiling.flip (h : Ceiling s es q γ ω G) : Ceiling s es (switch q) γ ω G := by
  intro y hy ha hb hc hd
  have he := h y.flip hy hb ha hd hc
  change y.flip.flip.F (switch q) ≤ G
  rw [F_flip]; exact he

omit [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem Valid.flip (h : Valid s es ω x) : Valid s es ω x.flip := ⟨h.sub,h.r,h.l⟩

theorem sq_cut_le (s : List V) (a : V → R) (P : V → Prop) :
    sq s (fun v => mask (P v) (a v)) ≤ sq s a := by
  apply mass_le
  intro v _
  simp only
  by_cases h : P v
  · rw [mask_true h]; grind
  · rw [mask_false h]; have := sq_nonneg (a v); grind

theorem Legal.cut {u : Side V R} (h : Legal s ω u) (P : V → Prop) : Legal s ω (u.cut P) := by
  refine ⟨?_,?_,?_,?_⟩
  · exact fun v => ⟨mask_nonneg _ (h.lo v).1,mask_nonneg _ (h.lo v).2⟩
  · intro v
    have hh := h.hi v
    have hn := h.lo v
    unfold Side.cut
    by_cases hp : P v
    · simp only [mask_true hp]; exact hh
    · simp only [mask_false hp]; grind
  · exact Std.IsPreorder.le_trans _ _ _ (sq_cut_le s u.a P) h.a
  · exact Std.IsPreorder.le_trans _ _ _ (sq_cut_le s u.b P) h.b

theorem Valid.cut (h : Valid s es ω x) (q : I → Quad V) (P : V → Prop) :
    Valid s es ω (x.cut q P) :=
  ⟨(cut_sub x q P).trans h.sub,h.l.cut P,h.r⟩

theorem E_one (h : Valid s es ω x) (hl : Linear s es q) : x.E q ≤ 1 := by
  have h₁ := E_le (hl.sublist h.sub)
  have h₂ := mul_le (A_pos x.l s) (B_pos x.l s) h.l.a h.l.b
  grind

theorem Q_six (h : Valid s es ω x) (hl : Linear s es q) : x.Q s q ≤ 6 := by
  have he := E_one h hl
  have he' := E_one h.flip hl.switch
  have h₁ := h.l.a
  have h₂ := h.l.b
  have h₃ := h.r.a
  have h₄ := h.r.b
  unfold Box4.Q Side.size
  grind

structure Norm (s : List V) (γ ω : R) (a u : V → R) (r : R) : Prop where
  lo : γ ≤ r
  pos : 0 < r
  sqr : sq s a=r*r
  unit : UnitWeight s u
  bound : ∀ v, γ*u v ≤ ω
  formula : ∀ v, u v*r=a v

theorem norm_exists (hr : PositiveRoots R) {a : V → R} (hγ : 0 < γ)
    (hm : γ*γ ≤ sq s a) (ha : ∀ v, 0 ≤ a v) (hb : ∀ v, a v ≤ ω) :
    ∃ u r, Norm s γ ω a u r := by
  obtain ⟨z,hz,hz'⟩ := hr _ (sq_pos s a)
  have hh : γ ≤ z := by
    apply Classical.byContradiction
    intro hn
    have := OrderedRing.mul_pos (by grind : 0 < γ-z) (by grind : 0 < γ+z)
    grind
  have hp : 0 < z := by grind
  let u := fun v => a v/z
  have hf (v : V) : u v*z = a v := Field.div_mul_cancel (by grind)
  have hn (v : V) : 0 ≤ u v := by
    apply le_mul_cancel hp
    have := hf v
    have := ha v
    grind
  refine ⟨u,z,hh,hp,hz'.symm,⟨hn,?_⟩,?_,hf⟩
  · have he : (z*z)*mass s (fun v => u v*u v) = sq s a := by
      rw [← mass_mul]
      apply mass_congr
      intro v _
      have h := hf v
      grind
    have hp' := OrderedRing.mul_pos hp hp
    have h₁ := le_mul_cancel hp' (by grind :
      (z*z)*mass s (fun v => u v*u v) ≤ z*z*1)
    have h₂ := le_mul_cancel hp' (by grind :
      (z*z)*1 ≤ z*z*mass s (fun v => u v*u v))
    grind
  · intro v
    have h₁ := OrderedRing.mul_le_mul_of_nonneg_right hh (hn v)
    have h₂ := hf v
    have h₃ := hb v
    grind

structure Normalized (s : List V) (γ ω : R) (l u : Side V R) (z : R) : Prop where
  unit : Unit s u
  bound : ∀ v, γ*u.a v ≤ ω ∧ γ*u.b v ≤ ω
  pos : 0 < z
  size : 2*z ≤ l.size s
  formula : ∀ v w, u.a v * u.b w * z = l.a v * l.b w

theorem normalize (hr : PositiveRoots R) {u : Side V R} (hγ : 0 < γ)
    (h : Legal s ω u) (hm : Large s γ u) :
    ∃ v z, Normalized s γ ω u v z := by
  obtain ⟨a,r,ha⟩ := norm_exists hr hγ hm.1 (fun v => (h.lo v).1) (fun v => (h.hi v).1)
  obtain ⟨b,t,hb⟩ := norm_exists hr hγ hm.2 (fun v => (h.lo v).2) (fun v => (h.hi v).2)
  refine ⟨⟨a,b⟩,r*t,⟨ha.unit,hb.unit⟩,fun v => ⟨ha.bound v,hb.bound v⟩,
    OrderedRing.mul_pos ha.pos hb.pos,?_,?_⟩
  · have hs := sq_nonneg (r-t)
    have h₁ : u.A s=r*r := ha.sqr
    have h₂ : u.B s=t*t := hb.sqr
    unfold Side.size
    grind
  · intro v w
    change a v*b w*(r*t)=_
    rw [← ha.formula v,← hb.formula w]
    grind

variable {u v : Side V R} {z t : R}

theorem Normalized.lim {l : Side V R} (hu : Normalized s γ ω l u z) (hw : 0 ≤ ω) :
    Limit γ ω u := by
  intro p
  have := hu.bound p
  grind

omit [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem scale_F (q : I → Quad V) (ha : Normalized s γ ω x.l u z)
    (hb : Normalized s γ ω x.r v t) :
    (z*t)*total x.es q u.a u.b v.a v.b = x.F q := by
  unfold total
  rw [← mass_mul]
  apply mass_congr
  intro e _
  simp only [QuadWeight]
  rw [← ha.formula,← hb.formula]
  grind

theorem scale_W (ha : Normalized s γ ω x.l u z)
    (hb : Normalized s γ ω x.r v t) : 4*(z*t) ≤ x.W s := by
  have h := mul_le (by have := ha.pos; grind : 0 ≤ 2*z)
    (by have := hb.pos; grind : 0 ≤ 2*t) ha.size hb.size
  unfold Box4.W
  grind

theorem Ceiling.upper (h : Ceiling s es q γ ω G) (hr : PositiveRoots R)
    (hγ : 0 < γ) (hω : 0 ≤ ω) (hG : 0 ≤ G) (hv : Valid s es ω x)
    (hl : Large s γ x.l) (hr' : Large s γ x.r) :
    4*x.F q ≤ G*x.W s := by
  obtain ⟨u,z,ha⟩ := normalize hr hγ hv.l hl
  obtain ⟨v,t,hb⟩ := normalize hr hγ hv.r hr'
  have he : total x.es q u.a u.b v.a v.b ≤ G :=
    h ⟨u,v,x.es⟩ hv.sub ha.unit hb.unit (ha.lim hω) (hb.lim hω)
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_left he (OrderedRing.mul_nonneg
    (by have := ha.pos; grind : 0 ≤ z) (by have := hb.pos; grind : 0 ≤ t))
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_left (scale_W (x := x) ha hb) hG
  have h₃ := scale_F (x := x) q ha hb
  grind

def Score (s : List V) (q : I → Quad V) (γ G : R) (x : Box4 I V R) : Prop :=
  G*x.W s ≤ 4*x.F q+4*γ*(7-x.Q s q)

def Bulk (s : List V) (u : Side V R) : Prop := 1 ≤ 2*u.A s ∧ 1 ≤ 2*u.B s

structure Candidate (s : List V) (es : List I) (q : I → Quad V) (ω γ G r d : R)
    (x : Box4 I V R) : Prop where
  valid : Valid s es ω x
  left : Bulk s x.l
  right : Bulk s x.r
  dense : d ≤ x.F q + r*(6-x.Q s q)
  score : Score s q γ G x

omit [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem Score.flip (h : Score s q γ G x) : Score s (switch q) γ G x.flip := by
  unfold Score
  rw [W_flip,F_flip,Q_flip]
  exact h

omit [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem Candidate.flip (h : Candidate s es q ω γ G r d x) :
    Candidate s es (switch q) ω γ G r d x.flip := by
  refine ⟨h.valid.flip,h.right,h.left,?_,h.score.flip⟩
  rw [F_flip,Q_flip]
  exact h.dense

theorem Score.cut (h : Score s q γ G x) (hr : PositiveRoots R)
    (hc : Ceiling s es q γ ω G) (hl : Linear s es q) (hv : Valid s es ω x)
    (hγ : 0 < γ) (hω : 0 ≤ ω) (hG : 0 ≤ G) (hm : Large s γ x.r)
    (hp : Matched x q P) : Score s q γ G (x.cut q P) := by
  let X := x.cut q P
  let Y := x.cut q (fun v => ¬P v)
  obtain ⟨hf,hw,hq⟩ := hp.parts s
  change X.F q + Y.F q = _ at hf
  change X.W s + Y.W s = _ at hw
  change X.Q s q + (Y.l.size s + Y.E q + Y.flip.E (switch q)) = _ at hq
  have hV : Valid s es ω Y := hv.cut _ _
  have h₁ : 4*Y.F q ≤ G*Y.W s + 4*γ*(Y.l.size s+Y.E q+Y.flip.E (switch q)) := by
    by_cases hy : Large s γ Y.l
    · have hu := hc.upper hr hγ hω hG hV hy hm
      have hn := size_pos Y.l s
      have he := E_pos Y q
      have he' := E_pos Y.flip (switch q)
      have hd := OrderedRing.mul_nonneg (by grind : 0 ≤ γ)
        (by grind : 0 ≤ Y.l.size s+Y.E q+Y.flip.E (switch q))
      grind
    · have ht : Y.l.A s ≤ γ*γ ∨ Y.l.B s ≤ γ*γ := by unfold Large at hy; grind
      have he := young_small (hl.sublist hV.sub) hγ ht
      have hn := OrderedRing.mul_nonneg hG (W_pos Y s)
      grind
  change Score s q γ G X
  unfold Score at *
  rw [← hf,← hw,← hq] at h
  grind

theorem Score.bound (h : Score s q γ G x) (hγ : 0 < γ) :
    G*x.W s ≤ 4*x.F q+28*γ := by
  have hh := OrderedRing.mul_nonneg (by grind : 0 ≤ γ) (Q_pos x s q)
  unfold Score at h
  grind

theorem Candidate.F_lo (h : Candidate s es q ω γ G r d x) (hr : 0 < r) :
    d-6*r ≤ x.F q := by
  have hh := OrderedRing.mul_nonneg (by grind : 0 ≤ r) (Q_pos x s q)
  have he := h.dense
  grind

theorem Bulk.large (h : Bulk s u) (hg : 2*(γ*γ) ≤ 1) : Large s γ u := by
  unfold Large
  unfold Bulk at h
  grind

theorem Candidate.mass_big (h : Candidate s es q ω γ G r d x)
    (hs : PositiveRoots R) (hc : Ceiling s es q γ ω G)
    (hγ : 0 < γ) (hγ' : 2*(γ*γ) ≤ 1) (hω : 0 ≤ ω) (hG : 0 ≤ G)
    (hr : 0 < r) (hd : 7*G < 8*(d-6*r)) :
    3 < 4*x.l.A s ∧ 3 < 4*x.l.B s := by
  have hu := hc.upper hs hγ hω hG h.valid (h.left.large hγ') (h.right.large hγ')
  have hf := h.F_lo hr
  have ha := h.valid.l.a
  have hb := h.valid.l.b
  have hc := h.valid.r.a
  have hd := h.valid.r.b
  have hW : 7 < 2*x.W s := by
    apply Classical.byContradiction
    intro hn
    have hm := OrderedRing.mul_le_mul_of_nonneg_left (by grind : 2*x.W s ≤ 7) hG
    grind
  have hm := OrderedRing.mul_le_mul_of_nonneg_left
    (by unfold Side.size; grind : x.r.size s ≤ 2) (size_pos x.l s)
  unfold Box4.W at hW
  unfold Side.size at *
  grind

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem A_part (s : List V) (u : Side V R) (P : V → Prop) :
    (u.cut P).A s + (u.cut (fun v => ¬P v)).A s=u.A s := by
  unfold Side.A Side.cut
  simp only [sq_cut]
  exact mass_partition _ _ _

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem B_part (s : List V) (u : Side V R) (P : V → Prop) :
    (u.cut P).B s + (u.cut (fun v => ¬P v)).B s=u.B s := by
  unfold Side.B Side.cut
  simp only [sq_cut]
  exact mass_partition _ _ _

theorem Candidate.descend (h : Candidate s es q ω γ G r d x)
    (hs : PositiveRoots R) (hc : Ceiling s es q γ ω G) (hl : Linear s es q)
    (hγ : 0 < γ) (hγ' : 2*(γ*γ) ≤ 1) (hω : 0 ≤ ω) (hG : 0 ≤ G)
    (hr : 0 < r) (hd : 7*G < 8*(d-6*r)) (hr' : 4*(r*r) ≤ 1)
    (hp : Matched x q P) (ht : (x.l.cut (fun v => ¬P v)).size s ≤ r*r) :
    Candidate s es q ω γ G r d (x.cut q P) := by
  let X := x.cut q P
  let Y := x.cut q (fun v => ¬P v)
  have hs' := h.score.cut hs hc hl h.valid hγ hω hG (h.right.large hγ') hp
  change Candidate s es q ω γ G r d X
  have h₁ := h.mass_big hs hc hγ hγ' hω hG hr hd
  have h₂ : X.l.A s + Y.l.A s = x.l.A s := A_part _ _ _
  have h₃ : X.l.B s + Y.l.B s = x.l.B s := B_part _ _ _
  have ha := A_pos Y.l s
  have hb := B_pos Y.l s
  change Y.l.A s+Y.l.B s ≤ r*r at ht
  refine ⟨h.valid.cut q P,by unfold Bulk; grind,h.right,?_,hs'⟩
  have hy : Valid s es ω Y := h.valid.cut _ _
  have h₄ := young_small (hl.sublist hy.sub) hr (.inl (by grind))
  obtain ⟨hf,_,hq⟩ := hp.parts s
  change X.F q + Y.F q = _ at hf
  change X.Q s q + (Y.l.size s + Y.E q + Y.flip.E (switch q)) = _ at hq
  have h₅ := h.dense
  rw [← hf,← hq] at h₅
  grind

theorem Score.tiny (h : Score s q γ G x) {p : R}
    (hr : Bulk s x.r) (hγ : 0 < γ) (hG : 0 ≤ G)
    (hd : 8*p+28*γ ≤ G*(r*r)) (hf : x.F q ≤ 2*p) (hg : 0 < G) :
    x.l.size s ≤ r*r := by
  have hh := h.bound hγ
  have h₁ : 1 ≤ x.r.size s := by unfold Side.size; unfold Bulk at hr; grind
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_left h₁ (size_pos x.l s)
  have h₃ := OrderedRing.mul_le_mul_of_nonneg_left h₂ hG
  unfold Box4.W at hh
  apply le_mul_cancel hg
  grind

theorem W_large {p : R} (ha : Large s p x.l) (hb : Large s p x.r) :
    4*((p*p)*(p*p)) ≤ x.W s := by
  unfold Large at ha hb
  have hp := sq_nonneg p
  have h := mul_le (by grind : 0 ≤ 2*(p*p)) (by grind : 0 ≤ 2*(p*p))
    (by unfold Side.size; grind : 2*(p*p) ≤ x.l.size s)
    (by unfold Side.size; grind : 2*(p*p) ≤ x.r.size s)
  unfold Box4.W
  grind

theorem Score.normal_lower {p : R} (h : Score s q γ G x)
    (hγ : 0 < γ) (he : γ=(p*p)*((p*p)*(p*p))) (hg : 7*(p*p) ≤ G)
    (hl : Large s p x.l) (hr : Large s p x.r)
    (ha : Normalized s γ ω x.l u z) (hb : Normalized s γ ω x.r v t) :
    G - 7*(p*p) ≤ total x.es q u.a u.b v.a v.b := by
  have hw := W_large hl hr
  have hh := h.bound hγ
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_left hw (sq_nonneg p)
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_left (scale_W (x := x) ha hb)
    (by grind : 0 ≤ G-7*(p*p))
  have h₃ := scale_F (x := x) q ha hb
  apply le_mul_cancel (OrderedRing.mul_pos ha.pos hb.pos)
  grind

/-- Explicit slack requirements, all witnessed below from 0 < 128r ≤ d ≤ 1
with p=r³, γ=p⁶ and G=d+γ. -/
structure Params (r p γ d G : R) : Prop where
  rpos : 0 < r
  ppos : 0 < p
  gpos : 0 < γ
  big : 0 < G
  rsmall : 4*(r*r) ≤ 1
  gsmall : 2*(γ*γ) ≤ 1
  gsmall' : γ*γ ≤ p*p
  bulk : 7*G < 8*(d-6*r)
  tiny : 8*p+28*γ ≤ G*(r*r)
  macroLarge : 7*(p*p)+4*(16*r) ≤ G
  gain : 4*(4*(256*p))=(16*r)*(16*r)*(16*r)
  pow : γ=(p*p)*((p*p)*(p*p))

theorem parameters {p : R} (hr : 0 < r) (hd : 128*r ≤ d) (hd' : d ≤ 1)
    (hp : p=r*r*r) (hγ : γ=(p*p)*((p*p)*(p*p))) (hG : G=d+γ) :
    Params r p γ d G := by
  have h₁ := OrderedRing.mul_pos hr hr
  have h₂ : 0 < p := by rw [hp]; exact OrderedRing.mul_pos h₁ hr
  have h₃ := OrderedRing.mul_pos h₂ h₂
  have h₄ : 0 < γ := by rw [hγ]; exact OrderedRing.mul_pos h₃ (OrderedRing.mul_pos h₃ h₃)
  have h₅ := OrderedRing.mul_le_mul_of_nonneg_right (by grind : r ≤ 1) (by grind : 0 ≤ r)
  have h₆ := OrderedRing.mul_le_mul_of_nonneg_right (by grind : r*r ≤ 1) (by grind : 0 ≤ r)
  have h₇ := OrderedRing.mul_le_mul_of_nonneg_right (by grind : p ≤ 1) (by grind : 0 ≤ p)
  have h₈ := OrderedRing.mul_le_mul_of_nonneg_right (by grind : p*p ≤ 1) (sq_nonneg p)
  have h₉ := OrderedRing.mul_le_mul_of_nonneg_right (by grind : p*p*(p*p) ≤ 1) (sq_nonneg p)
  have h₁₀ := OrderedRing.mul_le_mul_of_nonneg_right (by grind : γ ≤ 1) (by grind : 0 ≤ γ)
  have h₁₁ := OrderedRing.mul_le_mul_of_nonneg_right (by grind : 128*r ≤ G) (sq_nonneg r)
  exact ⟨hr,h₂,h₄,by grind,by grind,by grind,by grind,by grind,by grind,by grind,
    by grind,hγ⟩

theorem Large.mono {p : R} (h : Large s p u) (hp : γ*γ ≤ p*p) : Large s γ u := by
  unfold Large at *
  grind

theorem Candidate.start (hl : Linear s x.es q)
    (ha : Unit s x.l) (hb : Unit s x.r)
    (h₁ : ∀ v, x.l.a v ≤ ω ∧ x.l.b v ≤ ω)
    (h₂ : ∀ v, x.r.a v ≤ ω ∧ x.r.b v ≤ ω)
    (hγ : 0 < γ) (hr : 0 < r) :
    Candidate s x.es q ω γ (x.F q + γ) r (x.F q) x := by
  have hA : x.l.A s=1 := ha.a.2
  have hB : x.l.B s=1 := ha.b.2
  have hC : x.r.A s=1 := hb.a.2
  have hD : x.r.B s=1 := hb.b.2
  have hv : Valid s x.es ω x := ⟨.refl _,⟨fun v => ⟨ha.a.1 v,ha.b.1 v⟩,h₁,by grind,by grind⟩,
    ⟨fun v => ⟨hb.a.1 v,hb.b.1 v⟩,h₂,by grind,by grind⟩⟩
  have hq := Q_six hv hl
  have hW : x.W s=4 := by unfold Box4.W Side.size; rw [hA,hB,hC,hD]; grind
  have hp := OrderedRing.mul_nonneg (by grind : 0 ≤ r) (by grind : 0 ≤ 6-x.Q s q)
  have hp' := OrderedRing.mul_nonneg (by grind : 0 ≤ γ) (by grind : 0 ≤ 6-x.Q s q)
  exact ⟨hv,by unfold Bulk; grind,by unfold Bulk; grind,by grind,by unfold Score; rw [hW]; grind⟩

end CapBinary101

#print axioms CapBinary101.Matched.parts
#print axioms CapBinary101.young_small
#print axioms CapBinary101.norm_exists
#print axioms CapBinary101.normalize
#print axioms CapBinary101.Ceiling.upper
#print axioms CapBinary101.Score.cut
#print axioms CapBinary101.Candidate.mass_big
#print axioms CapBinary101.Candidate.descend
#print axioms CapBinary101.Score.tiny
#print axioms CapBinary101.Score.normal_lower
#print axioms CapBinary101.parameters
#print axioms CapBinary101.Candidate.start
