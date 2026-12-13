import CapBinary101

/-!
# Extraction of the large matched blocks

This stage uses the actual edge sublists and the binary potentials. There
is no assumption of near-uniform marginals, label counts or a bounded
number of successive dominant cuts.
-/

namespace CapLabels101
open Lean.Grind CapChart101 CapRoles101 CapRank101 CapBinary101

variable {R V I : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

variable {s : List V} {es : List I} {x : Box4 I V R} {q : I → Quad V}
  {C : V → V → Prop} {P : V → Prop} {ω γ G r d p : R}

/-- An equivalence on a subset, false for inactive vertices. -/
structure Classes (C : V → V → Prop) : Prop where
  symm : ∀ {a b}, C a b → C b a
  trans : ∀ {a b c}, C a b → C b c → C a c

def Live (x : Box4 I V R) (q : I → Quad V) (C : V → V → Prop) :=
  ∀ e ∈ x.es, C (q e).a (q e).b

def Good (s : List V) (u : Side V R) (p : R) (C : V → V → Prop) (v : V) :=
  C v v ∧ Large s p (u.cut (C v))

omit [Field R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem Classes.eq {a b : V} (hc : Classes C) (h : C a b) : C a=C b := by
  funext z
  exact propext ⟨fun h' => hc.trans (hc.symm h) h',fun h' => hc.trans h h'⟩

omit [Field R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem Classes.matched (hc : Classes C) (h : Live x q C) (v : V) :
    Matched x q (C v) := by
  intro e he
  exact ⟨fun h' => hc.trans h' (h e he),fun h' => hc.trans h' (hc.symm (h e he))⟩

theorem bad_fibre (s : List V) (p : R) (a b : V → R) (C : V → V → Prop)
    (hb : sq s b ≤ 1) :
    mass (cart s s) (joint a b (fun x y =>
      C y x ∧ sq s (fun z => mask (C y z) (a z)) < p*p)) ≤ p*p := by
  let μ := fun y => sq s (fun z => mask (C y z) (a z))
  have hs (y : V) : mass s (fun x => joint a b (fun x' y' =>
      C y' x' ∧ μ y' < p*p) (x,y)) ≤ p*p*(b y*b y) := by
    by_cases h : μ y < p*p
    · have he (x : V) : joint a b (fun x' y' => C y' x' ∧ μ y' < p*p) (x,y) =
          (mask (C y x) (a x)*mask (C y x) (a x))*(b y*b y) := by
        unfold joint
        simp only [h,and_true]
        by_cases he : C y x
        · rw [mask_true he,mask_true he]
        · rw [mask_false he,mask_false he]; grind
      simp only [he,mass_mul_right]
      exact OrderedRing.mul_le_mul_of_nonneg_right (by unfold μ sq at h; grind) (sq_nonneg _)
    · have he (x : V) : joint a b (fun x' y' => C y' x' ∧ μ y' < p*p) (x,y) = 0 :=
        mask_false (fun h' => h h'.2) _
      simp only [he,mass_zero]
      exact OrderedRing.mul_nonneg (sq_nonneg _) (sq_nonneg _)
  rw [mass_cart]
  have hh := mass_le s (f := fun y => mass s (fun x => joint a b
    (fun x' y' => C y' x' ∧ μ y' < p*p) (x,y))) (g := fun y => p*p*(b y*b y))
    (fun y _ => hs y)
  rw [mass_mul] at hh
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_left hb (sq_nonneg p)
  exact Std.IsPreorder.le_trans _ _ _ hh (by unfold sq at h₁; grind)

theorem restricted_pair (l : List I) (s : List V) (X Y : I → V) (a b : V → R)
    (C : V → V → Prop) (p : R) (hb : sq s b ≤ 1)
    (hd : l.Nodup) (hm : ∀ e ∈ l, X e ∈ s ∧ Y e ∈ s)
    (hi : ∀ e ∈ l, ∀ e' ∈ l, (X e,Y e)=(X e',Y e') → e=e') :
    mass l (fun e => joint a b (fun x y => C y x ∧
      sq s (fun z => mask (C y z) (a z)) < p*p) (X e,Y e)) ≤ p*p := by
  let f := joint a b (fun x y => C y x ∧ sq s (fun z => mask (C y z) (a z)) < p*p)
  have h₁ := mass_inj l (cart s s) (fun e => (X e,Y e)) f
    (fun _ => mask_nonneg _ (OrderedRing.mul_nonneg (sq_nonneg _) (sq_nonneg _))) hd
    (fun e he => cart_mem (hm e he).1 (hm e he).2) hi
  exact Std.IsPreorder.le_trans _ _ _ h₁ (bad_fibre s p a b C hb)

private theorem cover {u : Side V R} {a b : V} (hc : Classes C) (hab : C a b)
    (hbad : ¬Good s u p C a) :
    (u.a a*u.a a)*(u.b b*u.b b) ≤
      joint u.a u.b (fun x y => C y x ∧ sq s (fun z => mask (C y z) (u.a z)) < p*p) (a,b) +
      joint u.b u.a (fun x y => C y x ∧ sq s (fun z => mask (C y z) (u.b z)) < p*p) (b,a) := by
  have hba := hc.symm hab
  have haa := hc.trans hab hba
  have he := hc.eq hab
  have h₁ : sq s (fun z => mask (C b z) (u.a z)) < p*p ∨
      sq s (fun z => mask (C a z) (u.b z)) < p*p := by
    rw [← he]
    unfold Good Large Side.A Side.B Side.cut at hbad
    simp only at hbad
    grind
  have h₂ := OrderedRing.mul_nonneg (sq_nonneg (u.a a)) (sq_nonneg (u.b b))
  have h₃ := OrderedRing.mul_nonneg (sq_nonneg (u.b b)) (sq_nonneg (u.a a))
  unfold joint
  simp only [hab,hba,true_and]
  rcases h₁ with h|h
  · rw [mask_true h]
    have h₄ := mask_nonneg (sq s (fun z => mask (C a z) (u.b z)) < p*p) h₃
    grind
  · rw [mask_true h]
    have h₄ := mask_nonneg (sq s (fun z => mask (C b z) (u.a z)) < p*p) h₂
    grind

theorem bad_energy (hc : Classes C) (he : Live x q C) (hv : Valid s es ω x)
    (hl : Linear s es q) (hp : Matched x q P)
    (hb : ∀ e ∈ x.es, P (q e).a → ¬ Good s x.l p C (q e).a) :
    (x.cut q P).E q ≤ 2*(p*p) := by
  let y := x.cut q P
  have hy : Linear s y.es q := hl.sublist (hv.cut q P).sub
  let A := fun e => (q e).a
  let B := fun e => (q e).b
  have hm (e : I) (he : e ∈ y.es) : A e ∈ s ∧ B e ∈ s :=
    ⟨(hy.members e he).1,(hy.members e he).2.1⟩
  have h₁ := restricted_pair y.es s A B x.l.a x.l.b C p hv.l.b hy.nodup hm hy.ab
  have h₂ := restricted_pair y.es s B A x.l.b x.l.a C p hv.l.a hy.nodup
    (fun e he => (hm e he).symm)
    (fun e he e' he' hv => hy.ab e he e' he' (congrArg Prod.swap hv))
  let X := fun e => joint x.l.a x.l.b
    (fun u v => C v u ∧ sq s (fun z => mask (C v z) (x.l.a z)) < p*p) (A e,B e)
  let Y := fun e => joint x.l.b x.l.a
    (fun u v => C v u ∧ sq s (fun z => mask (C v z) (x.l.b z)) < p*p) (B e,A e)
  have h₃ : (x.cut q P).E q ≤ mass y.es (fun e => X e + Y e) := by
    rw [hp.E_cut]
    apply mass_le
    intro e he'
    obtain ⟨hm',hp'⟩ := (cut_mem x q P).mp he'
    exact cover hc (he e hm') (hb e hm' hp')
  change mass y.es X ≤ p*p at h₁
  change mass y.es Y ≤ p*p at h₂
  rw [mass_add] at h₃
  grind

theorem bad_weight (hc : Classes C) (he : Live x q C) (hv : Valid s es ω x)
    (hl : Linear s es q) (hp : Matched x q P) (hpos : 0 < p)
    (hb : ∀ e ∈ x.es, P (q e).a → ¬ Good s x.l p C (q e).a) :
    (x.cut q P).F q ≤ 2*p := by
  have h₁ := bad_energy hc he hv hl hp hb
  have h₂ := E_one (hv.cut q P).flip hl.switch
  have h₃ := young (x.cut q P) q p
  have h₄ := OrderedRing.mul_le_mul_of_nonneg_left h₂ (sq_nonneg p)
  have h₅ := sq_nonneg p
  apply le_mul_cancel hpos
  grind

structure Base (s : List V) (es : List I) (q : I → Quad V)
    (r p γ ω d G : R) : Prop where
  roots : PositiveRoots R
  linear : Linear s es q
  ωpos : 0 ≤ ω
  pars : Params r p γ d G
  ceil : Ceiling s es q γ ω G

structure Minimal (s : List V) (es : List I) (q : I → Quad V)
    (ω γ G r d : R) (x : Box4 I V R) : Prop extends Candidate s es q ω γ G r d x where
  minimal : ∀ y, Candidate s es q ω γ G r d y → x.es.length ≤ y.es.length

omit [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem Base.flip (h : Base s es q r p γ ω d G) :
    Base s es (switch q) r p γ ω d G :=
  ⟨h.roots,h.linear.switch,h.ωpos,h.pars,h.ceil.flip⟩

omit [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem Minimal.flip (h : Minimal s es q ω γ G r d x) :
    Minimal s es (switch q) ω γ G r d x.flip :=
  ⟨h.toCandidate.flip,fun y hy => h.minimal y.flip hy.flip⟩

theorem bad_size (h : Base s es q r p γ ω d G) (hx : Candidate s es q ω γ G r d x)
    (hc : Classes C) (he : Live x q C) (hp : Matched x q P)
    (hb : ∀ e ∈ x.es, P (q e).a → ¬ Good s x.l p C (q e).a) :
    (x.l.cut P).size s ≤ r*r := by
  have a := h.pars
  have hg := a.big
  have hh := hx.score.cut h.roots h.ceil h.linear hx.valid a.gpos h.ωpos
    (by grind) (hx.right.large a.gsmall) hp
  exact hh.tiny hx.right a.gpos (by grind) a.tiny
    (bad_weight hc he hx.valid h.linear hp a.ppos hb) hg

theorem good_exists (h : Base s es q r p γ ω d G) (hx : Candidate s es q ω γ G r d x)
    (hc : Classes C) (he : Live x q C) :
    ∃ v, Good s x.l p C v := by
  apply Classical.byContradiction
  intro hn
  have ht := bad_size h hx hc he (P := fun _ => True)
    (fun _ _ => Iff.rfl) (fun e _ _ hg => hn ⟨(q e).a,hg⟩)
  have hh : x.l.cut (fun _ => True) = x.l := by
    simp only [Side.cut,mask_true True.intro]
  rw [hh] at ht
  have hs := h.pars.rsmall
  have hl := hx.left
  unfold Side.size at ht
  unfold Bulk at hl
  grind

/-- If only one good label exists then the entire opposite cut is tiny.
The minimum number of edges forces every active vertex into that label. -/
theorem unique_covers (h : Base s es q r p γ ω d G) (hx : Minimal s es q ω γ G r d x)
    (hc : Classes C) (he : Live x q C) (v : V)
    (hu : ∀ w, Good s x.l p C w → C v w) :
    ∀ e ∈ x.es, C v (q e).a ∧ C v (q e).b := by
  have hm := hc.matched he v
  have ht := bad_size h hx.toCandidate hc he hm.neg
    (fun e _ hn hw => hn (hu (q e).a hw))
  have a := h.pars
  have hg := a.big
  have hy := hx.toCandidate.descend h.roots h.ceil h.linear a.gpos a.gsmall h.ωpos
    (by grind) a.rpos a.bulk a.rsmall hm ht
  have hh := hx.minimal (x.cut q (C v)) hy
  have hs := cut_sub x q (C v)
  have heq := hs.eq_of_length (Nat.le_antisymm hs.length_le hh)
  intro e h'
  have h₁ : e ∈ (x.cut q (C v)).es := heq.symm ▸ h'
  have h₂ := ((cut_mem x q (C v)).mp h₁).2
  exact ⟨h₂,(hm e h').mp h₂⟩

noncomputable def grid (x : Box4 I V R) (q : I → Quad V) (C : V → V → Prop) (a b : V) :=
  ((x.cut q (C a)).flip.cut (switch q) (C b)).flip

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem grid_sub (x : Box4 I V R) (q : I → Quad V) (C : V → V → Prop) (a b : V) :
    (grid x q C a b).es.Sublist x.es :=
  (cut_sub (x.cut q (C a)).flip (switch q) (C b)).trans (cut_sub x q (C a))

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem grid_mem (x : Box4 I V R) (q : I → Quad V) (C : V → V → Prop) (a b : V)
    {e : I} (he : e ∈ (grid x q C a b).es) :
    e ∈ x.es ∧ C a (q e).a ∧ C b (q e).c := by
  obtain ⟨h₁,h₂⟩ := (cut_mem (x.cut q (C a)).flip (switch q) (C b)).mp he
  obtain ⟨h₃,h₄⟩ := (cut_mem x q (C a)).mp h₁
  exact ⟨h₃,h₄,h₂⟩

theorem grid_score (h : Base s es q r p γ ω d G) (hx : Candidate s es q ω γ G r d x)
    (hc : Classes C) (he : Live x q C) (he' : Live x.flip (switch q) C)
    {a : V} (ha : Good s x.l p C a) (b : V) :
    Score s q γ G (grid x q C a b) := by
  have par := h.pars
  have hg := par.big
  have h₁ := hx.score.cut h.roots h.ceil h.linear hx.valid par.gpos h.ωpos
    (by grind) (hx.right.large par.gsmall) (hc.matched he a)
  have h₂ : Matched (x.cut q (C a)).flip (switch q) (C b) :=
    fun e hv => hc.matched he' b e ((cut_sub x q (C a)).subset hv)
  have h₃ := h₁.flip.cut h.roots h.ceil.flip h.linear.switch (hx.valid.cut q (C a)).flip
    par.gpos h.ωpos (by grind) (ha.2.mono par.gsmall') h₂
  exact h₃.flip

theorem grid_lower (h : Base s es q r p γ ω d G) (hx : Candidate s es q ω γ G r d x)
    (hc : Classes C) (he : Live x q C) (he' : Live x.flip (switch q) C)
    {a b : V} (ha : Good s x.l p C a) (hb : Good s x.r p C b)
    {u v : Side V R} {z t : R}
    (hu : Normalized s γ ω (x.l.cut (C a)) u z)
    (hv : Normalized s γ ω (x.r.cut (C b)) v t) :
    G - 7*(p*p) ≤ total (grid x q C a b).es q u.a u.b v.a v.b := by
  have h₁ := grid_score h hx hc he he' ha b
  have hm := h.pars.macroLarge
  have hp := h.pars.rpos
  exact h₁.normal_lower h.pars.gpos h.pars.pow (by grind) ha.2 hb.2 hu hv

theorem improved_above (h : Base s es q r p γ ω d G)
    {l : List I} {u v l₀ r₀ : Side V R} {z t : R} (hl : l.Sublist es)
    (hu : Normalized s γ ω l₀ u z) (hv : Normalized s γ ω r₀ v t)
    (hd : G - 7*(p*p) ≤ total l q u.a u.b v.a v.b)
    (hi : Improve s l q u.a u.b v.a v.b (256*p)) : False := by
  obtain ⟨a,b,ha,hb,_,hA,hB,hD⟩ := hi
  let y : Box4 I V R := ⟨⟨a,b⟩,v,l⟩
  have hγ := h.pars.gpos
  have hp := h.pars.ppos
  have hl' : Limit γ ω y.l := by
    intro w
    have h₁ := OrderedRing.mul_le_mul_of_nonneg_left (hA w) (by grind : 0 ≤ γ)
    have h₂ := OrderedRing.mul_le_mul_of_nonneg_left (hB w) (by grind : 0 ≤ γ)
    have h₃ := hu.bound w
    change γ*a w ≤ 2*ω ∧ γ*b w ≤ 2*ω
    grind
  have he : total l q a b v.a v.b ≤ G :=
    h.ceil y hl ⟨ha,hb⟩ hv.unit hl' (hv.lim h.ωpos)
  have hsq := OrderedRing.mul_pos hp hp
  grind

def Opposing (x : Box4 I V R) (q : I → Quad V) (C : V → V → Prop) : Prop :=
  ∀ a b b', C a a → C b b → C b' b' → ¬C b b' →
    ∃ f : V → R,
      (∀ e ∈ (grid x q C a b).es, f (q e).a < f (q e).b) ∧
      (∀ e ∈ (grid x q C a b').es, f (q e).b < f (q e).a)

/-- A genuine pair of good labels sharing one side is impossible. -/
theorem no_opposite (h : Base s es q r p γ ω d G) (hx : Candidate s es q ω γ G r d x)
    (hc : Classes C) (he : Live x q C) (he' : Live x.flip (switch q) C)
    (ho : Opposing x q C) {a b b' : V}
    (ha : Good s x.l p C a) (hb : Good s x.r p C b) (hb' : Good s x.r p C b') :
    C b b' := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨f,hf,hg⟩ := ho a b b' ha.1 hb.1 hb'.1 hn
  have pars := h.pars
  obtain ⟨u,z,hu⟩ := CapBinary101.normalize h.roots pars.gpos
    (hx.valid.l.cut (C a)) (ha.2.mono pars.gsmall')
  obtain ⟨v,t,hv⟩ := CapBinary101.normalize h.roots pars.gpos
    (hx.valid.r.cut (C b)) (hb.2.mono pars.gsmall')
  obtain ⟨v',t',hv'⟩ := CapBinary101.normalize h.roots pars.gpos
    (hx.valid.r.cut (C b')) (hb'.2.mono pars.gsmall')
  have hd := grid_lower h hx hc he he' ha hb hu hv
  have hd' := grid_lower h hx hc he he' ha hb' hu hv'
  have hl := (grid_sub x q C a b).trans hx.valid.sub
  have hl' := (grid_sub x q C a b').trans hx.valid.sub
  have hr := pars.rpos
  have hr' := pars.macroLarge
  have hh := opposing_increment h.roots (h.linear.sublist hl) (h.linear.sublist hl')
    hu.unit.a hu.unit.b hv.unit.a hv.unit.b hv'.unit.a hv'.unit.b f hf hg
    (k := 16*r) (t := 256*p) (by grind) pars.gain (by grind) (by grind)
  rcases hh with hi|hi
  · exact improved_above h hl hu hv hd hi
  · exact improved_above h hl' hu hv' hd' hi

def Covered (x : Box4 I V R) (q : I → Quad V) (C : V → V → Prop) :=
  ∃ v, ∀ e ∈ x.es, C v (q e).a ∧ C v (q e).b

/-- In a minimal candidate all active vertices on the left must belong to
one label. This uses an opposite-order comparison on the *other* side. -/
theorem covered (h : Base s es q r p γ ω d G) (hx : Minimal s es q ω γ G r d x)
    (hc : Classes C) (he : Live x q C) (he' : Live x.flip (switch q) C)
    (ho : Opposing x.flip (switch q) C) :
    Covered x q C := by
  obtain ⟨a,ha⟩ := good_exists h hx.toCandidate hc he
  obtain ⟨b,hb⟩ := good_exists h.flip hx.toCandidate.flip hc he'
  exact ⟨a,unique_covers h hx hc he a
    (fun _ hg => no_opposite h.flip hx.toCandidate.flip hc he' he ho hb ha hg)⟩

structure LabelTest (x : Box4 I V R) (q : I → Quad V) (C : V → V → Prop) : Prop where
  classes : Classes C
  left : Live x q C
  right : Live x.flip (switch q) C
  order : Opposing x q C
  order' : Opposing x.flip (switch q) C
  split : Covered x q C → Covered x.flip (switch q) C → False

theorem no_minimal (h : Base s es q r p γ ω d G) (hx : Minimal s es q ω γ G r d x)
    (hs : LabelTest x q C) : False :=
  hs.split (covered h hx hs.classes hs.left hs.right hs.order')
    (covered h.flip hx.flip hs.classes hs.right hs.left hs.order)

def Restrict (t : List V) (rel : V → V → Prop) (v w : V) :=
  v ∈ t ∧ w ∈ t ∧ rel v w

def Active (es : List I) (q : I → Quad V) (v : V) := ∃ e ∈ es, (q e).Uses v

variable {t : List V} {role : V → Role} {rel : V → V → Prop}

omit [Field R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
private theorem own_role {v : V} (h : Active x.es q v) (hr : ∀ e ∈ x.es, (q e).Aligned role)
    {a b : V} (ha : ∀ e ∈ x.es, C a (q e).a ∧ C a (q e).b)
    (hb : ∀ e ∈ x.es, C b (q e).c ∧ C b (q e).d) :
    (role v = .A ∨ role v = .B) ∧ C a v ∨ (role v = .C ∨ role v = .D) ∧ C b v := by
  obtain ⟨e,he,hv⟩ := h
  have h₁ := hr e he
  have h₂ := ha e he
  have h₃ := hb e he
  unfold Quad.Aligned Positioned at h₁
  unfold Quad.Uses at hv
  grind

omit [LE R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
private theorem active_split (hs : Split R t role (Edges x.es q) rel)
    (ha : ∀ v ∈ t, Active x.es q v) (hr : ∀ e ∈ x.es, (q e).Aligned role)
    (hl : Covered x q (Restrict t rel)) (hr' : Covered x.flip (switch q) (Restrict t rel)) :
    False := by
  obtain ⟨v,hv,w,hw,he,hn⟩ := hs.nontrivial
  obtain ⟨a,h₁⟩ := hl
  obtain ⟨b,h₂⟩ := hr'
  have hv' := own_role (x := x) (b := b) (ha v hv) hr h₁ h₂
  have hw' := own_role (x := x) (b := b) (ha w hw) hr h₁ h₂
  have hh (u : V) (hp : Restrict t rel u v) (hq : Restrict t rel u w) : False :=
    hn (hs.trans v hv u hp.1 w hw (hs.symm u hp.1 v hv hp.2.2) hq.2.2)
  rcases hv' with ⟨hv',h₃⟩|⟨hv',h₃⟩ <;> rcases hw' with ⟨hw',h₄⟩|⟨hw',h₄⟩
  · exact hh a h₃ h₄
  · grind
  · grind
  · exact hh b h₃ h₄

theorem label_test (hs : Split R t role (Edges x.es q) rel)
    (ha : ∀ v ∈ t, Active x.es q v) (hr : ∀ e ∈ x.es, (q e).Aligned role)
    (hm : ∀ e ∈ x.es, (q e).InList t) :
    LabelTest x q (Restrict t rel) := by
  let D := Restrict t rel
  have hc : Classes D := by
    refine ⟨?_,?_⟩
    · intro a b h
      exact ⟨h.2.1,h.1,hs.symm a h.1 b h.2.1 h.2.2⟩
    · intro a b c h h'
      exact ⟨h.1,h'.2.1,hs.trans a h.1 b h.2.1 c h'.2.1 h.2.2 h'.2.2⟩
  have hm' (e : I) (he : e ∈ x.es) : D (q e).a (q e).b ∧ D (q e).c (q e).d := by
    have h₁ := hm e he
    have h₂ := hs.matched (q e).a (q e).b (q e).c (q e).d ⟨e,he,rfl⟩
    exact ⟨⟨h₁.1,h₁.2.1,h₂.1⟩,⟨h₁.2.2.1,h₁.2.2.2,h₂.2⟩⟩
  refine ⟨hc,fun e he => (hm' e he).1,fun e he => (hm' e he).2,?_,?_,
    active_split hs ha hr⟩
  · intro a b b' hₐ hₑ hₑ' hn
    obtain ⟨f,hf,hg⟩ := hs.opp a hₐ.1 b hₑ.1 a hₐ.1 b' hₑ'.1
      (.inl ⟨hₐ.2.2,fun h => hn ⟨hₑ.1,hₑ'.1,h⟩⟩)
    refine ⟨f,?_,?_⟩
    · intro e he
      obtain ⟨h₁,h₂,h₃⟩ := grid_mem x q D a b he
      exact (hf (q e).a (q e).b (q e).c (q e).d ⟨e,h₁,rfl⟩
        (hc.symm h₂).2.2 (hc.symm h₃).2.2).1
    · intro e he
      obtain ⟨h₁,h₂,h₃⟩ := grid_mem x q D a b' he
      have hh := (hg (q e).a (q e).b (q e).c (q e).d ⟨e,h₁,rfl⟩
        (hc.symm h₂).2.2 (hc.symm h₃).2.2).1
      grind
  · intro a b b' hₐ hₑ hₑ' hn
    obtain ⟨f,hf,hg⟩ := hs.opp b hₑ.1 a hₐ.1 b' hₑ'.1 a hₐ.1
      (.inr ⟨fun h => hn ⟨hₑ.1,hₑ'.1,h⟩,hₐ.2.2⟩)
    refine ⟨f,?_,?_⟩
    · intro e he
      obtain ⟨h₁,h₂,h₃⟩ := grid_mem x.flip (switch q) D a b he
      exact (hf (q e).a (q e).b (q e).c (q e).d ⟨e,h₁,rfl⟩
        (hc.symm h₃).2.2 (hc.symm h₂).2.2).2
    · intro e he
      obtain ⟨h₁,h₂,h₃⟩ := grid_mem x.flip (switch q) D a b' he
      have hh := (hg (q e).a (q e).b (q e).c (q e).d ⟨e,h₁,rfl⟩
        (hc.symm h₃).2.2 (hc.symm h₂).2.2).2
      change f (q e).d < f (q e).c
      grind

def Repeats (l : List I) (π : I → V) := ∃ e ∈ l, ∃ f ∈ l, π e ≠ π f

def Rich (l : List I) (q : I → Quad V) :=
  Repeats l (fun e => (q e).a) ∧ Repeats l (fun e => (q e).b) ∧
  Repeats l (fun e => (q e).c) ∧ Repeats l (fun e => (q e).d)

private theorem one_projection {l : List I} {u : Side V R} (hu : Legal s ω u)
    (a b : I → V) (hd : l.Nodup) (hm : ∀ e ∈ l, a e ∈ s ∧ b e ∈ s)
    (hi : ∀ e ∈ l, ∀ f ∈ l, (a e,b e)=(a f,b f) → e=f)
    (h : ¬Repeats l a) :
    mass l (fun e => (u.a (a e)*u.a (a e))*(u.b (b e)*u.b (b e))) ≤ ω*ω := by
  have hinj (e : I) (he : e ∈ l) (f : I) (hf : f ∈ l) (heq : b e=b f) : e=f := by
    have ha : a e=a f := by
      apply Classical.byContradiction
      intro hn
      exact h ⟨e,he,f,hf,hn⟩
    exact hi e he f hf (by rw [ha,heq])
  have h₁ := mass_inj l s b (fun v => u.b v*u.b v)
    (fun _ => sq_nonneg _) hd (fun e he => (hm e he).2) hinj
  have h₂ := mass_le l
    (f := fun e => u.a (a e)*u.a (a e)*(u.b (b e)*u.b (b e)))
    (g := fun e => ω*ω*(u.b (b e)*u.b (b e))) (fun e _ =>
      OrderedRing.mul_le_mul_of_nonneg_right
        (mul_le (hu.lo _).1 (hu.lo _).1 (hu.hi _).1 (hu.hi _).1) (sq_nonneg _))
  rw [mass_mul] at h₂
  have hb : mass s (fun v => u.b v*u.b v) ≤ 1 := hu.b
  have h₃ := OrderedRing.mul_le_mul_of_nonneg_left (Std.IsPreorder.le_trans _ _ _ h₁ hb)
    (sq_nonneg ω)
  grind

theorem both_vary (hv : Valid s es ω x) (hl : Linear s es q) (hF : ω < x.F q)
    (hω : 0 < ω) : Repeats x.es (fun e => (q e).a) ∧ Repeats x.es (fun e => (q e).b) := by
  have he : ω*ω < x.E q := by
    have h₁ := OrderedRing.mul_lt_mul_of_pos_left hF hω
    have h₂ := young x q ω
    have h₃ := OrderedRing.mul_le_mul_of_nonneg_left (E_one hv.flip hl.switch) (sq_nonneg ω)
    grind
  have h := hl.sublist hv.sub
  constructor
  · apply Classical.byContradiction
    intro hn
    have h₁ : x.E q ≤ ω*ω := one_projection hv.l (fun e => (q e).a) (fun e => (q e).b)
      h.nodup (fun e he => ⟨(h.members e he).1,(h.members e he).2.1⟩) h.ab hn
    grind
  · apply Classical.byContradiction
    intro hn
    have hv' : Legal s ω (⟨x.l.b,x.l.a⟩ : Side V R) :=
      ⟨fun v => (hv.l.lo v).symm,fun v => (hv.l.hi v).symm,hv.l.b,hv.l.a⟩
    have h₁ := one_projection hv' (fun e => (q e).b) (fun e => (q e).a)
      h.nodup (fun e he => ⟨(h.members e he).2.1,(h.members e he).1⟩)
      (fun e he f hf heq => h.ab e he f hf (congrArg Prod.swap heq)) hn
    have h₂ : x.E q ≤ ω*ω := by
      refine Std.IsPreorder.le_trans _ _ _ ?_ h₁
      apply mass_le
      intro e _
      simp only
      grind
    grind

theorem all_vary (hv : Valid s es ω x) (hl : Linear s es q) (hF : ω < x.F q)
    (hω : 0 < ω) : Rich x.es q := by
  have hl' := both_vary hv hl hF hω
  have hr' := both_vary hv.flip hl.switch (by rw [F_flip]; exact hF) hω
  exact ⟨hl'.1,hl'.2,hr'⟩

theorem rich_size {l : List I} (h : Rich l q) (hr : ∀ e ∈ l, (q e).Aligned role)
    (hm : ∀ e ∈ l, (q e).InList t) : 5 ≤ t.length := by
  obtain ⟨e,he,f,hf,hn⟩ := h.1
  let w := [(q e).a,(q f).a,(q e).b,(q e).c,(q e).d]
  have hw : w.Nodup := by
    have ha := hr e he
    have hb := hr f hf
    unfold Quad.Aligned Positioned at *
    simp only [w,List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]
    grind
  have hs : w ⊆ t := by
    have ha := hm e he
    have hb := hm f hf
    unfold Quad.InList at *
    intro y hy
    simp only [w,List.mem_cons,List.not_mem_nil] at hy
    grind
  exact hw.length_le_of_subset hs

/-- Only the actual active vertex list of a surviving family is used.
Each of the four slots takes at least two values. -/
def Hereditary (R : Type) [Field R] [LT R] (s : List V) (es : List I)
    (q : I → Quad V) (role : V → Role) :=
  ∀ t : List V, t ⊆ s → t.Nodup → 5 ≤ t.length →
  ∀ l : List I, l ⊆ es → l ≠ [] → Rich l q →
  (∀ e ∈ l, (q e).InList t) → (∀ v ∈ t, Active l q v) →
    ∃ rel, Split R t role (Edges l q) rel

theorem active_test (hs : Hereditary R s es q role) (hd : s.Nodup)
    (hr : ∀ e ∈ es, (q e).Aligned role) (hl : Linear s es q) (hsub : x.es.Sublist es)
    (hv : Rich x.es q) : ∃ C, LabelTest x q C := by
  let t := choose s (Active x.es q)
  have ht : t.Sublist s := sub_choose _ _
  have ha (v : V) (h : v ∈ t) : Active x.es q v := ((mem_choose _ _).mp h).2
  have hm (e : I) (he : e ∈ x.es) : (q e).InList t := by
    have h := hl.members e (hsub.subset he)
    exact ⟨(mem_choose _ _).mpr ⟨h.1,e,he,.inl rfl⟩,
      (mem_choose _ _).mpr ⟨h.2.1,e,he,.inr (.inl rfl)⟩,
      (mem_choose _ _).mpr ⟨h.2.2.1,e,he,.inr (.inr (.inl rfl))⟩,
      (mem_choose _ _).mpr ⟨h.2.2.2,e,he,.inr (.inr (.inr rfl))⟩⟩
  have hr' (e : I) (he : e ∈ x.es) := hr e (hsub.subset he)
  have hp : x.es ≠ [] := by
    obtain ⟨e,he,_⟩ := hv.1
    exact List.ne_nil_of_mem he
  obtain ⟨rel,hrel⟩ := hs t ht.subset (hd.sublist ht) (rich_size hv hr' hm)
    x.es hsub.subset hp hv hm ha
  exact ⟨_,label_test hrel ha hr' hm⟩

omit [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem minimal_exists (h : Candidate s es q ω γ G r d x) :
    ∃ y, Minimal s es q ω γ G r d y := by
  suffices hh : ∀ n : Nat, ∀ z, Candidate s es q ω γ G r d z → z.es.length=n →
      ∃ y, Minimal s es q ω γ G r d y from hh _ x h rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro z hz he
    by_cases hm : ∃ y, Candidate s es q ω γ G r d y ∧ y.es.length < n
    · obtain ⟨y,hy,hn⟩ := hm
      exact ih _ hn y hy rfl
    · refine ⟨z,hz,?_⟩
      intro y hy
      rw [he]
      have hh : ¬ y.es.length < n := fun hn => hm ⟨y,hy,hn⟩
      omega

/-- A fully finite one-step density increment, starting only from a
hereditary matched geometric split, linear pairs, and diffuse ℓ²-unit
weights. No assumptions about the existence or density of blocks remain. -/
theorem increment (hs : Hereditary R s x.es q role) (hd : s.Nodup)
    (hr : ∀ e ∈ x.es, (q e).Aligned role) (hl : Linear s x.es q)
    (hn : PositiveRoots R) (h₁ : CapBinary101.Unit s x.l) (h₂ : CapBinary101.Unit s x.r)
    (hw : 0 < ω) (hsw : ω ≤ 32*r)
    (hlw : ∀ v, x.l.a v ≤ ω ∧ x.l.b v ≤ ω)
    (hrw : ∀ v, x.r.a v ≤ ω ∧ x.r.b v ≤ ω)
    (hpos : 0 < r) (hF : 128*r ≤ x.F q)
    (hp : p=r*r*r) (hγ : γ=(p*p)*((p*p)*(p*p))) :
    ∃ y : Box4 I V R, y.es.Sublist x.es ∧ CapBinary101.Unit s y.l ∧ CapBinary101.Unit s y.r ∧
      Limit γ ω y.l ∧ Limit γ ω y.r ∧ x.F q + γ < y.F q := by
  apply Classical.byContradiction
  intro hno
  have hmax : x.F q ≤ 1 := total_le_one hl h₁.a h₁.b h₂.a h₂.b
  have pars := parameters hpos hF hmax hp hγ (G := x.F q+γ) rfl
  have hc : Ceiling s x.es q γ ω (x.F q+γ) := by
    intro y hy ha hb hu hv
    apply Classical.byContradiction
    intro h
    exact hno ⟨y,hy,ha,hb,hu,hv,by grind⟩
  have base : Base s x.es q r p γ ω (x.F q) (x.F q+γ) := ⟨hn,hl,by grind,pars,hc⟩
  obtain ⟨y,hy⟩ := minimal_exists (Candidate.start hl h₁ h₂ hlw hrw pars.gpos hpos)
  have hlow := hy.toCandidate.F_lo hpos
  have hv := all_vary hy.valid hl (by grind) hw
  obtain ⟨C,hC⟩ := active_test (x := y) hs hd hr hl hy.valid.sub hv
  exact no_minimal base hy hC

def slack (γ : R) : Nat → R
  | 0 => 0
  | n+1 => slack γ n+γ

def threshold (r γ : R) : Nat → R
  | 0 => 32*r
  | n+1 => γ*threshold r γ n/2

theorem threshold_step (r γ : R) (n : Nat) :
    2*threshold r γ (n+1) = γ*threshold r γ n := by
  have he : (γ*threshold r γ n/2)*2 = γ*threshold r γ n :=
    Field.div_mul_cancel (by grind)
  rw [threshold]
  grind

theorem threshold_bound (h : Params r p γ d G) (n : Nat) :
    0 < threshold r γ n ∧ threshold r γ n ≤ 32*r := by
  induction n with
  | zero => rw [threshold]; have := h.rpos; grind
  | succ n ih =>
    have he := threshold_step r γ n
    have hp := OrderedRing.mul_pos h.gpos ih.1
    have hγ : γ ≤ 1 := by
      have hg := h.gsmall
      have hs := sq_nonneg (γ-1)
      grind
    have hh := OrderedRing.mul_le_mul_of_nonneg_right hγ (by grind : 0 ≤ threshold r γ n)
    grind

omit [LE R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem Hereditary.sub (hs : Hereditary R s es q role) {l : List I} (hl : l.Sublist es) :
    Hereditary R s l q role :=
  fun t ht h₁ h₂ es' he' => hs t ht h₁ h₂ es' (fun _ h => hl.subset (he' h))

theorem smaller_limit {u : Side V R} {n : Nat} (hg : 0 < γ)
    (h : Limit γ (threshold r γ (n+1)) u) :
    ∀ v, u.a v ≤ threshold r γ n ∧ u.b v ≤ threshold r γ n := by
  intro v
  have h₁ := h v
  have he := threshold_step r γ n
  constructor <;> apply le_mul_cancel hg <;> grind

theorem iterate (hs : Hereditary R s x.es q role) (hd : s.Nodup)
    (hr : ∀ e ∈ x.es, (q e).Aligned role) (hl : Linear s x.es q)
    (hn : PositiveRoots R) (h₁ : CapBinary101.Unit s x.l) (h₂ : CapBinary101.Unit s x.r)
    (hpos : 0 < r) (hF : 128*r ≤ x.F q)
    (hp : p=r*r*r) (hγ : γ=(p*p)*((p*p)*(p*p)))
    (n : Nat)
    (hlw : ∀ v, x.l.a v ≤ threshold r γ n ∧ x.l.b v ≤ threshold r γ n)
    (hrw : ∀ v, x.r.a v ≤ threshold r γ n ∧ x.r.b v ≤ threshold r γ n) :
    x.F q + slack γ n ≤ 1 := by
  induction n generalizing x with
  | zero =>
    rw [slack]
    have h : x.F q ≤ 1 := total_le_one hl h₁.a h₁.b h₂.a h₂.b
    grind
  | succ n ih =>
    have hmax : x.F q ≤ 1 := total_le_one hl h₁.a h₁.b h₂.a h₂.b
    have par := parameters hpos hF hmax hp hγ (G := x.F q+γ) rfl
    have hw := threshold_bound par (n+1)
    obtain ⟨y,hy,ha,hb,hu,hv,hg⟩ := increment hs hd hr hl hn h₁ h₂ hw.1 hw.2
      hlw hrw hpos hF hp hγ
    have hp' := par.gpos
    have h := ih (x := y) (hs.sub hy) (fun e he => hr e (hy.subset he)) (hl.sublist hy)
      ha hb (by grind) (smaller_limit hp' hu) (smaller_limit hp' hv)
    rw [slack]
    grind

end CapLabels101

#print axioms CapLabels101.bad_fibre
#print axioms CapLabels101.bad_energy
#print axioms CapLabels101.bad_size
#print axioms CapLabels101.good_exists
#print axioms CapLabels101.unique_covers
#print axioms CapLabels101.grid_lower
#print axioms CapLabels101.no_opposite
#print axioms CapLabels101.covered
#print axioms CapLabels101.no_minimal
#print axioms CapLabels101.label_test
#print axioms CapLabels101.all_vary
#print axioms CapLabels101.rich_size
#print axioms CapLabels101.active_test
#print axioms CapLabels101.minimal_exists
#print axioms CapLabels101.increment
#print axioms CapLabels101.iterate
