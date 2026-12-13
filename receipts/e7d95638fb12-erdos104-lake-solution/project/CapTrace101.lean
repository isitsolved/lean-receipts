import CapRecords101

/-!
# Three transverse traces replace triangle removal at a supporting side

Only actual records and carrier identities of the selected cell are used.
Trace ties between different records are allowed. Anchor counts are over
carrier identities, never over deduplicated numerical trace values.
-/

namespace CapTrace101
open Lean.Grind CapChart101 CapRoles101 CapRank101 CapBinary101 CapWide101
  CapAnchors101 CapProjection101 CapGaps101 CapRecords101

variable {R V I : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

structure Patch (s : List V) (l : List I) (q : I → Quad V)
    (X Y : V → R) (w : I → R×R) (η : R) : Prop where
  ids : l.Nodup
  marks : ∀ e ∈ l, ∀ f ∈ l, w e=w f → e=f
  members : ∀ e ∈ l, ∀ v, (q e).Uses v → v ∈ s
  distinct : ∀ e ∈ l, (q e).Distinct
  unique : PairUnique l q
  hits : ∀ e ∈ l, ∀ v, (q e).Uses v → Touch X Y (w e) v
  sep : ∀ e ∈ l, Separation (8*η) X (q e)

variable {s : List V} {l : List I} {q : I → Quad V}
  {X Y : V → R} {w : I → R×R} {η k : R}

omit [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem Patch.sub (h : Patch s l q X Y w η) {l' : List I} (hl : l'.Sublist l) :
    Patch s l' q X Y w η :=
  ⟨h.ids.sublist hl,fun e he f hf => h.marks e (hl.subset he) f (hl.subset hf),
    fun e he => h.members e (hl.subset he),fun e he => h.distinct e (hl.subset he),
    fun e he f hf => h.unique e (hl.subset he) f (hl.subset hf),
    fun e he => h.hits e (hl.subset he),fun e he => h.sep e (hl.subset he)⟩

omit [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem Patch.of_cell {S : List V} {L : List I} (h : Data S L q X Y)
    (hp : Physical S L q X Y w η) (hs : ∀ e ∈ L, Separation (8*η) X (q e))
    (hl : l.Sublist L) (hm : ∀ e ∈ l, ∀ v ∈ S, Touch X Y (w e) v → v ∈ s) :
    Patch s l q X Y w η := by
  have hit (e : I) (he : e ∈ l) (v : V) (hv : (q e).Uses v) : Touch X Y (w e) v :=
    (hp.exactHits e (hl.subset he) v (h.mem (hl.subset he) hv)).mpr hv
  exact ⟨h.edges.sublist hl,fun e he f hf => hp.ids e (hl.subset he) f (hl.subset hf),
    fun e he v hv => hm e he v (h.mem (hl.subset he) hv) (hit e he v hv),
    fun e he => h.dist e (hl.subset he),fun e he f hf =>
      h.uniq e (hl.subset he) f (hl.subset hf),hit,fun e he => hs e (hl.subset he)⟩

omit [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem Patch.simple (h : Patch s l q X Y w η) {A B : I → V}
    (ha : ∀ e ∈ l, (q e).Uses (A e)) (hb : ∀ e ∈ l, (q e).Uses (B e))
    (hne : ∀ e ∈ l, A e ≠ B e) : Simple s l A B :=
  ⟨h.ids,fun e he => ⟨h.members e he _ (ha e he),h.members e he _ (hb e he)⟩,
    fun e he f hf heq heq' => h.unique e he f hf _ _ (hne e he)
      (ha e he) (hb e he) (heq.symm ▸ ha f hf) (heq'.symm ▸ hb f hf)⟩

structure Wall (R : Type) [Field R] [LE R] where
  a : R
  b : R
  c : R
  ha : Box 1 a
  hb : Box 1 b
  norm : 1 ≤ a*a+b*b

def Wall.depth (g : Wall R) (z : R×R) := g.a*z.1+g.b*z.2+g.c
def Wall.tangent (g : Wall R) (z : R×R) := g.a*z.2-g.b*z.1
def Wall.U (g : Wall R) (x : R) := g.a-g.b*x
def Wall.T (g : Wall R) (x : R) := g.a*x+g.b
def Wall.trace (g : Wall R) (X Y : V → R) (i : V) :=
  ((g.a*g.a+g.b*g.b)*Y i+g.c*g.T (X i))/g.U (X i)

def Usable (g : Wall R) (X : V → R) (η : R) (v : V) := ¬Box η (g.U (X v))

theorem Wall.bounds (g : Wall R) {x : R} (hx : Box 1 x) :
    Box 2 (g.U x) ∧ Box 2 (g.T x) := by
  have ha := g.ha
  have hb := g.hb
  have h₁ := box_mul ha hx
  have h₂ := box_mul hb hx
  unfold Wall.U Wall.T
  unfold Box at *
  grind

omit [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem Wall.det (g : Wall R) (x y : R) :
    g.T x*g.U y-g.T y*g.U x=(g.a*g.a+g.b*g.b)*(x-y) := by
  unfold Wall.T Wall.U
  grind

theorem no_two (g : Wall R) {a b : V} (ha : Box 1 (X a)) (hb : Box 1 (X b))
    (hs : ¬Box (8*η) (X a-X b)) (hp : 0 < η)
    (hu : ¬Usable g X η a) (hv : ¬Usable g X η b) : False := by
  have h₁ : Box η (g.U (X a)) := Classical.byContradiction hu
  have h₂ : Box η (g.U (X b)) := Classical.byContradiction hv
  have h₃ := box_mul (g.bounds ha).2 h₂
  have h₄ := box_mul (g.bounds hb).2 h₁
  have h₅ := g.det (X a) (X b)
  have h₆ := g.norm
  have h₇ := OrderedRing.mul_le_mul_of_nonneg_right h₆ (by grind : 0 ≤ η)
  unfold Box at *
  by_cases h : 0 ≤ X a-X b
  · have := OrderedRing.mul_le_mul_of_nonneg_right h₆ h
    grind
  · have := OrderedRing.mul_le_mul_of_nonneg_right h₆ (by grind : 0 ≤ X b-X a)
    grind

theorem trace_eq (g : Wall R) {a : V} {z : R×R} (hh : Touch X Y z a) (hη : 0 < η)
    (ha : Usable g X η a) :
    (g.trace X Y a-g.tangent z)*g.U (X a)=g.depth z*g.T (X a) := by
  have hn : g.U (X a) ≠ 0 := by unfold Usable Box at ha; grind
  have he : g.trace X Y a*g.U (X a)=(g.a*g.a+g.b*g.b)*Y a+g.c*g.T (X a) :=
    Field.div_mul_cancel hn
  unfold Touch at hh
  have h₁ := congrArg (fun u => (g.a*g.a+g.b*g.b)*u) hh
  unfold Wall.tangent Wall.depth
  have hid : (g.a*g.a+g.b*g.b)*(z.1*X a+z.2)+g.c*g.T (X a) -
      (g.a*z.2-g.b*z.1)*g.U (X a) = (g.a*z.1+g.b*z.2+g.c)*g.T (X a) := by
    unfold Wall.U Wall.T
    grind
  grind

theorem shrink {a b r : R} (ha : Box r (a*b)) (hb : ¬Box η b) (hp : 0 < η) :
    Box r (η*a) := by
  unfold Box at *
  have h₁ : η ≤ b ∨ η ≤ -b := by grind
  have h₂ : 0 ≤ a ∨ 0 ≤ -a := by grind
  rcases h₁ with h|h <;> rcases h₂ with h'|h' <;>
    have := OrderedRing.mul_le_mul_of_nonneg_right h h' <;>
    have := OrderedRing.mul_nonneg (by grind : 0 ≤ η) h' <;> grind

theorem trace_close (g : Wall R) {z : R×R} {a : V} (hh : Touch X Y z a) (hη : 0 < η)
    (ha : Usable g X η a) (hx : Box 1 (X a)) (hd : 0 < g.depth z) :
    Box (2*g.depth z) (η*(g.trace X Y a-g.tangent z)) := by
  apply shrink _ ha hη
  rw [trace_eq g hh hη ha]
  have ht := (g.bounds hx).2
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_left ht.1 (by grind : 0 ≤ g.depth z)
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_left ht.2 (by grind : 0 ≤ g.depth z)
  unfold Box
  grind

theorem trace_gap (g : Wall R) {a b : V} {z : R×R}
    (h₁ : Touch X Y z a) (h₂ : Touch X Y z b)
    (ha : Usable g X η a) (hb : Usable g X η b)
    (hx : Box 1 (X a)) (hy : Box 1 (X b)) (hs : ¬Box (8*η) (X a-X b))
    (hη : 0 < η) (hd : 0 < g.depth z) :
    ¬Box (2*η*g.depth z) (g.trace X Y a-g.trace X Y b) := by
  have he := trace_eq g h₁ hη ha
  have hf := trace_eq g h₂ hη hb
  have h₃ := congrArg (fun u => u*g.U (X b)) he
  have h₄ := congrArg (fun u => u*g.U (X a)) hf
  have h₅ := congrArg (fun u => u*g.depth z) (g.det (X a) (X b))
  have hid : ((g.trace X Y a-g.trace X Y b)*g.U (X a))*g.U (X b) =
      ((g.a*g.a+g.b*g.b)*(X a-X b))*g.depth z := by grind
  intro hn
  have hm := box_mul (box_mul hn (g.bounds hx).1) (g.bounds hy).1
  rw [hid] at hm
  have hu : Box (8*η) ((g.a*g.a+g.b*g.b)*(X a-X b)) := by
    unfold Box at hm ⊢
    constructor <;> apply le_mul_cancel hd <;> grind
  have hv : Box (8*η) ((X a-X b)*(g.a*g.a+g.b*g.b)) := by
    unfold Box at *
    grind
  exact hs (unbox hv (.inl g.norm))

/- Find three different usable carriers without assigning roles or
relying on which labels are nearest to parallel. -/
omit [Field R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem three {u : Quad V} {P : V → Prop} (hd : u.Distinct)
    (h : ∀ a b, u.Uses a → u.Uses b → a ≠ b → ¬ P a → ¬ P b → False) :
    ∃ a b c, (u.Uses a ∧ P a) ∧ (u.Uses b ∧ P b) ∧ (u.Uses c ∧ P c) ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  have ha : u.Uses u.a := .inl rfl
  have hb : u.Uses u.b := .inr (.inl rfl)
  have hc : u.Uses u.c := .inr (.inr (.inl rfl))
  have hd' : u.Uses u.d := .inr (.inr (.inr rfl))
  by_cases h₁ : P u.a
  · by_cases h₂ : P u.b
    · by_cases h₃ : P u.c
      · exact ⟨u.a,u.b,u.c,⟨ha,h₁⟩,⟨hb,h₂⟩,⟨hc,h₃⟩,hd.1,hd.2.1,hd.2.2.2.1⟩
      · exact ⟨u.a,u.b,u.d,⟨ha,h₁⟩,⟨hb,h₂⟩,
          ⟨hd',Classical.byContradiction (h _ _ hc hd' hd.2.2.2.2.2 h₃)⟩,hd.1,hd.2.2.1,
          hd.2.2.2.2.1⟩
    · exact ⟨u.a,u.c,u.d,⟨ha,h₁⟩,
        ⟨hc,Classical.byContradiction (h _ _ hb hc hd.2.2.2.1 h₂)⟩,
        ⟨hd',Classical.byContradiction (h _ _ hb hd' hd.2.2.2.2.1 h₂)⟩,
        hd.2.1,hd.2.2.1,hd.2.2.2.2.2⟩
  · exact ⟨u.b,u.c,u.d,⟨hb,Classical.byContradiction (h _ _ ha hb hd.1 h₁)⟩,
      ⟨hc,Classical.byContradiction (h _ _ ha hc hd.2.1 h₁)⟩,
      ⟨hd',Classical.byContradiction (h _ _ ha hd' hd.2.2.1 h₁)⟩,
      hd.2.2.2.1,hd.2.2.2.2.1,hd.2.2.2.2.2⟩

theorem sort_three (f : V → R) (P : V → Prop)
    (he : ∃ a b c, P a ∧ P b ∧ P c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c)
    (hi : ∀ a b, P a → P b → a ≠ b → f a ≠ f b) :
    ∃ a b c, P a ∧ P b ∧ P c ∧ f a < f b ∧ f b < f c := by
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := he
  have h₁ := hi a b ha hb hab
  have h₂ := hi a c ha hc hac
  have h₃ := hi b c hb hc hbc
  by_cases hAB : f a < f b
  · by_cases hBC : f b < f c
    · exact ⟨a,b,c,ha,hb,hc,hAB,hBC⟩
    · by_cases hAC : f a < f c
      · exact ⟨a,c,b,ha,hc,hb,hAC,by grind⟩
      · exact ⟨c,a,b,hc,ha,hb,by grind,hAB⟩
  · by_cases hAC : f a < f c
    · exact ⟨b,a,c,hb,ha,hc,by grind,hAC⟩
    · by_cases hBC : f b < f c
      · exact ⟨b,c,a,hb,hc,ha,hBC,by grind⟩
      · exact ⟨c,b,a,hc,hb,ha,by grind,by grind⟩

def Triple (u : Quad V) (f : V → R) (T d η : R) (a b c : V) :=
  u.Uses a ∧ u.Uses b ∧ u.Uses c ∧
    2*η*d < f b-f a ∧ 2*η*d < f c-f b ∧
    Box (2*d) (η*(f a-T)) ∧ Box (2*d) (η*(f c-T))

theorem transverse (h : Patch s l q X Y w η) (g : Wall R) (hη : 0 < η)
    {e : I} (he : e ∈ l) (hd : 0 < g.depth (w e)) :
    ∃ a b c, Triple (q e) (g.trace X Y) (g.tangent (w e)) (g.depth (w e)) η a b c := by
  let P := fun a => (q e).Uses a ∧ Usable g X η a
  have hx := (h.sep e he).1
  have hy := (h.sep e he).2
  have hh := h.hits e he
  have ht := three (P := Usable g X η) (h.distinct e he) (fun a b ha hb hn =>
    no_two g (hx a ha) (hx b hb) (hy a b ha hb hn) hη)
  have hgap (a b : V) (ha : P a) (hb : P b) (hne : a ≠ b) :=
    trace_gap g (hh a ha.1) (hh b hb.1) ha.2 hb.2
      (hx a ha.1) (hx b hb.1) (hy a b ha.1 hb.1 hne) hη hd
  have hp := OrderedRing.mul_pos hη hd
  have hi (a b : V) (ha : P a) (hb : P b) (hne : a ≠ b) :
      g.trace X Y a ≠ g.trace X Y b := by
    have := hgap a b ha hb hne
    unfold Box at *
    grind
  obtain ⟨a,b,c,ha,hb,hc,h₁,h₂⟩ := sort_three (g.trace X Y) P ht hi
  have h₃ := hgap a b ha hb (by grind)
  have h₄ := hgap b c hb hc (by grind)
  unfold Box at h₃ h₄
  exact ⟨a,b,c,ha.1,hb.1,hc.1,by grind,by grind,
    trace_close g (hh a ha.1) hη ha.2 (hx _ ha.1) hd,
    trace_close g (hh c hc.1) hη hc.2 (hx _ hc.1) hd⟩

variable {A B C : I → V} {f : V → R} {T d : I → R}

omit [Field R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem lift_simple (h : Simple s l A B) :
    Simple (s.map (@Sum.inl V I)) l (fun e => Sum.inl (A e)) (fun e => Sum.inl (B e)) := by
  refine ⟨h.nodup,?_,?_⟩
  · intro e he
    exact ⟨List.mem_map.mpr ⟨A e,(h.mem e he).1,rfl⟩,List.mem_map.mpr ⟨B e,(h.mem e he).2,rfl⟩⟩
  · intro e he g hg ha hb
    exact h.inj e he g hg (Sum.inl.inj ha) (Sum.inl.inj hb)

theorem triple_anchors (h : Patch s l q X Y w η) (hη : 0 < η) (hk : 0 < k)
    (hs : 0 < s.length) (hd : 4*k*(cnt R s.length*cnt R s.length) ≤ cnt R l.length)
    (hpos : ∀ e ∈ l, 0 < d e)
    (ht : ∀ e ∈ l, Triple (q e) f (T e) (d e) η (A e) (B e) (C e))
    (hm : ∀ e ∈ l, f (B e)-f (A e) ≤ f (C e)-f (B e)) :
    ∃ z Δ : R, 0 < Δ ∧ ∃ l' : List I, l'.Sublist l ∧
      k*k*k*(cnt R s.length*cnt R s.length) ≤ cnt R l'.length ∧
      ∀ e ∈ l', η*Δ ≤ 4*d e ∧ η*d e ≤ 2*Δ ∧ Box (2*d e) (η*(T e-z)) := by
  have hu (e : I) (he : e ∈ l) : f (A e) < f (B e) ∧ f (B e) < f (C e) := by
    have hh := ht e he
    have hp := OrderedRing.mul_pos hη (hpos e he)
    unfold Triple at hh
    grind
  have ha (e : I) (he : e ∈ l) := (ht e he).1
  have hb (e : I) (he : e ∈ l) := (ht e he).2.1
  have hc (e : I) (he : e ∈ l) := (ht e he).2.2.1
  have h₁ := lift_simple (h.simple ha hb (fun e he => by have := hu e he; grind))
  have h₂ := lift_simple (h.simple hb hc (fun e he => by have := hu e he; grind))
  have h₃ := lift_simple (h.simple ha hc (fun e he => by have := hu e he; grind))
  let F := Sum.elim f (fun e => 2*f (C e)-f (A e))
  have ho (e : I) (he : e ∈ l) :
      Oriented F (.inl (A e)) (.inl (B e)) (.inl (C e)) (.inr e) := by
    have hh := hu e he
    exact ⟨hh.1,hm e he,.inl (by simp only [F,Sum.elim_inl,Sum.elim_inr]; grind)⟩
  obtain ⟨z,v,hz,l',hl',hlow,hz'⟩ :=
    anchors h₁ h₂ h₃ hk (by simpa) (by simpa) ho
  rw [List.length_map] at hlow
  refine ⟨F z,F v-F z,by grind,l',hl',hlow,?_⟩
  intro e he
  have hh := ht e (hl'.subset he)
  have hv : f (A e) ≤ F z ∧ F z ≤ f (B e) ∧ f (B e) ≤ F v ∧ F v ≤ f (C e) ∧
      f (B e)-f (A e) ≤ 4*(F v-F z) ∧ F z < F v := hz' e he
  have ha' := OrderedRing.mul_le_mul_of_nonneg_left hv.1 (by grind : 0 ≤ η)
  have hc' := OrderedRing.mul_le_mul_of_nonneg_left hv.2.2.2.1 (by grind : 0 ≤ η)
  have hb' := OrderedRing.mul_le_mul_of_nonneg_left (by grind : F z ≤ F v) (by grind : 0 ≤ η)
  unfold Triple Box at hh
  unfold Box
  grind

theorem trace_capture (h : Patch s l q X Y w η) (g : Wall R) (hη : 0 < η)
    (hk : 0 < k) (hs : 0 < s.length)
    (hd : 8*k*(cnt R s.length*cnt R s.length) ≤ cnt R l.length)
    (hpos : ∀ e ∈ l, 0 < g.depth (w e)) :
    ∃ z Δ : R, 0 < Δ ∧ ∃ l' : List I, l'.Sublist l ∧
      k*k*k*(cnt R s.length*cnt R s.length) ≤ cnt R l'.length ∧
      ∀ e ∈ l', η*Δ ≤ 4*g.depth (w e) ∧ η*g.depth (w e) ≤ 2*Δ ∧
        Box (2*g.depth (w e)) (η*(g.tangent (w e)-z)) := by
  classical
  let f := g.trace X Y
  let T := fun e => g.tangent (w e)
  let d := fun e => g.depth (w e)
  have hp (e : I) (he : e ∈ l) :
      ∃ u : V×V×V, Triple (q e) f (T e) (d e) η u.1 u.2.1 u.2.2 := by
    obtain ⟨a,b,c,hh⟩ := transverse h g hη he (hpos e he)
    exact ⟨(a,b,c),hh⟩
  obtain ⟨v,_⟩ := List.exists_mem_of_length_pos hs
  let u := fun e => if he : e ∈ l then Classical.choose (hp e he) else (v,v,v)
  let A := fun e => (u e).1
  let B := fun e => (u e).2.1
  let C := fun e => (u e).2.2
  have ht (e : I) (he : e ∈ l) : Triple (q e) f (T e) (d e) η (A e) (B e) (C e) := by
    simp only [A,B,C,u,dif_pos he]
    exact Classical.choose_spec (hp e he)
  let P := fun e => f (B e)-f (A e) ≤ f (C e)-f (B e)
  have hh := tally_parts (R := R) l P
  rw [tally_cnt,tally_cnt] at hh
  by_cases hplus : 4*k*(cnt R s.length*cnt R s.length) ≤ cnt R (choose l P).length
  · have hL := sub_choose l P
    obtain ⟨z,Δ,hΔ,l',hl',h₁,h₂⟩ :=
      triple_anchors (h.sub hL) hη hk hs hplus
        (fun e he => hpos e (hL.subset he)) (fun e he => ht e (hL.subset he))
        (fun e he => ((mem_choose l P).mp he).2)
    exact ⟨z,Δ,hΔ,l',hl'.trans hL,h₁,h₂⟩
  · let L := choose l (fun e => ¬P e)
    have hL : L.Sublist l := sub_choose _ _
    have hneg : 4*k*(cnt R s.length*cnt R s.length) ≤ cnt R L.length := by unfold L; grind
    have ht' (e : I) (he : e ∈ L) :
        Triple (q e) (fun a => -f a) (-T e) (d e) η (C e) (B e) (A e) := by
      have hy := ht e (hL.subset he)
      unfold Triple Box at *
      grind
    have hm (e : I) (he : e ∈ L) : -f (B e)- -f (C e) ≤ -f (A e)- -f (B e) := by
      have hn := ((mem_choose l (fun e => ¬P e)).mp he).2
      unfold P at hn
      grind
    obtain ⟨z,Δ,hΔ,l',hl',h₁,h₂⟩ :=
      triple_anchors (h.sub hL) hη hk hs hneg (fun e he => hpos e (hL.subset he))
        (T := fun e => -T e) ht' hm
    refine ⟨-z,Δ,hΔ,l',hl'.trans hL,h₁,?_⟩
    intro e he
    have ht := h₂ e he
    refine ⟨ht.1,ht.2.1,?_⟩
    have hu := ht.2.2
    simp only [T,Box] at hu
    unfold Box
    grind

def square (r : R) (x y : R×R) := Box r (x.1-y.1) ∧ Box r (x.2-y.2)

def MatchDepth (g : Wall R) (η z Δ : R) (x : R×R) :=
  η*Δ ≤ 4*g.depth x ∧ η*g.depth x ≤ 2*Δ ∧ Box (2*g.depth x) (η*(g.tangent x-z))

theorem mesh_hit {Z : List R} {h : R} (hc : ∀ a, Box 1 a → ∃ u ∈ Z, Box h (a-u))
    {D a : R} (hd : 0 < D) (ha : Box D a) :
    ∃ u ∈ Z, Box (h*D) (a-u*D) := by
  let y := a/D
  have hy : y*D=a := Field.div_mul_cancel (by grind)
  have hm : Box 1 y := by
    unfold Box at *
    constructor <;> apply le_mul_cancel hd <;> grind
  obtain ⟨u,hu,hh⟩ := hc y hm
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_right hh.1 (by grind : 0 ≤ D)
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_right hh.2 (by grind : 0 ≤ D)
  exact ⟨u,hu,by unfold Box; grind⟩

theorem mesh_capture {Z : List R} {h : R} (hc : ∀ a, Box 1 a → ∃ u ∈ Z, Box h (a-u))
    (hz : 0 < Z.length) (l : List I) (P : I → R×R) {D : R} (hd : 0 < D)
    (hp : ∀ e ∈ l, Box D (P e).1 ∧ Box D (P e).2) :
    ∃ l' : List I, l'.Sublist l ∧
      cnt R l.length ≤ cnt R Z.length*cnt R Z.length*cnt R l'.length ∧
      ∀ e ∈ l', ∀ f ∈ l', square (2*h*D) (P e) (P f) := by
  let hit := fun z : R×R => fun e => Box (h*D) ((P e).1-z.1*D) ∧ Box (h*D) ((P e).2-z.2*D)
  have h₁ (e : I) (he : e ∈ l) : ∃ z ∈ cart Z Z, hit z e := by
    obtain ⟨u,hu,ha⟩ := mesh_hit hc hd (hp e he).1
    obtain ⟨v,hv,hb⟩ := mesh_hit hc hd (hp e he).2
    exact ⟨(u,v),cart_mem hu hv,ha,hb⟩
  obtain ⟨v,hv⟩ := List.exists_mem_of_length_pos hz
  have hm := List.length_pos_of_mem (cart_mem hv hv)
  obtain ⟨z,_,hs⟩ := frequent (R := R) l hit hm h₁
  rw [cart_cnt,tally_cnt] at hs
  refine ⟨_,sub_choose _ _,hs,?_⟩
  intro e he f hf
  have ha := ((mem_choose l (hit z)).mp he).2
  have hb := ((mem_choose l (hit z)).mp hf).2
  unfold hit Box at ha hb
  unfold square Box
  grind

def Wall.coords (g : Wall R) (η z : R) (x : R×R) :=
  (η*g.depth x,η*(η*(g.tangent x-z)))

theorem coords_box {g : Wall R} {z Δ : R} {x : R×R}
    (hd : 0 < g.depth x) (hη : 0 < η) (hm : MatchDepth g η z Δ x) :
    Box (4*Δ) (g.coords η z x).1 ∧ Box (4*Δ) (g.coords η z x).2 := by
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_left hm.2.2.1 (by grind : 0 ≤ η)
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_left hm.2.2.2 (by grind : 0 ≤ η)
  have h₃ := OrderedRing.mul_pos hη hd
  have h₄ := hm.2.1
  unfold Wall.coords Box
  simp only
  grind

theorem wall_inverse (g : Wall R) {x y : R×R} {D : R}
    (hd : Box D (g.depth x-g.depth y)) (ht : Box D (g.tangent x-g.tangent y)) :
    square (2*D) x y := by
  have h₁ := box_mul hd g.ha
  have h₂ := box_mul ht g.hb
  have h₃ := box_mul hd g.hb
  have h₄ := box_mul ht g.ha
  unfold Wall.depth Box at h₁ h₃
  unfold Wall.tangent Box at h₂ h₄
  constructor <;> apply unbox _ (.inl g.norm) <;> unfold Box <;> grind

theorem coords_small {g : Wall R} {z Δ h B F : R} {x y : R×R}
    (hη : 0 < η) (hη' : η ≤ 1) (hΔ : 0 < Δ) (hF : 0 < F)
    (hh : 1024*F*h=η*η*η) (hB : 64*F*B=η*Δ)
    (hs : square (2*h*(4*Δ)) (g.coords η z x) (g.coords η z y)) :
    square B x y := by
  let D := B/2
  have hD : D*2=B := Field.div_mul_cancel (by grind)
  have he : (η*η)*D=8*h*Δ := by
    have h₁ := congrArg (fun a => a*Δ) hh
    have h₂ := congrArg (fun a => a*(η*η)) hB
    rw [← hD] at h₂
    have h₃ : F*((η*η)*D)=F*(8*h*Δ) := by grind
    have h₄ := le_mul_cancel hF (a := (η*η)*D) (b := 8*h*Δ) (by grind)
    have h₅ := le_mul_cancel hF (a := 8*h*Δ) (b := (η*η)*D) (by grind)
    grind
  have hd : 0 < D := by
    have h₁ := OrderedRing.mul_pos hη hΔ
    apply Classical.byContradiction
    intro hn
    have := OrderedRing.mul_le_mul_of_nonneg_left (by grind : B ≤ 0) (by grind : 0 ≤ F)
    grind
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_right hη' (by grind : 0 ≤ η)
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_right h₁ (by grind : 0 ≤ D)
  unfold square Wall.coords Box at hs
  simp only at hs
  have h₃ : Box D (g.depth x-g.depth y) := by
    unfold Box
    constructor <;> apply le_mul_cancel hη <;> grind
  have h₄ : Box D (g.tangent x-g.tangent y) := by
    unfold Box
    constructor <;> apply le_mul_cancel (OrderedRing.mul_pos hη hη) <;> grind
  have h₅ := wall_inverse g h₃ h₄
  have h₆ : 2*D=B := by grind
  rw [h₆] at h₅
  exact h₅

theorem small_grid (ha : Accumulates R) {F : R} (hF : 0 < F) (hη : 0 < η) :
    ∃ (h : R) (Z : List R), 1024*F*h=η*η*η ∧ 0 < Z.length ∧
      ∀ a, Box 1 a → ∃ u ∈ Z, Box h (a-u) := by
  let h := (η*η*η)/(1024*F)
  have hh : h*(1024*F)=η*η*η := Field.div_mul_cancel (by grind)
  have hp : 0 < h := by
    have h₁ := OrderedRing.mul_pos (OrderedRing.mul_pos hη hη) hη
    apply Classical.byContradiction
    intro hn
    have := OrderedRing.mul_le_mul_of_nonneg_right (by grind : h ≤ 0) (by grind : 0 ≤ F)
    grind
  obtain ⟨Z,hZ,hc⟩ := grid_cover ha hp
  exact ⟨h,Z,by grind,hZ,hc⟩

def Closest (walls : List (Wall R)) (g : Wall R) (x : R×R) :=
  0 < g.depth x ∧ ∀ f ∈ walls, g.depth x ≤ f.depth x

theorem small_patch {F h : R} {Z : List R} {walls : List (Wall R)}
    (hη : 0 < η) (hη' : η ≤ 1) (hF : 0 < F) (hh : 1024*F*h=η*η*η)
    (hZ : 0 < Z.length) (hc : ∀ a, Box 1 a → ∃ u ∈ Z, Box h (a-u))
    (hx : Patch s l q X Y w η) (hk : 0 < k) (hs : 0 < s.length)
    (hd : 8*k*(cnt R s.length*cnt R s.length) ≤ cnt R l.length)
    (g : Wall R) (hpos : ∀ e ∈ l, Closest walls g (w e)) :
    ∃ B : R, 0 < B ∧ ∃ l' : List I, l'.Sublist l ∧
      k*k*k*(cnt R s.length*cnt R s.length) ≤
        cnt R Z.length*cnt R Z.length*cnt R l'.length ∧
      (∀ e ∈ l', ∀ f ∈ l', square B (w e) (w f)) ∧
      ∀ e ∈ l', ∀ u ∈ walls, 16*F*B ≤ u.depth (w e) := by
  obtain ⟨z,Δ,hΔ,L,hL,hlow,hm⟩ :=
    trace_capture hx g hη hk hs hd (fun e he => (hpos e he).1)
  let P := fun e => g.coords η z (w e)
  have hp (e : I) (he : e ∈ L) : Box (4*Δ) (P e).1 ∧ Box (4*Δ) (P e).2 :=
    coords_box (z := z) (hpos e (hL.subset he)).1 hη (hm e he)
  obtain ⟨l',hl',hcnt,hclose⟩ := mesh_capture hc hZ L P (by grind : 0 < 4*Δ) hp
  let B := (η*Δ)/(64*F)
  have hB : 64*F*B=η*Δ := by
    have he : B*(64*F)=η*Δ := Field.div_mul_cancel (by grind)
    grind
  have hB' : 0 < B := by
    have h₁ := OrderedRing.mul_pos hη hΔ
    apply Classical.byContradiction
    intro hn
    have := OrderedRing.mul_le_mul_of_nonneg_left (by grind : B ≤ 0) (by grind : 0 ≤ F)
    grind
  refine ⟨B,hB',l',hl'.trans hL,Std.IsPreorder.le_trans _ _ _ hlow hcnt,?_,?_⟩
  · intro e he f hf
    exact coords_small (z := z) hη hη' hΔ hF hh hB (hclose e he f hf)
  · intro e he u hu
    have h₁ := (hm e (hl'.subset he)).1
    have h₂ := (hpos e (hL.subset (hl'.subset he))).2 u hu
    grind

theorem cell_patch {F h : R} {Z : List R} {walls : List (Wall R)}
    (hη : 0 < η) (hη' : η ≤ 1) (hF : 0 < F) (hh : 1024*F*h=η*η*η)
    (hZ : 0 < Z.length) (hc : ∀ a, Box 1 a → ∃ u ∈ Z, Box h (a-u))
    (hx : Patch s l q X Y w η) (hk : 0 < k) (hs : 0 < s.length)
    (hd : 32*k*(cnt R s.length*cnt R s.length) ≤ cnt R l.length)
    (h₁ : 0 < walls.length) (h₂ : walls.length ≤ 4)
    (hpos : ∀ e ∈ l, ∀ g ∈ walls, 0 < g.depth (w e)) :
    ∃ B : R, 0 < B ∧ ∃ l' : List I, l'.Sublist l ∧
      k*k*k*(cnt R s.length*cnt R s.length) ≤
        cnt R Z.length*cnt R Z.length*cnt R l'.length ∧
      (∀ e ∈ l', ∀ f ∈ l', square B (w e) (w f)) ∧
      ∀ e ∈ l', ∀ u ∈ walls, 16*F*B ≤ u.depth (w e) := by
  let P := fun g e => Closest walls g (w e)
  have hcover (e : I) (he : e ∈ l) : ∃ g ∈ walls, P g e := by
    obtain ⟨g,hg⟩ := List.exists_mem_of_length_pos h₁
    obtain ⟨f,hf,_,hmin⟩ := last_of_list walls (fun f => -f.depth (w e)) (fun _ => True)
      ⟨g,hg,True.intro⟩
    exact ⟨f,hf,hpos e he f hf,fun u hu => by have := hmin u hu True.intro; grind⟩
  obtain ⟨g,_,ht⟩ := frequent (R := R) l P h₁ hcover
  rw [tally_cnt] at ht
  have h₃ := cnt_mono (R := R) h₂
  rw [cnt_succ,cnt_succ,cnt_succ,cnt_succ,cnt_zero] at h₃
  have h₄ := OrderedRing.mul_le_mul_of_nonneg_right h₃ (cnt_nonneg (R := R)
    (choose l (P g)).length)
  have hL := sub_choose l (P g)
  obtain ⟨B,hB,l',hl',h₅,h₆,h₇⟩ :=
    small_patch hη hη' hF hh hZ hc (hx.sub hL) hk hs (by grind) (walls := walls) g
      (fun e he => ((mem_choose l (P g)).mp he).2)
  exact ⟨B,hB,l',hl'.trans hL,h₅,h₆,h₇⟩

end CapTrace101

#print axioms CapTrace101.Patch.of_cell
#print axioms CapTrace101.Wall.det
#print axioms CapTrace101.no_two
#print axioms CapTrace101.trace_eq
#print axioms CapTrace101.trace_close
#print axioms CapTrace101.trace_gap
#print axioms CapTrace101.three
#print axioms CapTrace101.transverse
#print axioms CapTrace101.triple_anchors
#print axioms CapTrace101.trace_capture
#print axioms CapTrace101.mesh_capture
#print axioms CapTrace101.wall_inverse
#print axioms CapTrace101.small_patch
#print axioms CapTrace101.cell_patch
