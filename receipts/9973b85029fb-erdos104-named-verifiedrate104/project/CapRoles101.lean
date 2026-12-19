import CapChart101

/-!
# A coherent role coloring and finite geometric interface

A list of actual wide incidences is projected at one common pole and
ordered within its two pairs. The finite choice of one role per vertex
retains at least 1/256 of the original records, not just their pair
shadows. Any further restriction of the chosen records to a small
vertex set then has the geometric hereditary split of CapChart101.
-/

namespace CapRoles101
open Lean.Grind CapChart101

variable {V I : Type}

structure Quad (V : Type) where
  a : V
  b : V
  c : V
  d : V

def Quad.Distinct (q : Quad V) : Prop :=
  q.a ≠ q.b ∧ q.a ≠ q.c ∧ q.a ≠ q.d ∧ q.b ≠ q.c ∧ q.b ≠ q.d ∧ q.c ≠ q.d

def Quad.InList (q : Quad V) (s : List V) : Prop :=
  q.a ∈ s ∧ q.b ∈ s ∧ q.c ∈ s ∧ q.d ∈ s

def Quad.Aligned (q : Quad V) (r : V → Role) : Prop :=
  Positioned r q.a q.b q.c q.d

def Quad.Renames (p q : Quad V) : Prop :=
  ((q.a = p.a ∧ q.b = p.b) ∨ (q.a = p.b ∧ q.b = p.a)) ∧
  ((q.c = p.c ∧ q.d = p.d) ∨ (q.c = p.d ∧ q.d = p.c))

section Counting
variable [DecidableEq V]

private def slot (s : List V) (r : V → Role) (v : V) (i : Role) : Nat :=
  if v ∈ s then (if r v = i then 4 else 0) else 1

private def score (s : List V) (r : V → Role) (q : Quad V) : Nat :=
  slot s r q.a .A * slot s r q.b .B * slot s r q.c .C * slot s r q.d .D

private def paint (r : V → Role) (v : V) (i : Role) : V → Role :=
  fun u => if u = v then i else r u

private theorem slot_other (s : List V) (r : V → Role) {v u : V}
    (h : u ≠ v) (i j : Role) :
    slot (v::s) (paint r v i) u j = slot s r u j := by
  simp [slot,paint,h]

private theorem slot_here (s : List V) (r : V → Role) (v : V) (i j : Role) :
    slot (v::s) (paint r v i) v j = if i = j then 4 else 0 := by
  simp [slot,paint]

private theorem score_step (s : List V) (r : V → Role) (q : Quad V) (v : V)
    (hv : v ∉ s) (hd : q.Distinct) :
    score (v::s) (paint r v .A) q + score (v::s) (paint r v .B) q +
    score (v::s) (paint r v .C) q + score (v::s) (paint r v .D) q =
      4 * score s r q := by
  have hx (i : Role) : slot s r v i = 1 := by simp [slot,hv]
  unfold Quad.Distinct at hd
  by_cases ha : q.a = v
  · have hb : q.b ≠ v := by grind
    have hc : q.c ≠ v := by grind
    have he : q.d ≠ v := by grind
    simp [score,ha,slot_here,slot_other s r hb,slot_other s r hc,slot_other s r he,hx]
    grind
  by_cases hb : q.b = v
  · have hc : q.c ≠ v := by grind
    have he : q.d ≠ v := by grind
    simp [score,hb,slot_here,slot_other s r ha,slot_other s r hc,slot_other s r he,hx]
    grind
  by_cases hc : q.c = v
  · have he : q.d ≠ v := by grind
    simp [score,hc,slot_here,slot_other s r ha,slot_other s r hb,slot_other s r he,hx]
    grind
  by_cases he : q.d = v
  · simp [score,he,slot_here,slot_other s r ha,slot_other s r hb,slot_other s r hc,hx]
    grind
  simp only [score,slot_other s r ha,slot_other s r hb,slot_other s r hc,slot_other s r he]
  grind

private def total (s : List V) (r : V → Role) (es : List I) (q : I → Quad V) : Nat :=
  (es.map fun e => score s r (q e)).sum

private theorem total_step (s : List V) (r : V → Role) (es : List I) (q : I → Quad V)
    (v : V) (hv : v ∉ s) (hd : ∀ e ∈ es, (q e).Distinct) :
    total (v::s) (paint r v .A) es q + total (v::s) (paint r v .B) es q +
    total (v::s) (paint r v .C) es q + total (v::s) (paint r v .D) es q =
      4 * total s r es q := by
  induction es with
  | nil => simp [total]
  | cons e es ih =>
    rw [List.forall_mem_cons] at hd
    have ht := ih hd.2
    have hs := score_step s r (q e) v hv hd.1
    simp only [total,List.map_cons,List.sum_cons] at ht ⊢
    omega

private theorem paint_all (s : List V) (es : List I) (q : I → Quad V)
    (hd : ∀ e ∈ es, (q e).Distinct) : ∃ r, es.length ≤ total s r es q := by
  induction s with
  | nil =>
    refine ⟨fun _ => .A,?_⟩
    simp [total,score,slot,List.map_const',List.sum_replicate_nat]
  | cons v s ih =>
    obtain ⟨r,hr⟩ := ih
    by_cases hv : v ∈ s
    · have hs (a : V) (i : Role) : slot (v::s) r a i = slot s r a i := by
        have hm : a ∈ v::s ↔ a ∈ s := by simp; grind
        simp [slot,hm]
      refine ⟨r,?_⟩
      simp only [total,score,hs] at hr ⊢
      exact hr
    have ht := total_step s r es q v hv hd
    apply Classical.byContradiction
    intro h
    have ha : ¬ es.length ≤ total (v::s) (paint r v .A) es q := fun hn => h ⟨_,hn⟩
    have hb : ¬ es.length ≤ total (v::s) (paint r v .B) es q := fun hn => h ⟨_,hn⟩
    have hc : ¬ es.length ≤ total (v::s) (paint r v .C) es q := fun hn => h ⟨_,hn⟩
    have he : ¬ es.length ≤ total (v::s) (paint r v .D) es q := fun hn => h ⟨_,hn⟩
    omega

private theorem score_full (s : List V) (r : V → Role) (q : Quad V)
    (h : q.InList s) :
    (q.Aligned r ∧ score s r q = 256) ∨ (¬ q.Aligned r ∧ score s r q = 0) := by
  obtain ⟨ha,hb,hc,hd⟩ := h
  simp only [Quad.Aligned,Positioned,score,slot,ha,hb,hc,hd,if_true]
  split <;> split <;> split <;> split <;> grind

private theorem sublist_score (s : List V) (r : V → Role) (es : List I)
    (q : I → Quad V) (hin : ∀ e ∈ es, (q e).InList s) :
    ∃ l : List I, l.Sublist es ∧ (∀ e ∈ l, (q e).Aligned r) ∧
      total s r es q = 256*l.length := by
  induction es with
  | nil => exact ⟨[],.slnil,by simp,by simp [total]⟩
  | cons e es ih =>
    rw [List.forall_mem_cons] at hin
    obtain ⟨l,hl,ha,ht⟩ := ih hin.2
    rcases score_full s r _ hin.1 with ⟨he,hx⟩ | ⟨_,hx⟩
    · refine ⟨e::l,hl.cons_cons e,List.forall_mem_cons.mpr ⟨he,ha⟩,?_⟩
      simp only [total,List.map_cons,List.sum_cons,List.length_cons] at ht ⊢
      omega
    · refine ⟨l,hl.cons e,ha,?_⟩
      simp only [total,List.map_cons,List.sum_cons] at ht ⊢
      omega

end Counting

theorem coherent_roles (s : List V) (es : List I) (q : I → Quad V)
    (hin : ∀ e ∈ es, (q e).InList s) (hd : ∀ e ∈ es, (q e).Distinct) :
    ∃ (r : V → Role) (l : List I), l.Sublist es ∧ es.length ≤ 256*l.length ∧
      ∀ e ∈ l, (q e).Aligned r := by
  classical
  obtain ⟨r,hr⟩ := paint_all s es q hd
  obtain ⟨l,hl,ha,ht⟩ := sublist_score s r es q hin
  exact ⟨r,l,hl,by omega,ha⟩

variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R]
  [OrderedRing R]

omit [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
private theorem rename_one {s : List V} {x y : V → R} {ε : R} (p : Quad V)
    (he : Reorders s x y ε p.a p.b p.c p.d) :
    ∃ q : Quad V, p.Renames q ∧ Four s x y ε q.a q.b q.c q.d := by
  rcases he with he | he | he | he
  · exact ⟨p,⟨.inl ⟨rfl,rfl⟩,.inl ⟨rfl,rfl⟩⟩,he⟩
  · exact ⟨⟨p.b,p.a,p.c,p.d⟩,⟨.inr ⟨rfl,rfl⟩,.inl ⟨rfl,rfl⟩⟩,he⟩
  · exact ⟨⟨p.a,p.b,p.d,p.c⟩,⟨.inl ⟨rfl,rfl⟩,.inr ⟨rfl,rfl⟩⟩,he⟩
  · exact ⟨⟨p.b,p.a,p.d,p.c⟩,⟨.inr ⟨rfl,rfl⟩,.inr ⟨rfl,rfl⟩⟩,he⟩

omit [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
private theorem rename_all {s : List V} {x y : V → R} {ε : R}
    (es : List I) (p : I → Quad V)
    (he : ∀ e ∈ es, Reorders s x y ε (p e).a (p e).b (p e).c (p e).d) :
    ∃ q : I → Quad V, ∀ e ∈ es, (p e).Renames (q e) ∧
      Four s x y ε (q e).a (q e).b (q e).c (q e).d := by
  classical
  let h (e : I) (h : e ∈ es) := rename_one (p e) (he e h)
  let q := fun e => if h' : e ∈ es then Classical.choose (h e h') else p e
  refine ⟨q,?_⟩
  intro e he
  simp only [q,dif_pos he]
  exact Classical.choose_spec (h e he)

private theorem four_distinct {s : List V} {x y : V → R} {ε : R}
    (q : Quad V) (he : Four s x y ε q.a q.b q.c q.d)
    (hs : 2*ε < 1) : q.Distinct := by
  have ha := he.xa
  have hb := he.xb
  have hc := he.xc
  have hd := he.xd
  have hl := he.left
  have hr := he.right
  unfold Box at ha hb hc hd
  unfold Quad.Distinct
  grind

/-- Exact finite record after the projection and one coherent coloring. -/
structure Selection (s : List V) (x y : V → R) (z t ε : R) (es : List I)
    (p : I → Quad V) (r : V → Role) (l : List I) (q : I → Quad V) : Prop where
  positive : 0 < t
  finite : ∀ v ∈ s, x v-z+t ≠ 0
  cap : Cap s (projX x z t) (projY x y z t)
  sub : l.Sublist es
  count : es.length ≤ 256*l.length
  rename : ∀ e ∈ l, (p e).Renames (q e)
  role : ∀ e ∈ l, (q e).Aligned r
  geom : ∀ e ∈ l, Four s (projX x z t) (projY x y z t) ε
    (q e).a (q e).b (q e).c (q e).d

theorem project_roles (s : List V) (x y : V → R) (z H ε : R)
    (es : List I) (p : I → Quad V)
    (hcap : Cap s x y) (hH : 0 < H) (hp : 0 < ε) (hε : 2*ε < 1)
    (he : ∀ e ∈ es, Wide s x y z H (width H ε) (p e).a (p e).b (p e).c (p e).d) :
    0 < width H ε ∧ ∃ t r l q, Selection s x y z t ε es p r l q := by
  obtain ⟨hw,t,ht,hf,hc,ha⟩ := project_all s x y z H ε hcap hH hp (by grind)
  obtain ⟨q,hq⟩ := rename_all es p (fun e he' => ha _ _ _ _ (he e he'))
  have hin : ∀ e ∈ es, (q e).InList s := by
    intro e h
    have h' := (hq e h).2
    exact ⟨h'.ha,h'.hb,h'.hc,h'.hd⟩
  have hd := fun e h => four_distinct (q e) (hq e h).2 hε
  obtain ⟨r,l,hl,hn,hr⟩ := coherent_roles s es q hin hd
  exact ⟨hw,t,r,l,q,ht,hf,hc,hl,hn,
    fun e he => (hq e (hl.subset he)).1,hr,fun e he => (hq e (hl.subset he)).2⟩

def Quad.Uses (q : Quad V) (v : V) : Prop :=
  v=q.a ∨ v=q.b ∨ v=q.c ∨ v=q.d

def PairUnique (es : List I) (p : I → Quad V) : Prop :=
  ∀ e ∈ es, ∀ f ∈ es, ∀ v w, v ≠ w → (p e).Uses v → (p e).Uses w →
    (p f).Uses v → (p f).Uses w → e = f

theorem Quad.Renames.uses {p q : Quad V} (h : p.Renames q) {v : V}
    (hv : q.Uses v) : p.Uses v := by
  unfold Quad.Renames at h
  unfold Uses at hv ⊢
  grind

variable {s : List V} {x y : V → R} {ε z t : R} {es l : List I}
  {p q : I → Quad V} {r : V → Role}

omit [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem Selection.pair_unique (h : Selection s x y z t ε es p r l q)
    (hp : PairUnique es p) : PairUnique l q := by
  intro e he f hf v w hn hv₁ hw₁ hv₂ hw₂
  have h₁ := h.rename e he
  have h₂ := h.rename f hf
  exact hp e (h.sub.subset he) f (h.sub.subset hf) v w hn
    (h₁.uses hv₁) (h₁.uses hw₁) (h₂.uses hv₂) (h₂.uses hw₂)

def Edges (l : List I) (q : I → Quad V) (a b c d : V) : Prop :=
  ∃ e ∈ l, q e = ⟨a,b,c,d⟩

/-- No chamber geometry is built into this statement. Whenever a subfamily
of the actual selected incidences uses at most N vertices and the original
width was sufficiently small for that N, every later restriction admits
the required split. The same coloring and orientation persist throughout. -/
theorem Selection.restrict_split (h : Selection s x y z t ε es p r l q)
    (hp : 0 < ε) {N : Nat} (hε : 100^(N*N)*(8*ε) < 1)
    (u : List V) (hu : u ⊆ s) (hsize : u.length ≤ N) (hdu : u.Nodup)
    (hl : 5 ≤ u.length) (l' : List I) (hsub : l' ⊆ l) (hne : l' ≠ [])
    (hin : ∀ e ∈ l', (q e).InList u) :
    ∃ rel, Split R u r (Edges l' q) rel := by
  have hc : Cap u (projX x z t) (projY x y z t) := by
    intro m b
    obtain ⟨a,ha,hb⟩ := h.cap m b
    exact ⟨a,ha,fun v hv => hb v (hu hv)⟩
  have hgeom : ∀ a b c d, Edges l' q a b c d →
      Four u (projX x z t) (projY x y z t) ε a b c d := by
    rintro a b c d ⟨e,he,heq⟩
    have hi := hin e he
    have hg := h.geom e (hsub he)
    rw [heq] at hi hg
    exact ⟨hi.1,hi.2.1,hi.2.2.1,hi.2.2.2,hg.xa,hg.xb,hg.xc,hg.xd,hg.left,hg.right,hg.incidence⟩
  have hpos : ∀ a b c d, Edges l' q a b c d → Positioned r a b c d := by
    rintro a b c d ⟨e,he,heq⟩
    have hr := h.role e (hsub he)
    rw [heq] at hr
    exact hr
  have hE : ∃ a b c d, Edges l' q a b c d := by
    obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil l' hne
    exact ⟨(q e).a,(q e).b,(q e).c,(q e).d,e,he,rfl⟩
  have hle : 100^(u.length*u.length)*(8*ε) ≤ 100^(N*N)*(8*ε) := by
    have aux (a b : Nat) (hab : a ≤ b) (x : R) (hx : 0 < x) :
        100^a*x ≤ 100^b*x := by
      induction b generalizing a x with
      | zero =>
        have : a = 0 := by omega
        rw [this]
        grind
      | succ b ih =>
        have hid : (100:R)^(b+1)*x = 100^b*(100*x) := by grind
        cases a with
        | zero =>
          have h₁ := ih 0 (by omega) (100*x) (by grind)
          grind
        | succ a =>
          have h₁ := ih a (by omega) (100*x) (by grind)
          have hid' : (100:R)^(a+1)*x = 100^a*(100*x) := by grind
          grind
    exact aux _ _ (Nat.mul_le_mul hsize hsize) _ (by grind)
  obtain ⟨Y,h',_,_,_,hs⟩ := split_of_nonflat u _ _ r _ ε hp (by grind)
    (hc.nonflat (fun _ h => h) hdu hl) hE hgeom hpos
  exact ⟨Same Y h',hs⟩

/-- End-to-end finite statement up to the still-needed bounded-size
density localization. Neither the pole nor the coloring depends on which
small subfamily is later inspected. -/
theorem finite_chart_interface (s : List V) (x y : V → R) (z H ε : R)
    (es : List I) (p : I → Quad V) (N : Nat)
    (hcap : Cap s x y) (hH : 0 < H) (hp : 0 < ε) (hε : 2*ε < 1)
    (hN : 100^(N*N)*(8*ε) < 1)
    (he : ∀ e ∈ es, Wide s x y z H (width H ε) (p e).a (p e).b (p e).c (p e).d)
    (hpairs : PairUnique es p) (hnd : es.Nodup) :
    0 < width H ε ∧ ∃ t r l q,
      Selection s x y z t ε es p r l q ∧ PairUnique l q ∧ l.Nodup ∧
      ∀ u : List V, u ⊆ s → u.length ≤ N → u.Nodup → 5 ≤ u.length →
      ∀ l' : List I, l' ⊆ l → l' ≠ [] → (∀ e ∈ l', (q e).InList u) →
        ∃ rel, Split R u r (Edges l' q) rel := by
  obtain ⟨hw,t,r,l,q,hs⟩ := project_roles s x y z H ε es p hcap hH hp hε he
  exact ⟨hw,t,r,l,q,hs,hs.pair_unique hpairs,hnd.sublist hs.sub,
    fun u hu hsize hdu hl l' hsub hne hin =>
      hs.restrict_split hp hN u hu hsize hdu hl l' hsub hne hin⟩

end CapRoles101

#print axioms CapRoles101.coherent_roles
#print axioms CapRoles101.project_roles
#print axioms CapRoles101.Selection.pair_unique
#print axioms CapRoles101.Selection.restrict_split
#print axioms CapRoles101.finite_chart_interface
