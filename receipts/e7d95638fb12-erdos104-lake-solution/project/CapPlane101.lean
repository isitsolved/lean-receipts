import CapFence101

/-!
# Finite localization of actual planar four-line families

Here every mark is an affine line in homogeneous equation form,
with vertical lines allowed. The cap premise forbids a common such
line on any five-element sublist. A single shear sends all marked
lines to nonvertical graphs, preserving the cap and their incidences.
-/

namespace CapPlane101
open Lean.Grind CapChart101 CapFence101

variable {R V M : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

structure Equation (R : Type) [Field R] where
  A : R
  B : R
  K : R
  proper : A ≠ 0 ∨ B ≠ 0

def On (x y : V → R) (l : Equation R) (v : V) : Prop :=
  l.A*x v + l.B*y v = l.K

def NoFive (L : List V) (x y : V → R) : Prop :=
  ∀ U : List V, U.Sublist L → U.length = 5 → ∀ l : Equation R, ¬∀ v ∈ U, On x y l v

noncomputable def incidents (L : List V) (x y : V → R) (l : Equation R) : List V := by
  classical
  exact L.filter (fun v => decide (On x y l v))

variable {L : List V} {x y : V → R}

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem mem_incidents {l : Equation R} {v : V} :
    v ∈ incidents L x y l ↔ v ∈ L ∧ On x y l v := by
  classical
  simp [incidents]

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem incidents_sublist (L : List V) (x y : V → R) (l : Equation R) :
    (incidents L x y l).Sublist L := by
  classical
  exact List.filter_sublist

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem NoFive.bound (h : NoFive L x y) (l : Equation R) :
    (incidents L x y l).length ≤ 4 := by
  apply Classical.byContradiction
  intro hn
  let U := (incidents L x y l).take 5
  have hs : U.Sublist (incidents L x y l) := List.take_sublist _ _
  have hu : U.length = 5 := by unfold U; rw [List.length_take]; omega
  exact h U (hs.trans (incidents_sublist _ _ _ _)) hu l
    (fun _ hv => (mem_incidents.mp (hs.subset hv)).2)

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem NoFive.restrict (h : NoFive L x y) {U : List V} (hu : U.Sublist L) :
    NoFive U x y := fun t h' => h t (h'.trans hu)

def shear (x y : V → R) (t : R) (v : V) : R := x v + t*y v

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem NoFive.shear_cap (h : NoFive L x y) (t : R) : Cap L (shear x y t) y := by
  intro m b
  have hp : -m ≠ 0 ∨ 1-m*t ≠ 0 := by
    by_cases he : -m=0
    · exact .inr (by have hne := Field.zero_ne_one (α := R); grind)
    · exact .inl he
  let l : Equation R := ⟨-m,1-m*t,b,hp⟩
  refine ⟨incidents L x y l,h.bound l,?_⟩
  intro v hv he
  apply mem_incidents.mpr
  refine ⟨hv,?_⟩
  change -m*x v+(1-m*t)*y v=b
  unfold shear at he
  grind

def graph (l : Equation R) (t : R) : R × R :=
  ((-l.A)/(l.B-l.A*t),l.K/(l.B-l.A*t))

private theorem avoid (s : List R) : ∃ t : R, t ∉ s := by
  have h (l : List R) : ∃ m : R, ∀ a ∈ l, a ≤ m := by
    induction l with
    | nil => exact ⟨0,by simp⟩
    | cons a l ih =>
      obtain ⟨m,hm⟩ := ih
      by_cases ha : a ≤ m
      · exact ⟨m,List.forall_mem_cons.mpr ⟨ha,hm⟩⟩
      · exact ⟨a,List.forall_mem_cons.mpr
          ⟨by grind,fun b hb => by have := hm b hb; grind⟩⟩
  obtain ⟨m,hm⟩ := h s
  exact ⟨m+1,fun h => by have := hm _ h; grind⟩

theorem common_shear (marks : List M) (eqn : M → Equation R) :
    ∃ t : R, ∀ e ∈ marks, (eqn e).B-(eqn e).A*t ≠ 0 := by
  obtain ⟨t,ht⟩ := avoid (marks.map fun e => (eqn e).B / (eqn e).A)
  refine ⟨t,?_⟩
  intro e he hz
  have hp := (eqn e).proper
  have hne : (eqn e).A ≠ 0 := by
    intro heq
    rw [heq] at hz
    grind
  have hdiv := Field.div_mul_cancel (x := (eqn e).B) hne
  have hinv := Field.mul_inv_cancel hne
  apply ht
  apply List.mem_map.mpr
  refine ⟨e,he,?_⟩
  have h₁ : (eqn e).B / (eqn e).A * (eqn e).A = t*(eqn e).A := by grind
  have h₂ := congrArg (fun a => a*(eqn e).A⁻¹) h₁
  grind

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem on_graph (x y : V → R) (l : Equation R) {t : R} (h : l.B-l.A*t ≠ 0) (v : V) :
    On x y l v ↔ y v = (graph l t).1 * shear x y t v + (graph l t).2 := by
  have h₁ : (graph l t).1*(l.B-l.A*t) = -l.A := Field.div_mul_cancel h
  have h₂ : (graph l t).2*(l.B-l.A*t) = l.K := Field.div_mul_cancel h
  have hid : (y v - ((graph l t).1 * shear x y t v + (graph l t).2)) * (l.B-l.A*t) =
      l.A*x v+l.B*y v-l.K := by
    unfold shear
    grind
  unfold On
  constructor
  · intro he
    have hinv := Field.mul_inv_cancel h
    have h₃ := congrArg (fun a => a*(l.B-l.A*t)⁻¹) hid
    grind
  · intro he
    rw [he] at hid
    grind

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem preserve_incidents (hL : L.Nodup) {U : List V} (hu : U.Sublist L) (l : Equation R)
    (h : ∀ v ∈ L, On x y l v → v ∈ U) :
    incidents U x y l = incidents L x y l := by
  classical
  have hs : (incidents U x y l).Sublist (incidents L x y l) :=
    hu.filter (fun v => decide (On x y l v))
  have hn : (incidents L x y l).Nodup := hL.sublist (incidents_sublist _ _ _ _)
  have hsub : incidents L x y l ⊆ incidents U x y l := by
    intro v hv
    obtain ⟨ha,hb⟩ := mem_incidents.mp hv
    exact mem_incidents.mpr ⟨h v ha hb,hb⟩
  exact hs.eq_of_length (Nat.le_antisymm hs.length_le (hn.length_le_of_subset hsub))

/-- Sharp scope of this file: localization of arbitrary affine line
records on a finite cap, retaining *exactly* the whole list of original
vertices on each surviving record. Includes vertical and parallel lines. -/
theorem line_localization (L : List V) (x y : V → R) (hL : L.Nodup)
    (hcap : NoFive L x y) (marks : List M) (eqn : M → Equation R)
    (m : Nat) (hm : 16 ≤ m) (hl : m ≤ L.length) (hp : 0 < marks.length) :
    ∃ (U : List V) (l : List M), U.Sublist L ∧ U.Nodup ∧ NoFive U x y ∧
      U.length ≤ 16*m ∧ l.Sublist marks ∧ 0 < l.length ∧
      marks.length*m*m ≤ 6*L.length*L.length*l.length ∧
      ∀ e ∈ l, incidents U x y (eqn e) = incidents L x y (eqn e) := by
  obtain ⟨t,ht⟩ := common_shear marks eqn
  obtain ⟨U,l,hU,hd,hsize,hs,hp',hc,hv⟩ := graph_localization L (shear x y t) y
    (hcap.shear_cap t) hL marks (fun e => graph (eqn e) t) m hm hl hp
  refine ⟨U,l,hU,hd,hcap.restrict hU,hsize,hs,hp',hc,?_⟩
  intro e he
  exact preserve_incidents hL hU _ (fun v h h₀ =>
    hv e he v h ((on_graph x y (eqn e) (ht e (hs.subset he)) v).mp h₀))

/-- The particular four-line application. If marks are distinct original
lines, they remain so since the output is a sublist of the original IDs.
No assertion of global asymptotic sparsity is made here. -/
theorem four_line_localization (L : List V) (x y : V → R) (hL : L.Nodup)
    (hcap : NoFive L x y) (marks : List M) (eqn : M → Equation R)
    (hmarks : marks.Nodup)
    (hfour : ∀ e ∈ marks, (incidents L x y (eqn e)).length = 4)
    (m : Nat) (hm : 16 ≤ m) (hl : m ≤ L.length) (hp : 0 < marks.length) :
    ∃ (U : List V) (l : List M), U.Sublist L ∧ U.Nodup ∧ NoFive U x y ∧
      U.length ≤ 16*m ∧ l.Sublist marks ∧ l.Nodup ∧ 0 < l.length ∧
      marks.length*m*m ≤ 6*L.length*L.length*l.length ∧
      ∀ e ∈ l, incidents U x y (eqn e) = incidents L x y (eqn e) ∧
        (incidents U x y (eqn e)).length = 4 := by
  obtain ⟨U,l,hU,hd,hcap',hsize,hs,hp',hc,hi⟩ :=
    line_localization L x y hL hcap marks eqn m hm hl hp
  refine ⟨U,l,hU,hd,hcap',hsize,hs,hmarks.sublist hs,hp',hc,?_⟩
  intro e he
  exact ⟨hi e he,by rw [hi e he]; exact hfour e (hs.subset he)⟩

/-- Coordinate form of all points lying on a single parametrized line.
The direction may be zero, consistent with the collinearity predicate. -/
def Parametric (x y : V → R) (U : List V) : Prop :=
  ∃ X Y dx dy : R, ∀ v ∈ U, ∃ t : R, x v = t*dx+X ∧ y v = t*dy+Y

/-- A line determined by a base and nonzero direction. -/
structure ParamLine (R : Type) [Field R] where
  X : R
  Y : R
  dx : R
  dy : R
  proper : dx ≠ 0 ∨ dy ≠ 0

def ParamLine.atPoint (l : ParamLine R) (x y : V → R) (v : V) : Prop :=
  ∃ t : R, x v = t*l.dx+l.X ∧ y v = t*l.dy+l.Y

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
def ParamLine.equation (l : ParamLine R) : Equation R :=
  ⟨l.dy,-l.dx,l.dy*l.X-l.dx*l.Y,by have := l.proper; grind⟩

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
private theorem cancel_nonzero {a b d : R} (h : d ≠ 0) (he : a*d=b*d) : a=b := by
  have hi := Field.mul_inv_cancel h
  have := congrArg (fun w => w*d⁻¹) he
  grind

theorem ParamLine.atPoint_iff (l : ParamLine R) (v : V) :
    l.atPoint x y v ↔ On x y l.equation v := by
  unfold On equation
  simp only
  constructor
  · rintro ⟨t,hx,hy⟩
    rw [hx,hy]
    grind
  · intro h
    rcases l.proper with hn | hn
    · let t := (x v-l.X)/l.dx
      have ht : t*l.dx = x v-l.X := Field.div_mul_cancel hn
      refine ⟨t,by grind,?_⟩
      apply cancel_nonzero hn
      grind
    · let t := (y v-l.Y)/l.dy
      have ht : t*l.dy = y v-l.Y := Field.div_mul_cancel hn
      refine ⟨t,?_,by grind⟩
      apply cancel_nonzero hn
      grind

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem parametric_noFive
    (h : ∀ U : List V, U.Sublist L → U.length = 5 → ¬Parametric x y U) :
    NoFive L x y := by
  intro U hu hn l hall
  apply h U hu hn
  rcases l.proper with hp | hp
  · refine ⟨l.K/l.A,0,(-l.B)/l.A,1,?_⟩
    intro v hv
    have h₁ := Field.div_mul_cancel (x := l.K) hp
    have h₂ := Field.div_mul_cancel (x := -l.B) hp
    have he := hall v hv
    unfold On at he
    refine ⟨y v,?_,by grind⟩
    apply cancel_nonzero hp
    grind
  · refine ⟨0,l.K/l.B,1,(-l.A)/l.B,?_⟩
    intro v hv
    have h₁ := Field.div_mul_cancel (x := l.K) hp
    have h₂ := Field.div_mul_cancel (x := -l.A) hp
    have he := hall v hv
    unfold On at he
    refine ⟨x v,by grind,?_⟩
    apply cancel_nonzero hp
    grind

def ParamLine.ofPair (x y : V → R) (a b : V)
    (h : x a ≠ x b ∨ y a ≠ y b) : ParamLine R :=
  ⟨x a,y a,x b-x a,y b-y a,by grind⟩

noncomputable def lineHits (L : List V) (x y : V → R) (l : ParamLine R) : List V := by
  classical
  exact L.filter fun v => decide (l.atPoint x y v)

theorem lineHits_eq (L : List V) (x y : V → R) (l : ParamLine R) :
    lineHits L x y l = incidents L x y l.equation := by
  classical
  have h : (fun v => decide (l.atPoint x y v)) =
      (fun v => decide (On x y l.equation v)) := by
    funext v
    simp only [ParamLine.atPoint_iff]
  exact congrArg (fun f => L.filter f) h

/-- Coordinate version suited to the original parametrized-affine-span
definition. Original marks may use the ParamLine.ofPair constructor.
The cap is tested only on five-point sublists of the input. -/
theorem parametric_four_localization (L : List V) (x y : V → R) (hL : L.Nodup)
    (hcap : ∀ U : List V, U.Sublist L → U.length = 5 → ¬Parametric x y U)
    (marks : List M) (lines : M → ParamLine R)
    (hmarks : marks.Nodup)
    (hfour : ∀ e ∈ marks, (lineHits L x y (lines e)).length = 4)
    (m : Nat) (hm : 16 ≤ m) (hl : m ≤ L.length) (hp : 0 < marks.length) :
    ∃ (U : List V) (l : List M), U.Sublist L ∧ U.Nodup ∧
      (∀ W : List V, W.Sublist U → W.length = 5 → ¬Parametric x y W) ∧
      U.length ≤ 16*m ∧ l.Sublist marks ∧ l.Nodup ∧ 0 < l.length ∧
      marks.length*m*m ≤ 6*L.length*L.length*l.length ∧
      ∀ e ∈ l, lineHits U x y (lines e) = lineHits L x y (lines e) ∧
        (lineHits U x y (lines e)).length = 4 := by
  have hi (e : M) (he : e ∈ marks) :
      (incidents L x y (lines e).equation).length = 4 := by
    rw [← lineHits_eq]
    exact hfour e he
  obtain ⟨U,l,hU,hdu,_,hsize,hs,hds,hpos,hcnt,hf⟩ :=
    four_line_localization L x y hL (parametric_noFive hcap)
      marks (fun e => (lines e).equation) hmarks hi m hm hl hp
  refine ⟨U,l,hU,hdu,(fun W hw => hcap W (hw.trans hU)),hsize,hs,hds,hpos,hcnt,?_⟩
  intro e he
  rw [lineHits_eq,lineHits_eq]
  exact hf e he

end CapPlane101

#print axioms CapPlane101.NoFive.bound
#print axioms CapPlane101.NoFive.shear_cap
#print axioms CapPlane101.common_shear
#print axioms CapPlane101.on_graph
#print axioms CapPlane101.preserve_incidents
#print axioms CapPlane101.line_localization
#print axioms CapPlane101.four_line_localization
#print axioms CapPlane101.ParamLine.atPoint_iff
#print axioms CapPlane101.parametric_noFive
#print axioms CapPlane101.parametric_four_localization
