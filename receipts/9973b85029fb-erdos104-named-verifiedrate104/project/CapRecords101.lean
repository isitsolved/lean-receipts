import CapPlane101
import CapGaps101

/-!
# Direct marked-record and separated chart interface

Vertices are arbitrary distinct points. A line has a base point and
nonzero direction, with vertical directions allowed. Distinct line IDs
are required to represent distinct geometric subsets of the plane, not
just different parametrizations of the same line. No quadruple ordering
or graph cap assumption is needed in the input.
-/

namespace CapRecords101
open Lean.Grind CapChart101 CapRoles101 CapRank101 CapBinary101 CapWide101
  CapProjection101 CapGaps101 CapPlane101

variable {R V I : Type} [Field R]

def Points (s : List V) (x y : V → R) :=
  ∀ a ∈ s, ∀ b ∈ s, x a=x b → y a=y b → a=b

def Through (L : ParamLine R) (a b : R) :=
  ∃ t : R, a=t*L.dx+L.X ∧ b=t*L.dy+L.Y

def Lines (l : List I) (L : I → ParamLine R) :=
  ∀ e ∈ l, ∀ f ∈ l, (∀ a b, Through (L e) a b ↔ Through (L f) a b) → e=f

structure Raw (s : List V) (l : List I) (L : I → ParamLine R) (x y : V → R) : Prop where
  vertices : s.Nodup
  distinct : Points s x y
  cap : ∀ U : List V, U.Sublist s → U.length = 5 → ¬Parametric x y U
  ids : l.Nodup
  lines : Lines l L
  four : ∀ e ∈ l, (lineHits s x y (L e)).length = 4

def ArrayOf (s : List V) (l : List I) (L : I → ParamLine R)
    (x y : V → R) (q : I → Quad V) :=
  ∀ e ∈ l, lineHits s x y (L e) = [(q e).a,(q e).b,(q e).c,(q e).d]

variable {s : List V} {l : List I} {L : I → ParamLine R} {q : I → Quad V}
  {x y X Y : V → R}

omit [Field R] in
theorem four_list (s : List V) (h : s.length=4) :
    ∃ q : Quad V, s=[q.a,q.b,q.c,q.d] := by
  match s with
  | [a,b,c,d] => exact ⟨⟨a,b,c,d⟩,rfl⟩
  | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp at h

theorem Raw.array (h : Raw s l L x y) (hs : 0 < s.length) :
    ∃ q, ArrayOf s l L x y q := by
  classical
  obtain ⟨z,_⟩ := List.exists_mem_of_length_pos hs
  let f := fun e (he : e ∈ l) => four_list _ (h.four e he)
  let w := fun e => if he : e ∈ l then Classical.choose (f e he) else (⟨z,z,z,z⟩ : Quad V)
  refine ⟨w,?_⟩
  intro e he
  simp only [w,dif_pos he]
  exact Classical.choose_spec (f e he)

variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]

theorem ArrayOf.hit (h : ArrayOf s l L x y q) {e : I} (he : e ∈ l) {v : V} :
    (q e).Uses v ↔ v ∈ s ∧ On x y (L e).equation v := by
  rw [← mem_incidents,← lineHits_eq,h e he]
  simp [Quad.Uses]

theorem ArrayOf.distinct (h : ArrayOf s l L x y q) (hs : s.Nodup)
    {e : I} (he : e ∈ l) : (q e).Distinct := by
  have hd := hs.sublist (incidents_sublist s x y (L e).equation)
  rw [← lineHits_eq,h e he] at hd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at hd
  unfold Quad.Distinct
  grind

theorem ArrayOf.members (h : ArrayOf s l L x y q)
    {e : I} (he : e ∈ l) : (q e).InList s :=
  ⟨((h.hit he).mp (.inl rfl)).1,((h.hit he).mp (.inr (.inl rfl))).1,
    ((h.hit he).mp (.inr (.inr (.inl rfl)))).1,
    ((h.hit he).mp (.inr (.inr (.inr rfl)))).1⟩

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem Points.shear (h : Points s x y) (t : R) : Points s (CapPlane101.shear x y t) y := by
  intro a ha b hb hx hy
  unfold CapPlane101.shear at hx
  exact h a ha b hb (by grind) hy

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
private theorem cancel {a b c : R} (hc : c ≠ 0) (hh : a*c=b*c) : a=b := by
  have := Field.mul_inv_cancel hc
  have := congrArg (fun z => z*c⁻¹) hh
  grind

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem Points.image (h : Points s x y) (hc : Change s x y X Y) : Points s X Y := by
  intro a ha b hb hx hy
  have he := hc.injective ha hb hx
  obtain ⟨_,_,c,d,k,_,hk,hh⟩ := hc
  have h₁ := (hh a ha).2.2
  have h₂ := (hh b hb).2.2
  rw [hy,he] at h₁
  exact h a ha b hb he (cancel hk (by grind))

theorem graph_equiv (L : ParamLine R) {t : R}
    (h : L.equation.B-L.equation.A*t ≠ 0) (a b : R) :
    Through L a b ↔ b=(graph L.equation t).1*(a+t*b)+(graph L.equation t).2 := by
  let X := fun _ : Unit => a
  let Y := fun _ : Unit => b
  exact (L.atPoint_iff (x := X) (y := Y) ()).trans (on_graph X Y _ h ())

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem distinct_slopes {p u : R × R} {a b : V} (ha : a ∈ s) (hb : b ∈ s)
    (h : Points s x y) (hne : a ≠ b)
    (h₁ : y a=p.1*x a+p.2) (h₂ : y b=p.1*x b+p.2)
    (h₃ : y a=u.1*x a+u.2) (h₄ : y b=u.1*x b+u.2) : p=u := by
  have hx : x a-x b ≠ 0 := by
    intro hz
    have he : x a=x b := by grind
    rw [he] at h₁
    exact hne (h a ha b hb he (by grind))
  have hm : p.1=u.1 := cancel hx (by grind)
  rw [hm] at h₁
  exact Prod.ext hm (by grind)

theorem Raw.data (h : Raw s l L x y) (hq : ArrayOf s l L x y q) :
    ∃ t, Data s l q (shear x y t) y := by
  obtain ⟨t,ht⟩ := common_shear l (fun e => (L e).equation)
  let X := shear x y t
  let g := fun e => graph (L e).equation t
  have hi (e : I) (he : e ∈ l) (v : V) (hv : (q e).Uses v) :
      y v=(g e).1*X v+(g e).2 :=
    (on_graph x y _ (ht e he) v).mp ((hq.hit he).mp hv).2
  have hp : Points s X y := h.distinct.shear t
  refine ⟨t,(parametric_noFive h.cap).shear_cap t,h.vertices,h.ids,
    fun e he => hq.members he,fun e he => hq.distinct h.vertices he,?_,?_,
    fun e he => ⟨(g e).1,(g e).2,hi e he⟩⟩
  · intro e he f hf a b hne ha hb ha' hb'
    have hy : g e=g f := distinct_slopes ((hq.hit he).mp ha).1 ((hq.hit he).mp hb).1 hp
      hne (hi e he a ha) (hi e he b hb) (hi f hf a ha') (hi f hf b hb')
    apply h.lines e he f hf
    intro A B
    rw [graph_equiv (L e) (ht e he),graph_equiv (L f) (ht f hf)]
    unfold g at hy
    rw [hy]
  · intro e he a b ha hb hx
    have ha' := hi e he a ha
    have hb' := hi e he b hb
    change X a=X b at hx
    rw [hx] at ha'
    exact hp a ((hq.hit he).mp ha).1 b ((hq.hit he).mp hb).1 hx (by grind)

theorem parametric_chart (hn : PositiveRoots R) (ha : Accumulates R)
    {δ : R} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ (m : Nat) (ρ η : R) (Z : List R), 16 ≤ m ∧ 0 < ρ ∧ 0 < η ∧
      ∀ (s : List V) (l : List I) (L : I → ParamLine R) (x y : V → R),
        Raw s l L x y → m ≤ s.length →
        δ*(cnt R s.length*cnt R s.length) ≤ cnt R l.length →
        ∃ (t : R) (X Y : V → R) (l' : List I) (q : I → Quad V) (z : Quad R),
          ArrayOf s l L x y q ∧ Change s (shear x y t) y X Y ∧
          Points s X Y ∧ l'.Sublist l ∧
          ρ*(cnt R s.length*cnt R s.length) ≤ cnt R l'.length ∧
          Data s l' q X Y ∧ z.InList Z ∧ Apart η z ∧ (∀ v ∈ s, Box 1 (Y v)) ∧
          ∀ e ∈ l', Around η X z (q e) ∧ Separation (8*η) X (q e) := by
  obtain ⟨m,ρ,η,Z,hm,hρ,hη,hu⟩ := uniform_chart (V := V) (I := I) hn ha hδ hδ'
  refine ⟨m,ρ,η,Z,hm,hρ,hη,?_⟩
  intro s l L x y h hs hd
  obtain ⟨q,hq⟩ := h.array (by omega)
  obtain ⟨t,ht⟩ := h.data hq
  obtain ⟨X,Y,l',z,hC,hL,hM,hD,hz,hz',hY,hA⟩ := hu s l q _ _ ht hs hd
  exact ⟨t,X,Y,l',q,z,hq,hC,(h.distinct.shear t).image hC,hL,hM,hD,hz,hz',hY,hA⟩

/-- Elements of the dual physical plane are (m,b). The carrier of an
original point v is b=Y(v)-X(v)m. -/
def Touch (X Y : V → R) (w : R × R) (v : V) := Y v=w.1*X v+w.2

structure Physical (s : List V) (l : List I) (q : I → Quad V)
    (X Y : V → R) (w : I → R × R) (η : R) : Prop where
  points : Points s X Y
  ids : ∀ e ∈ l, ∀ f ∈ l, w e=w f → e=f
  exactHits : ∀ e ∈ l, ∀ v ∈ s, Touch X Y (w e) v ↔ (q e).Uses v
  position : ∀ e ∈ l, Box 1 (η*(w e).1) ∧ Box (1+η) (η*(w e).2)

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem exact_hits (h : Data s l q X Y) {e : I} (he : e ∈ l) {w : R × R}
    (hw : ∀ v, (q e).Uses v → Touch X Y w v) :
    ∀ v ∈ s, Touch X Y w v ↔ (q e).Uses v := by
  intro v hv
  refine ⟨?_,hw v⟩
  intro ht
  apply Classical.byContradiction
  intro hn
  let u := q e
  let t := [v,u.a,u.b,u.c,u.d]
  have hd : t.Nodup := by
    have hh : u.Distinct := h.dist e he
    change ¬u.Uses v at hn
    unfold Quad.Distinct at hh
    unfold Quad.Uses at hn
    simp only [t,List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]
    grind
  obtain ⟨ls,hl,hc⟩ := h.cap w.1 w.2
  have hsub : t ⊆ ls := by
    intro p hp
    have hp' : p=v ∨ (q e).Uses p := by
      simp only [t,u,List.mem_cons,List.not_mem_nil] at hp
      unfold Quad.Uses
      grind
    rcases hp' with rfl|h'
    · exact hc p hv ht
    · exact hc p (h.mem he h') (hw p h')
  have hh := hd.length_le_of_subset hsub
  change 5 ≤ ls.length at hh
  omega

theorem mark_bound (h : Data s l q X Y) {η : R} (hη : 0 < η)
    (hY : ∀ v ∈ s, Box 1 (Y v)) {e : I} (he : e ∈ l)
    (hx : Separation (8*η) X (q e)) {w : R × R}
    (hw : ∀ v, (q e).Uses v → Touch X Y w v) :
    Box 1 (η*w.1) ∧ Box (1+η) (η*w.2) := by
  let a := (q e).a
  let b := (q e).b
  have ha : (q e).Uses a := .inl rfl
  have hb : (q e).Uses b := .inr (.inl rfl)
  have h₁ := hw a ha
  have h₂ := hw b hb
  have h₃ := hY a (h.mem he ha)
  have h₄ := hY b (h.mem he hb)
  have h₅ := hx.2 a b ha hb (h.dist e he).1
  have h₆ := hx.1 a ha
  unfold Touch at h₁ h₂
  unfold Box at *
  have hs : Box 1 (η*w.1) := by
    have ht : 8*η < X a-X b ∨ 8*η < X b-X a := by grind
    have hm : 0 ≤ w.1 ∨ 0 ≤ -w.1 := by grind
    unfold Box
    rcases ht with ht|ht <;> rcases hm with hm|hm <;>
      have hmul := OrderedRing.mul_le_mul_of_nonneg_left (Std.le_of_lt ht) hm <;>
      have hsgn := OrderedRing.mul_nonneg (by grind : 0 ≤ η) hm <;> grind
  have hh := box_mul hs (show Box 1 (X a) from h₆)
  have hy := OrderedRing.mul_le_mul_of_nonneg_left h₃.1 (by grind : 0 ≤ η)
  have hy' := OrderedRing.mul_le_mul_of_nonneg_left h₃.2 (by grind : 0 ≤ η)
  have hmul := congrArg (fun a => η*a) h₁
  unfold Box at hs hh
  grind

theorem physical_exists (h : Data s l q X Y) (hp : Points s X Y) {η : R} (hη : 0 < η)
    (hY : ∀ v ∈ s, Box 1 (Y v)) (hx : ∀ e ∈ l, Separation (8*η) X (q e)) :
    ∃ w, Physical s l q X Y w η := by
  classical
  have hw (e : I) (he : e ∈ l) : ∃ w, ∀ v, (q e).Uses v → Touch X Y w v := by
    obtain ⟨m,b,hm⟩ := h.inc e he
    exact ⟨(m,b),hm⟩
  let w := fun e => if he : e ∈ l then Classical.choose (hw e he) else (0,0)
  have h₁ (e : I) (he : e ∈ l) : ∀ v, (q e).Uses v → Touch X Y (w e) v := by
    simp only [w,dif_pos he]
    exact Classical.choose_spec (hw e he)
  have h₂ (e : I) (he : e ∈ l) := exact_hits h he (h₁ e he)
  refine ⟨w,hp,?_,h₂,fun e he => mark_bound h hη hY he (hx e he) (h₁ e he)⟩
  intro e he f hf heq
  have h₃ (v : V) (hv : (q e).Uses v) : (q f).Uses v :=
    (h₂ f hf v (h.mem he hv)).mp (heq ▸ h₁ e he v hv)
  exact h.uniq e he f hf (q e).a (q e).b (h.dist e he).1
    (.inl rfl) (.inr (.inl rfl)) (h₃ _ (.inl rfl)) (h₃ _ (.inr (.inl rfl)))

/-- The physical input from arbitrary affine parametrized lines. Original
order is retained, every marked position has exactly its four designated
original carriers even among the unused input vertices, and the pole and
shear are common to the whole geometry. -/
theorem parametric_physical (hn : PositiveRoots R) (ha : Accumulates R)
    {δ : R} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ (m : Nat) (ρ η : R) (Z : List R), 16 ≤ m ∧ 0 < ρ ∧ 0 < η ∧
      ∀ (s : List V) (l : List I) (L : I → ParamLine R) (x y : V → R),
        Raw s l L x y → m ≤ s.length →
        δ*(cnt R s.length*cnt R s.length) ≤ cnt R l.length →
        ∃ (t : R) (X Y : V → R) (l' : List I) (q : I → Quad V) (z : Quad R)
          (w : I → R × R),
          ArrayOf s l L x y q ∧ Change s (shear x y t) y X Y ∧
          Physical s l' q X Y w η ∧ l'.Sublist l ∧
          ρ*(cnt R s.length*cnt R s.length) ≤ cnt R l'.length ∧
          Data s l' q X Y ∧ z.InList Z ∧ Apart η z ∧ (∀ v ∈ s, Box 1 (Y v)) ∧
          ∀ e ∈ l', Around η X z (q e) ∧ Separation (8*η) X (q e) := by
  obtain ⟨m,ρ,η,Z,hm,hρ,hη,hu⟩ := parametric_chart (V := V) (I := I) hn ha hδ hδ'
  refine ⟨m,ρ,η,Z,hm,hρ,hη,?_⟩
  intro s l L x y h hs hd
  obtain ⟨t,X,Y,l',q,z,hq,hC,hP,hL,hM,hD,hz,hz',hY,hA⟩ := hu s l L x y h hs hd
  obtain ⟨w,hw⟩ := physical_exists hD hP hη hY (fun e he => (hA e he).2)
  exact ⟨t,X,Y,l',q,z,w,hq,hC,hw,hL,hM,hD,hz,hz',hY,hA⟩

end CapRecords101

#print axioms CapRecords101.Raw.array
#print axioms CapRecords101.ArrayOf.hit
#print axioms CapRecords101.ArrayOf.distinct
#print axioms CapRecords101.Points.image
#print axioms CapRecords101.graph_equiv
#print axioms CapRecords101.distinct_slopes
#print axioms CapRecords101.Raw.data
#print axioms CapRecords101.parametric_chart
#print axioms CapRecords101.exact_hits
#print axioms CapRecords101.mark_bound
#print axioms CapRecords101.physical_exists
#print axioms CapRecords101.parametric_physical
