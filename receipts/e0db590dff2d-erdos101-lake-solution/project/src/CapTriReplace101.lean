import CapAuxLink101
import CapTriWindow101
namespace CapTriReplace101
open Filter Classical
noncomputable section

open CapScaleVal101 CapVal101 CapAD101 CapAuxLink101 CapAuxScale101 CapAuxSpec101
  CapAuxWindow101 CapAuxX101 CapBits101 CapChart101 CapTriWindow101
open CapBall101 (convert)
set_option maxHeartbeats 1800000
variable {K:IntermediateField RF AC} [FiniteDimensional RF K] {S:Finset K}
    {β:Type} {u:β→K} {C M N j:ℕ} {T:Result K C M S u N}
    {W:Window K} {e f:Quad Ref} {x y:Ref→T.L}

def slope (x y:Ref→T.L) (e:Quad Ref) :=
  (y e.b-y e.a)/(x e.b-x e.a)

def line (W:Window K) (x y:Ref→T.L) (i:Ref) : T.L :=
  if h:∃e∈W.marks,e.d=i then slope x y h.choose else 0

def active (W:Window K) (i:Ref) := W.role i≠.D ∨ ∃e∈W.marks,e.d=i
def ids (W:Window K) := W.ids.filter (fun i=>decide (active W i))

structure Trial (W:Window K) (T:Result K C M S u N) (x y:Ref→T.L) (j:ℕ) : Prop where
  can : Canon W
  zero : Linked T j 0 0
  one : Linked T j 1 1
  enough : j+4≤N
  abscissa : ∀a∈W.ids,W.role a≠.D → Linked T j (W.x a) (x a)
  ordinate : ∀a∈W.ids,W.role a≠.D → Linked T j (W.y a) (y a)
  ratio : ∀e∈W.marks,Linked T j (W.ratio e) (IntermediateField.inclusion T.ext (W.ratio e))

theorem Trial.slope (h:Trial W T x y j) (he:e∈W.marks) :
    Linked T (j+2) (W.y e.d) (slope x y e) := by
  obtain ⟨a,b,_,_⟩ := W.real.g.vertices _ he
  obtain ⟨A,B,_,_⟩ := roles h.can he
  have ha : W.role e.a≠.D := by rw [A];decide
  have hb : W.role e.b≠.D := by rw [B];decide
  have hd := (h.ordinate _ b hb).sub (h.ordinate _ a ha)
  have hx := (h.abscissa _ b hb).sub (h.abscissa _ a ha)
  obtain ⟨nn,eq⟩ := segment h.can he
  have hh := hd.div hx
  rw [eq,mul_div_cancel_left₀ _ nn] at hh
  exact hh

theorem Trial.direction (h:Trial W T x y j) {i:Ref} (hi:∃e∈W.marks,e.d=i) :
    Linked T (j+2) (W.y i) (line W x y i) := by
  rw [line,dif_pos hi]
  have hh := h.slope hi.choose_spec.1
  rw [hi.choose_spec.2] at hh
  exact hh

def X (W:Window K) (x:Ref→T.L) (i:Ref) : T.L := if W.role i=.D then 0 else x i
def Y (W:Window K) (x y:Ref→T.L) (i:Ref) : T.L := if W.role i=.D then line W x y i else y i

theorem mem {i:Ref} : i∈ids W ↔ i∈W.ids ∧ active W i := by simp [ids]
theorem subset (W:Window K) : (ids W).Sublist W.ids := List.filter_sublist

theorem all (h:Canon W) (he:e∈W.marks) :
    e.a∈ids W ∧ e.b∈ids W ∧ e.c∈ids W ∧ e.d∈ids W := by
  obtain ⟨a,b,c,d⟩ := W.real.g.vertices _ he
  obtain ⟨A,B,C,_⟩ := roles h he
  exact ⟨mem.mpr ⟨a,.inl (by rw [A];decide)⟩,mem.mpr ⟨b,.inl (by rw [B];decide)⟩,
    mem.mpr ⟨c,.inl (by rw [C];decide)⟩,mem.mpr ⟨d,.inr ⟨_,he,rfl⟩⟩⟩

theorem Trial.x_at (h:Trial W T x y j) {i:Ref} (hi:i∈ids W) (hn:W.role i≠.D) :
    Linked T (j+2) (W.x i) (X W x i) := by
  unfold X
  rw [if_neg hn]
  exact (h.abscissa _ (mem.mp hi).1 hn).up (by omega)

theorem Trial.y_at (h:Trial W T x y j) {i:Ref} (hi:i∈ids W) :
    Linked T (j+2) (W.y i) (Y W x y i) := by
  unfold Y
  obtain ⟨hi,hact⟩ := mem.mp hi
  by_cases hn:W.role i=.D
  · rw [if_pos hn]
    exact h.direction (hact.resolve_left (not_not.mpr hn))
  rw [if_neg hn]
  exact (h.ordinate _ hi hn).up (by omega)

theorem Trial.inc (h:Trial W T x y j) (he:e∈W.marks) :
    CapAffineSplit101.Incides (X W x) (Y W x y) (W.quad e) := by
  have hs := W.inc _ he
  rw [h.can _ he] at hs ⊢
  simp only [CapAffineSplit101.Incides,convert] at hs ⊢
  obtain ⟨t,ea,eb,ec⟩ := hs
  obtain ⟨a,b,c,d⟩ := all h.can he
  obtain ⟨A,B,C,_⟩ := roles h.can he
  have eq (i:Ref) (hi:i∈ids W) (hn:W.role i≠.D) (et:W.y i=W.y e.d*W.x i+t) :
      Linked T (j+4) t (Y W x y i-Y W x y e.d*X W x i) := by
    have h₁ := ((h.y_at hi).up (show j+2≤j+3 by omega)).sub
      ((h.y_at d).mul (h.x_at hi hn))
    rwa [et,add_sub_cancel_left] at h₁
  have h₁ := eq _ a (by rw [A];decide) ea
  have h₂ := eq _ b (by rw [B];decide) eb
  have h₃ := eq _ c (by rw [C];decide) ec
  refine ⟨Y W x y e.a-Y W x y e.d*X W x e.a,?_,?_,?_⟩
  · exact (sub_eq_iff_eq_add'.mp rfl)
  · exact sub_eq_iff_eq_add'.mp ((h₂.eq h₁ h.enough).mp rfl)
  · exact sub_eq_iff_eq_add'.mp ((h₃.eq h₁ h.enough).mp rfl)

theorem Trial.combo (h:Trial W T x y j) (he:e∈W.marks) :
    let z:=W.quad e
    let r:=IntermediateField.inclusion T.ext (W.ratio e)
    X W x z.c=(1-r)*X W x z.a+r*X W x z.b ∧
    Y W x y z.c=(1-r)*Y W x y z.a+r*Y W x y z.b := by
  have old := W.combo _ he
  rw [h.can _ he] at old ⊢
  simp only [convert] at old ⊢
  obtain ⟨a,b,c,_⟩ := all h.can he
  obtain ⟨A,B,C,_⟩ := roles h.can he
  have rr := h.ratio _ he
  have r := rr.up (show j≤j+2 by omega)
  have t := (h.one.sub rr).up (show j+1≤j+2 by omega)
  have aa := h.x_at a (by rw [A];decide)
  have bb := h.x_at b (by rw [B];decide)
  have cc := h.x_at c (by rw [C];decide)
  exact ⟨((cc.up (by omega)).eq ((t.mul aa).add (r.mul bb)) h.enough).mp old.1,
    (((h.y_at c).up (by omega)).eq ((t.mul (h.y_at a)).add
      (r.mul (h.y_at b))) h.enough).mp old.2⟩

theorem Trial.window (h:Trial W T x y j) :
    ∃Z:Window T.L,Z.marks=W.marks ∧ Z.ids=ids W ∧
      Z.ratio=IntermediateField.inclusion T.ext ∘ W.ratio ∧ Z.x=X W x ∧ Z.y=Y W x y := by
  have ns : j+2≤N := by have := h.enough;omega
  have real := W.real.restrict (subset W) (List.Sublist.refl _) (fun _ he=>all h.can he)
  refine ⟨⟨ids W,W.marks,W.Y,real,W.thin.restrict real.nv (subset W).subset,W.quad,W.order,
    W.role,W.aligned,X W x,Y W x y,IntermediateField.inclusion T.ext ∘ W.ratio,
    fun _ he=>h.inc he,fun _ he=>h.combo he,?_,?_,?_,?_⟩,rfl,rfl,rfl,rfl,rfl⟩
  · intro e he
    have pos := Nat.mul_pos T.pos (W.positive _ he)
    rw [←T.eqn] at pos
    exact Nat.pos_of_mul_pos_left pos
  · intro a ha b hb na nb ne eq
    exact W.away _ (mem.mp ha).1 _ (mem.mp hb).1 na nb ne
      (((h.x_at ha na).eq (h.x_at hb nb) ns).mpr eq)
  · intro a ha b hb na nb ex ey
    exact W.inject _ (mem.mp ha).1 _ (mem.mp hb).1 na nb
      (((h.x_at ha na).eq (h.x_at hb nb) ns).mpr ex)
      (((h.y_at ha).eq (h.y_at hb) ns).mpr ey)
  · intro a ha b hb na nb ey
    exact W.dirs _ (mem.mp ha).1 _ (mem.mp hb).1 na nb
      (((h.y_at ha).eq (h.y_at hb) ns).mpr ey)

theorem Trial.low (h:Trial W T x y j) :
    ∃Z:Window T.L,∃H:ℕ,Z.marks=W.marks ∧ Z.ids.length≤W.ids.length ∧
      fac K * total Z=T.c*total W ∧ Low Z H ∧ fac K*H≤T.c*rate C M (j+2) := by
  obtain ⟨Z,eq,ei,er,ex,ey⟩ := h.window
  have fp : 0<fac K := Nat.factorial_pos _
  refine ⟨Z,T.c*rate C M (j+2)/fac K,eq,by rw [ei]; exact (subset W).length_le,
    ?_,?_,Nat.mul_div_le _ _⟩
  · unfold total
    rw [eq,er,←mass_mul,←mass_mul]
    exact mass_congr fun _ _=>T.eqn _
  · intro i hi
    rw [ei] at hi
    rw [ex,ey]
    constructor
    · by_cases hd:W.role i=.D
      · simp [X,hd]
      apply (Nat.le_div_iff_mul_le fp).mpr
      rw [mul_comm]
      exact (h.x_at hi hd).cost
    · apply (Nat.le_div_iff_mul_le fp).mpr
      rw [mul_comm]
      exact (h.y_at hi).cost


end
end CapTriReplace101
#print axioms CapTriReplace101.Trial.direction
#print axioms CapTriReplace101.Trial.inc
#print axioms CapTriReplace101.Trial.combo
#print axioms CapTriReplace101.Trial.window
#print axioms CapTriReplace101.Trial.low
