import CapForm101

/-!
# Projectivity, nonflatness and the complementary estimate

The only geometric assumptions are that all four points of a record are
on the projective line through its first two points, and that a nonempty
subfamily lying in a common projective line has a common vertex.
-/

namespace CapProject101
open Lean.Grind CapVal101 CapResidue101 CapForm101 CapBall101 CapWide101
  CapOrient101 CapHalves101 CapQBound101 CapAD101
noncomputable section
open Classical
set_option maxHeartbeats 1400000
variable {F V I J : Type} [Field F] {v : Place F} {s : List V}
  {X : V → I → F} {h : V → Int} {g : V → V → Nat} {a b z : V}
  {f u : Form v I} {c : F} {E L : List (Quad V)} {q : Quad V → Four V}


def vertices (p : Four V) : List V := [p.a,p.b,p.c,p.d]

theorem in_vertices {z : V} {p : Four V} : z∈vertices p ↔ p.Uses z := by
  simp [vertices,CapRoles101.Quad.Uses]

theorem all_vertices {p r : Four V} (h : Reorder p r) (hz : p.Uses z) : r.Uses z := by
  apply Classical.byContradiction
  intro hn
  have hm : z∉vertices r := fun h' => hn (in_vertices.mp h')
  have hh : (vertices r).Nodup := by
    have hd := h.1
    unfold CapRoles101.Quad.Distinct at hd
    simp [vertices]
    grind
  have ht := List.nodup_cons.mpr ⟨hm,hh⟩
  have le : (z::vertices r).length ≤ (vertices p).length := by
    apply ht.length_le_of_subset
    intro a ha
    rcases List.mem_cons.mp ha with rfl|he
    · exact in_vertices.mpr hz
    · exact in_vertices.mpr (h.2 _ (in_vertices.mp he))
  simp [vertices] at le

def Span (X : V → I → F) (a b z : V) :=
  ∃ A B : F, ∀ j, X z j=A*X a j+B*X b j

def Collinear (X : V → I → F) (E : List (Quad V)) :=
  ∀ e ∈ E, ∀ z, (convert e).Uses z → Span X e.a e.b z

def NoFlat (X : V → I → F) (E : List (Quad V)) :=
  ∀ L : List (Quad V), L ⊆ E → L ≠ [] → ∀ a b : V, a≠b →
    (∀ e ∈ L, ∀ z, (convert e).Uses z → Span X a b z) →
    ∃ z, ∀ e ∈ L, (convert e).Uses z

def value (X : V → I → F) (f : Form v I) (j : I) (z : V) :=
  X z j/f.eval (X z)

def Aff (X : V → I → F) (f u : Form v I) (c : F) (j : I) (M B : F) (z : V) :=
  X z j=M*(u.eval (X z)+c*f.eval (X z))+B*f.eval (X z)

theorem affine_iff (h : f.eval (X z) ≠ 0) (u : Form v I) (c : F) (j : I)
    (M B : F) : Aff X f u c j M B z ↔ value X f j z=M*axis X f u c z+B := by
  have hy : value X f j z*f.eval (X z)=X z j := Field.div_mul_cancel h
  have hx : scalar X f u z*f.eval (X z)=u.eval (X z) := Field.div_mul_cancel h
  unfold Aff axis
  grind

theorem extend {j : I} {M B : F} (ha : Aff X f u c j M B a) (hb : Aff X f u c j M B b)
    (hs : Span X a b z) : Aff X f u c j M B z := by
  obtain ⟨A,B',he⟩ := hs
  have h₁ : X z=fun i => A*X a i+B'*X b i := funext he
  unfold Aff at *
  rw [h₁,f.combo,u.combo]
  grind

theorem through {x : V → F} (y : V → F) (hne : x a≠x b) :
    ∃ M B : F, y a=M*x a+B ∧ y b=M*x b+B := by
  let M := (y b-y a)/(x b-x a)
  have hm : M*(x b-x a)=y b-y a := Field.div_mul_cancel (by grind)
  exact ⟨M,y a-M*x a,by grind,by grind⟩

theorem on_line (hf : ∀ i ∈ s, f.eval (X i) ≠ 0)
    (hx : Separates s (axis X f u c)) (j : I)
    {e : Quad V} (he : e∈E) (hp : proper e) (hs : (convert e).InList s)
    (hl : Collinear X E) {p : Four V} (hr : Reorder (convert e) p) :
    Line (axis X f u c) (value X f j) p := by
  have hn : e.a≠e.b := by
    unfold proper at hp
    simp at hp
    grind
  obtain ⟨M,B,ha,hb⟩ := through (value X f j) (hx _ hs.1 _ hs.2.1 hn)
  have h₁ := (affine_iff (hf e.a hs.1) u c j M B).mpr ha
  have h₂ := (affine_iff (hf e.b hs.2.1) u c j M B).mpr hb
  have valid {z : V} (hz : p.Uses z) :
      value X f j z=M*axis X f u c z+B := by
    have hm := hr.2 z hz
    have hm' : z ∈ s := by
      unfold CapRoles101.Quad.Uses at hm
      unfold CapRoles101.Quad.InList at hs
      grind
    exact (affine_iff (hf _ hm') u c j M B).mp (extend h₁ h₂ (hl e he z hm))
  exact ⟨M,B,valid (.inl rfl),valid (.inr (.inl rfl)),
    valid (.inr (.inr (.inl rfl))),valid (.inr (.inr (.inr rfl)))⟩

theorem recover (hf : ∀ i ∈ s, f.eval (X i) ≠ 0)
    (ha : a∈s) (hb : b∈s) (hz : z∈s) {x : V → F} (hne : x a ≠ x b)
    (h : ∀ j : I, ∃ M B : F, value X f j a=M*x a+B ∧
      value X f j b=M*x b+B ∧ value X f j z=M*x z+B) :
    Span X a b z := by
  let r := (x z-x a)/(x b-x a)
  have hr : r*(x b-x a)=x z-x a := Field.div_mul_cancel (by grind)
  let A := ((1-r)*f.eval (X z))/f.eval (X a)
  let B := (r*f.eval (X z))/f.eval (X b)
  have hA : A*f.eval (X a)=(1-r)*f.eval (X z) := Field.div_mul_cancel (hf a ha)
  have hB : B*f.eval (X b)=r*f.eval (X z) := Field.div_mul_cancel (hf b hb)
  refine ⟨A,B,?_⟩
  intro j
  obtain ⟨M,C,h₁,h₂,h₃⟩ := h j
  have hh : value X f j z=(1-r)*value X f j a+r*value X f j b := by grind
  have hy {w : V} (hw : w∈s) : value X f j w*f.eval (X w)=X w j :=
    Field.div_mul_cancel (hf _ hw)
  rw [←hy hz,←hy ha,←hy hb,hh]
  grind

def eraseLine (x y : V → F) (M B : F) (z : V) := y z-(M*x z+B)

theorem erased {x y : V → F} {p : Four V} (hp : Line x y p) (M B : F) :
    Line x (eraseLine x y M B) p := by
  obtain ⟨N,C,ha,hb,hc,hd⟩ := hp
  exact ⟨N-M,C-B,by unfold eraseLine;grind,by unfold eraseLine;grind,
    by unfold eraseLine;grind,by unfold eraseLine;grind⟩

theorem choose_axis_coord (hf : ∀ i ∈ s, f.eval (X i) ≠ 0)
    {x : V → F} (hx : Separates s x) (hn : NoFlat X E)
    (hl : L ⊆ E) (he : L≠[]) (hr : ∀ e∈L, Reorder (convert e) (q e))
    (hno : NoCommon L q) {t : List V} (ht : t ⊆ s) (hm : ∀ i∈L, (q i).InList t) :
    ∃ (j : I) (M B : F), Anchor L q (eraseLine x (value X f j) M B) ∧
      ∃ z∈t, eraseLine x (value X f j) M B z ≠ 0 := by
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ he
  let a := (q i).a
  let b := (q i).c
  have ha : a∈s := ht (hm i hi).1
  have hb : b∈s := ht (hm i hi).2.2.1
  have hne : a≠b := (hr i hi).1.2.1
  have hxe := hx _ ha _ hb hne
  apply Classical.byContradiction
  intro h
  have span (e : Quad V) (he' : e∈L) (z : V) (hz : (convert e).Uses z) : Span X a b z := by
    have h' := all_vertices (hr e he') hz
    have hz' : z∈t := by
      have h₁ := hm e he'
      unfold CapRoles101.Quad.InList at h₁
      unfold CapRoles101.Quad.Uses at h'
      grind
    apply recover hf ha hb (ht hz') hxe
    intro j
    obtain ⟨M,B,h₁,h₂⟩ := through (value X f j) hxe
    refine ⟨M,B,h₁,h₂,?_⟩
    apply Classical.byContradiction
    intro bad
    have hba : eraseLine x (value X f j) M B a=0 := by unfold eraseLine;grind
    have hbb : eraseLine x (value X f j) M B b=0 := by unfold eraseLine;grind
    exact h ⟨j,M,B,⟨i,hi,hba,hbb⟩,z,hz',by unfold eraseLine;grind⟩
  obtain ⟨z,hz⟩ := hn L hl he a b hne span
  exact hno ⟨z,fun e h => all_vertices (hr e h) (hz e h)⟩

theorem project (p : Data s X v h g) (hv : ResidueZero v)
    (hp : ∀ e ∈ E, proper e)
    (hm : ∀ e ∈ E, e.a∈s ∧ e.b∈s ∧ e.c∈s ∧ e.d∈s)
    (hl : Collinear X E) (hn : NoFlat X E) : Projectible s E v g := by
  intro z hz k _ L hL he q hf hgood
  have hi : ∃ a ∈ s, z≠a ∧ k≤g z a := by
    obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ he
    have ha := (hf.member i hi).1
    have hb := (hf.member i hi).2.1
    have ht := (hgood i hi).2
    by_cases h : z=(q i).a
    · have hne : z≠(q i).b := by rw [h];exact (hf.distinct i hi).1
      exact ⟨_,hb,hne,Or.resolve_left ht.2.1 hne⟩
    · exact ⟨_,ha,h,Or.resolve_left ht.1 h⟩
  obtain ⟨f,u,c,hf',hz',hs,hx⟩ := p.build_axis hv hz hi
  refine ⟨axis X f u c,hz',hs,?_,?_⟩
  · intro i hi
    obtain ⟨ha,hb,hc,hd⟩ := hf.member i hi
    left
    rw [show Int.ofNat k=(k:Int) by rfl,hx _ ha,hx _ hb,hx _ hc,hx _ hd]
    exact (hgood i hi).2
  · intro t ht r hr he' hno hmem
    obtain ⟨j,M,B,ha,hb⟩ := choose_axis_coord hf' hs hn (fun _ h => hL.subset (hr h)) he'
      (fun i h => (hgood i (hr h)).1) hno ht hmem
    refine ⟨_,ha,hb,?_⟩
    intro i hi
    have h' := hL.subset (hr hi)
    exact erased (on_line hf' hs j h' (hp i h') (hm i h') hl (hgood i (hr hi)).1) M B

variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

theorem support (hr : CapRank101.PositiveRoots R) (ha : Accumulates R)
    {B : Nat} (hB : 0<B) :
    ∃ m₀ : Nat, 1 ≤ m₀ ∧
    ∀ {V F I J : Type} [Field F] {s : List V} {E : List (Quad V)}
      {X : V → I → F} {P : List J} {v : J → Place F}
      {h : J → V → Int} {G : J → V → V → Nat} {H : Nat},
    Points s X P v h G H → m₀ ≤ s.length → s.Nodup → E.Nodup →
    (∀ e ∈ E, proper e) →
    (∀ e ∈ E, e.a ∈ s ∧ e.b ∈ s ∧ e.c ∈ s ∧ e.d ∈ s) →
    (∀ e ∈ E, ∀ f ∈ E, ∀ p ∈ edges e, p ∈ edges f → e=f) →
    Collinear X E → NoFlat X E → (∀ w∈P, ResidueZero (v w)) →
    ∀ w ∈ P, pop E (fun e => 0 < cost .complementary (G w) e) ≤ s.length^2 / B := by
  obtain ⟨m₀,h₀,ht⟩ := uniform_Q hr ha hB
  refine ⟨m₀,h₀,?_⟩
  intro V F I J _ s E X P v h G H p hsz hd he hp hm hu hl hn hv w hw
  exact ht hsz hd he hp hm hu (hv _ hw) (p.close _ hw)
    (project (data_of_points p w hw) (hv _ hw) hp hm hl hn)

end
end CapProject101

#print axioms CapProject101.project
#print axioms CapProject101.support

