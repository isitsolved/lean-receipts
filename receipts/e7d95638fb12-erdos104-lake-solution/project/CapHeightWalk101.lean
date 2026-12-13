import CapDensePlace101
/-!
# Large-place normalization and gains on walks

Every pair separated after one common linear transformation has wedge
order exactly the sum of the transformed heights. The orders of the gains
then telescope on arbitrary walks, with no restriction on the number or
repetition of vertices.
-/
namespace CapLattice101
open CapVal101 Matrix CapAD101 Filter
noncomputable section
open Classical
variable {F ι α:Type} [Field F] [Fintype ι] {v:Place F}
  {x y z:ι→F} {i j:ι} {r s t:F} {a b c:α} {X:α→ι→F}
  {G J E:List (Quad α)} {e:Quad α} {U:Matrix ι ι F}

theorem minor_lower (v:Place F) (x y:ι→F) (i j:ι) :
    At v (x i*y j-x j*y i) (height v x+height v y) :=
  ((height_at v x i).mul (height_at v y j)).sub ((height_at v x j).mul (height_at v y i))

theorem Separated.exact (h:Separated v x y) :
    ∃i j,x i*y j-x j*y i≠0 ∧ v.ord (x i*y j-x j*y i)=height v x+height v y := by
  by_contra! h'
  apply h
  intro i j
  by_cases hz:x i*y j-x j*y i=0
  · exact .inl hz
  have hlo := (minor_lower v x y i j).resolve_left hz
  have hne := h' i j hz
  exact .inr (by omega)

omit [Fintype ι] in
theorem transported_minor (he:z=r • x+s • y) (i j:ι) :
    z i*y j-z j*y i = r*(x i*y j-x j*y i) := by
  rw [he]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem order_gain (hxy:Separated v x y) (hzy:Separated v z y) (he:z=r • x+s • y) :
    r≠0 ∧ v.ord r+height v x=height v z := by
  obtain ⟨i,j,h₁,h₂⟩ := hxy.exact
  obtain ⟨u,w,h₃,h₄⟩ := hzy.exact
  rw [transported_minor he] at h₃ h₄
  have hn : r≠0 := left_ne_zero_of_mul h₃
  have hm : x u*y w-x w*y u≠0 := right_ne_zero_of_mul h₃
  rw [v.prod _ _ hn hm] at h₄
  have hh := minor_lower v z y i j
  rw [transported_minor he] at hh
  have hlow := hh.resolve_left (mul_ne_zero hn h₁)
  rw [v.prod _ _ hn h₁] at hlow
  have hupp := (minor_lower v x y u w).resolve_left hm
  exact ⟨hn,by omega⟩

theorem arc_balance (hs:SplitEdges v (act U X) G)
    (he:e∈G) (ha:CapVal101.inner e a c) (hb:CapVal101.inner e b c)
    (hr:∀i,X b i=r*X a i+s*X c i) :
    r≠0 ∧ v.ord r+height v (act U X a)=height v (act U X b) := by
  have hrel : X b=r • X a+s • X c := funext hr
  apply order_gain (s:=s) (hs e he _ _ ha) (hs e he _ _ hb)
  rw [act,hrel,mulVec_add,mulVec_smul,mulVec_smul]
  rfl

theorem walk_balance (hs:SplitEdges v (act U X) G) (h:Walk X G a b t J) :
    t≠0 ∧ v.ord t+height v (act U X a)=height v (act U X b) := by
  induction h with
  | nil => simp [v.one]
  | @cons a b c d r s z e t he ha hb hr _ ih =>
    obtain ⟨hn,ht⟩ := arc_balance hs he ha hb hr
    refine ⟨mul_ne_zero hn ih.1,?_⟩
    rw [v.prod _ _ hn ih.1]
    have hh := ih.2
    omega

variable {P:ℕ→Place F→Prop} {p₁ l:ℕ}

theorem LargePlaces.mono [DecidableEq ι] (h:LargePlaces P p₁ X G)
    (hE:E⊆G) : LargePlaces P p₁ X E := by
  intro l hl v hv
  obtain ⟨U,hd,hs⟩ := h l hl v hv
  exact ⟨U,hd,fun e he => hs e (hE he)⟩

/-- Telescoping at a fixed eligible place gives a unit for every closed
walk, without any independence assumption on the marks used by the walk. -/
theorem LargePlaces.cycles [DecidableEq ι] (h:LargePlaces P p₁ X G)
    (hl:p₁≤l) (hv:P l v) (hw:Walk X G a a t J) :
    t≠0 ∧ v.ord t=0 := by
  obtain ⟨U,_,hs⟩ := h l hl v hv
  obtain ⟨hn,ht⟩ := walk_balance hs hw
  exact ⟨hn,by omega⟩

/-- Any two walks from the same start to the same end have gains of
equal order. In particular gauge correction along chosen paths is valid
even when the corrected walk overlaps either of the chosen paths. -/
theorem LargePlaces.compare [DecidableEq ι] (h:LargePlaces P p₁ X G)
    (hl:p₁≤l) (hv:P l v) (ht:Walk X G a b t J) (hs:Walk X G a b s E) :
    t≠0 ∧ s≠0 ∧ v.ord t=v.ord s := by
  obtain ⟨U,_,sep⟩ := h l hl v hv
  obtain ⟨hn,hh⟩ := walk_balance sep ht
  obtain ⟨hn',hh'⟩ := walk_balance sep hs
  exact ⟨hn,hn',by omega⟩

end
end CapLattice101

