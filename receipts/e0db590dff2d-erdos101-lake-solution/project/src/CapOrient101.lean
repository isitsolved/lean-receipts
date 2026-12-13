import CapHalves101

/-!
# Coherent signs and hereditary splits on valued charts

The four binary choices are made once before descending to any subfamilies.
A color-coherent rich subfamily has no common point, so it suffices to
exclude flatness precisely on those subfamilies with no common point.
-/

namespace CapOrient101
open Lean.Grind CapChart101 CapLabels101 CapBinary101 CapRoles101 CapVal101
  CapResidue101 CapBall101 CapSlope101 CapHalves101
noncomputable section
open Classical
set_option maxHeartbeats 800000
variable {F V I : Type} [Field F] {v : Place F} {k : Int} {x : V → F}
  {s : List V} {L : List I} {q : I → Four V} {role : V → Role}


theorem parts (L : List I) (T : I → Prop) :
    (choose L T).length + (choose L (fun i => ¬T i)).length=L.length := by
  induction L with
  | nil => simp [CapBinary101.choose]
  | cons i L ih =>
    unfold CapBinary101.choose at *
    by_cases h : T i
    · simp [h] at *
      omega
    · simp [h] at *
      omega

theorem orient_bit (L : List I) (P : F → Prop) (f : I → F)
    (ho : ∀ i ∈ L, P (f i) ∨ P (-f i)) :
    ∃ r : List I, r.Sublist L ∧ L.length ≤ 2*r.length ∧
      ∃ d : Bool, ∀ i ∈ r, P (signed d (f i)) := by
  have hh := parts L (fun i => P (f i))
  by_cases h : L.length ≤ 2*(choose L (fun i => P (f i))).length
  · refine ⟨_,sub_choose L (fun i => P (f i)),h,true,?_⟩
    intro i hi
    exact ((mem_choose _ _).mp hi).2
  · refine ⟨_,sub_choose L (fun i => ¬P (f i)),by omega,false,?_⟩
    intro i hi
    obtain ⟨hm,hp⟩ := (mem_choose _ _).mp hi
    exact (ho i hm).resolve_left hp

def way (role : V → Role) (a b : Bool) (z : V) :=
  match role z with
  | Role.A | Role.B => a
  | Role.C | Role.D => b

def Separates (s : List V) (x : V → F) :=
  ∀ a ∈ s, ∀ b ∈ s, a ≠ b → x a ≠ x b

theorem inv_separates (hn : ∀ z ∈ s, x z≠0) (hx : Separates s x) :
    Separates s (invx x) := by
  intro a ha b hb he
  have h₁ : invx x a*x a=1 := inv_product (hn _ ha)
  have h₂ : invx x b*x b=1 := inv_product (hn _ hb)
  have := hx a ha b hb he
  grind

theorem orient (hv : ResidueZero v) (ht : Family s L q)
    (hr : ∀ i ∈ L, (q i).Aligned role) (hx : Separates s x) :
    ∃ r : List I, r.Sublist L ∧ L.length ≤ 4*r.length ∧
      ∃ (P : F → Prop) (d : V → Bool), Cone v P ∧ ∀ i ∈ r, SignData P d x (q i) := by
  obtain ⟨P,hp,hsg⟩ := cone_rank hv s x
  have sign {a b : V} (ha : a ∈ s) (hb : b ∈ s) (hn : a≠b) :
      P (x b-x a) ∨ P (-(x b-x a)) := by
    rw [show -(x b-x a)=x a-x b by grind]
    exact hsg _ ha _ hb (hx _ ha _ hb hn)
  obtain ⟨r₁,h₁,sz₁,b₁,hb₁⟩ := orient_bit L P (fun i => x (q i).b-x (q i).a)
    (fun i hi => sign (ht.member i hi).1 (ht.member i hi).2.1 (ht.distinct i hi).1)
  have ht' := ht.sub h₁
  obtain ⟨r₂,h₂,sz₂,b₂,hb₂⟩ := orient_bit r₁ P (fun i => x (q i).d-x (q i).c)
    (fun i hi => sign (ht'.member i hi).2.2.1 (ht'.member i hi).2.2.2
      (ht'.distinct i hi).2.2.2.2.2)
  refine ⟨r₂,h₂.trans h₁,by omega,P,way role b₁ b₂,hp,?_⟩
  intro i hi
  obtain ⟨ha,hb,hc,hd⟩ := hr i (h₁.subset (h₂.subset hi))
  unfold SignData Oriented way
  rw [ha,hb,hc,hd]
  exact ⟨⟨rfl,hb₁ i (h₂.subset hi)⟩,⟨rfl,hb₂ i hi⟩⟩

def NoCommon (L : List I) (q : I → Four V) :=
  ¬∃ z, ∀ i ∈ L, (q i).Uses z

theorem rich_noCommon (hr : ∀ i ∈ L, (q i).Aligned role) (h : Rich L q) :
    NoCommon L q := by
  rintro ⟨z,hz⟩
  have bound (i : I) (hi : i ∈ L) : (q i).Uses z ∧ role (q i).a=.A ∧
      role (q i).b=.B ∧ role (q i).c=.C ∧ role (q i).d=.D := ⟨hz i hi,hr i hi⟩
  unfold Quad.Uses at bound
  obtain ⟨ha,hb,hc,hd⟩ := h
  cases he : role z with
  | A =>
    obtain ⟨i,h₁,j,h₂,hn⟩ := ha
    have := bound i h₁
    have := bound j h₂
    grind
  | B =>
    obtain ⟨i,h₁,j,h₂,hn⟩ := hb
    have := bound i h₁
    have := bound j h₂
    grind
  | C =>
    obtain ⟨i,h₁,j,h₂,hn⟩ := hc
    have := bound i h₁
    have := bound j h₂
    grind
  | D =>
    obtain ⟨i,h₁,j,h₂,hn⟩ := hd
    have := bound i h₁
    have := bound j h₂
    grind

structure Witness (v : Place F) (k : Int) (s : List V) (L : List I)
    (q : I → Four V) (x : V → F) : Prop where
  nz : ∀ z ∈ s, x z≠0
  sep : Separates s x
  cross : ∀ i ∈ L, Crosses v k x (q i)
  nonflat : ∀ t : List V, t ⊆ s → ∀ r : List I, r ⊆ L → r ≠ [] →
    NoCommon r q → (∀ i ∈ r, (q i).InList t) →
    ∃ y : V → F, Anchor r q y ∧ (∃ p ∈ t, y p≠0) ∧ ∀ i ∈ r, Line x y (q i)

variable (R : Type) [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

theorem thinning (hv : ResidueZero v) (ht : Family s L q) (hw : Witness v k s L q x) :
    ∃ (role : V → Role) (r : List I), r.Sublist L ∧ L.length ≤ 4096*r.length ∧
      (∀ i ∈ r, (q i).Aligned role) ∧ Hereditary R s r q role := by
  obtain ⟨role,u,h₀,sz₀,hu⟩ := coherent_roles s L q ht.member ht.distinct
  obtain ⟨b,h₁,sz₁,P,d,hp,hb⟩ := orient hv (ht.sub h₀) hu hw.sep
  have hb' : ∀ i ∈ b, (q i).Aligned role := fun i h => hu i (h₁.subset h)
  obtain ⟨r,h₂,sz₂,Q,g,hq,hr⟩ := orient hv ((ht.sub h₀).sub h₁) hb'
    (inv_separates hw.nz hw.sep)
  have hsub := h₂.trans (h₁.trans h₀)
  have halign : ∀ i ∈ r, (q i).Aligned role := fun i h => hb' i (h₂.subset h)
  refine ⟨role,r,hsub,by omega,halign,?_⟩
  intro t hts _ _ l hlr hl hrich hm _
  have hall : ∀ i ∈ l, (q i).Aligned role := fun i h => halign i (hlr h)
  have hs : l ⊆ L := fun _ h => hsub.subset (hlr h)
  obtain ⟨y,ha,hy,he⟩ := hw.nonflat t hts l hs hl (rich_noCommon hall hrich) hm
  rcases labels (fun _ h => hw.nz _ (hts h)) hm
    (fun i h => hw.cross i (hs h)) he ha hy with ⟨l',k',h⟩|⟨l',k',h⟩
  · exact ⟨_,h.split hp hm (fun i hi => hb i (h₂.subset (hlr hi))) hall⟩
  · exact ⟨_,h.split hq hm (fun i hi => hr i (hlr hi)) hall⟩

end
end CapOrient101

#print axioms CapOrient101.orient
#print axioms CapOrient101.thinning

