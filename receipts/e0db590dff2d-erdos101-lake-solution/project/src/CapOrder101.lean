import CapTangent101

/-!
# Monotone extension only on ordered tent products

The fixed-model contraction is stated for arbitrary test coordinates.
A positive limiting functional on Lipschitz tests need not be defined
or monotone elsewhere. Extend by the supremum of Lipschitz minorants
on bounded tests. Linearity of the extension is never asserted.
-/
namespace CapOrder101
open Lean.Grind CapChart101 CapRank101 CapBinary101 CapWide101 CapProjection101
  CapShift101 CapSupport101 CapSlide101 CapContract101 CapJet101
  CapHats101 CapPhysical101 CapApproach101 CapIdent101

variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
  {x y z r s d B K C E : R} {μ Z : State R} {f g : Fn R}

def Complete (R : Type) [LE R] :=
  ∀ P : R → Prop, (∃ x, P x) → (∃ y, ∀ x, P x → x ≤ y) →
    ∃ s, (∀ x, P x → x ≤ s) ∧ ∀ y, (∀ x, P x → x ≤ y) → s ≤ y

def Sup (P : R → Prop) (s : R) :=
  (∀ x, P x → x ≤ s) ∧ ∀ y, (∀ x, P x → x ≤ y) → s ≤ y

noncomputable def top (P : R → Prop) := by
  classical
  exact if h : ∃ s, Sup P s then Classical.choose h else (0:R)

omit [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem is_top (hc : Complete R) {P : R → Prop}
    (h₁ : ∃ x, P x) (h₂ : ∃ y, ∀ x, P x → x ≤ y) :
    Sup P (top P) := by
  have hh : ∃ s, Sup P s := hc P h₁ h₂
  unfold top
  rw [dif_pos hh]
  exact Classical.choose_spec hh

def below (Z : State R) (f : R×R → R) (x : R) :=
  ∃ C g, Lip C g ∧ (∀ a b, g a b ≤ f (a,b)) ∧ Z g=x

noncomputable def extension (Z : State R) (f : R×R → R) :=
  top (below Z f)

theorem extends_lip (hc : Complete R) (hz : CapPropagation101.Positive Z)
    (hf : Lip C f) : extension Z (fun z => f z.1 z.2)=Z f := by
  let F : R×R → R := fun z => f z.1 z.2
  have h₁ : below Z F (Z f) := ⟨_,_,hf,fun _ _ => by unfold F; grind,rfl⟩
  have h₂ : ∀ x, below Z F x → x ≤ Z f := by
    intro x hx
    obtain ⟨_,_,hg,hle,rfl⟩ := hx
    exact hz hg hf hle
  have hh : Sup (below Z F) (extension Z F) := is_top hc ⟨_,h₁⟩ ⟨_,h₂⟩
  have := hh.1 _ h₁
  have := hh.2 _ h₂
  change extension Z F=Z f
  grind

theorem hit_bound {U V : R×R → R} {a s h : R} (z : R×R) :
    0 ≤ hit U V a s h z ∧ hit U V a s h z ≤ h*h := by
  by_cases hn : 0 ≤ h
  · have h₁ := tent_bounds hn a (U z)
    have h₂ := tent_bounds hn s (V z)
    exact ⟨OrderedRing.mul_nonneg h₁.1 h₂.1,mul_le h₁.1 h₂.1 h₁.2 h₂.2⟩
  have hz : tent a h (U z)=0 := by
    apply Classical.byContradiction
    intro hp
    have := tent_mem hp
    unfold Box at *
    grind
  rw [hit,hz]
  have := sq_nonneg h
  grind

theorem extension_sup (hc : Complete R) (hz : CapPropagation101.Positive Z)
    (U V : R×R → R) (a s h : R) :
    Sup (below Z (hit U V a s h)) (extension Z (hit U V a s h)) := by
  apply is_top hc
  · exact ⟨_,_,_,CapBoxArea101.lip_const 0,fun x y => (hit_bound (x,y)).1,rfl⟩
  · refine ⟨Z (fun _ _ => h*h),?_⟩
    intro x hx
    obtain ⟨_,g,hg,hle,rfl⟩ := hx
    apply hz hg (CapBoxArea101.lip_const _)
    intro x y
    exact Std.IsPreorder.le_trans _ _ _ (hle x y) (hit_bound _).2

theorem increasing (hc : Complete R) (hz : CapPropagation101.Positive Z) :
    Increasing (extension Z) := by
  intro U V W a s h b k hle
  apply (extension_sup hc hz U V a s h).2
  intro x hx
  obtain ⟨C,g,hg,hf,he⟩ := hx
  apply (extension_sup hc hz W V b s k).1
  exact ⟨C,g,hg,fun x y => Std.IsPreorder.le_trans _ _ _ (hf x y) (hle _),he⟩

theorem zero (hz : Algebra Z) : Z (fun _ _ => 0)=0 := by
  have := hz.scale (CapBoxArea101.lip_const 1) 0
  simpa only [Semiring.zero_mul] using this

theorem positive (hz : Algebra Z) (hp : CapPropagation101.Positive Z)
    (hf : Lip C f) (h : ∀ x y, 0 ≤ f x y) : 0 ≤ Z f := by
  have := hp (CapBoxArea101.lip_const 0) hf h
  rw [zero hz] at this
  exact this

theorem difference (hz : Algebra Z) (hp : CapPropagation101.Positive Z)
    (hf : Lip C f) (hg : Lip E g) (h : ∀ x y, Box B (f x y-g x y)) :
    Box (B*Z (fun _ _ => 1)) (Z f-Z g) := by
  have hb := (CapBoxArea101.lip_const 1).scale B
  have h₁ := hp hf (hg.add hb) (fun x y => by have := (h x y).2; grind)
  have h₂ := hp hg (hf.add hb) (fun x y => by have := (h x y).1; grind)
  rw [hz.add hg hb,hz.scale (CapBoxArea101.lip_const 1)] at h₁
  rw [hz.add hf hb,hz.scale (CapBoxArea101.lip_const 1)] at h₂
  unfold Box
  grind

variable {X Y : Fn R} {a b w h : R}

def points (X : Fn R) (z : R×R) := X z.1 z.2

theorem projected (hc : Complete R) (hz : CapPropagation101.Positive Z)
    (hx : Lip C X) (hy : Lip E Y) (a s h : R) :
    extension Z (hit (points X) (points Y) a s h)=
    Z (fun x y => xy a h s h (X x y) (Y x y)) := by
  obtain ⟨_,hf⟩ := all_xy a h s h
  exact extends_lip hc hz (chain hx hy hf)

theorem nearby {ρ u v : R} (ht : 0 < ρ) (hh : ρ ≤ h) (hc : C*ρ ≤ h-ρ)
    (hx : Lip C X) (hx' : Box ρ (u-a)) (hy' : Box ρ (v-b)) :
    ρ ≤ tent (X a b) h (X u v) := by
  have := hx.2 u v a b ρ hx' hy'
  apply tent_high <;> unfold Box at * <;> grind

theorem support_hit (hc : Complete R) (hz : CapPropagation101.Positive Z)
    (hx : Lip C X) (hy : Lip C Y)
    (hp : CapPropagation101.Spot Z (a,b)) (hh : 0 < h) :
    0 < extension Z (hit (points X) (points Y) (X a b) (Y a b) h) := by
  obtain ⟨ρ,hρ,hρ',hρ''⟩ := arbitrarily_small hh 1 (by grind) (C+1)
  have h₁ : C*ρ ≤ h-ρ := by grind
  have h₂ := lip_xy (by grind : 0 ≤ ρ) (by grind : 0 ≤ ρ) a b
  have h₃ := lip_xy (by grind : 0 ≤ h) (by grind : 0 ≤ h) (X a b) (Y a b)
  have h₄ (u v : R) : xy a ρ b ρ u v ≤ xy (X a b) h (Y a b) h (X u v) (Y u v) := by
    have h₅ := tent_bounds (by grind : 0 ≤ ρ) a u
    have h₆ := tent_bounds (by grind : 0 ≤ ρ) b v
    have h₇ := OrderedRing.mul_nonneg (tent_bounds (by grind : 0 ≤ h) (X a b) (X u v)).1
      (tent_bounds (by grind : 0 ≤ h) (Y a b) (Y u v)).1
    unfold xy
    by_cases ha : tent a ρ u=0
    · rw [ha]; grind
    by_cases hb : tent b ρ v=0
    · rw [hb]; grind
    have h₈ := nearby hρ hρ' h₁ hx (tent_mem ha) (tent_mem hb)
    have h₉ := nearby hρ hρ' h₁ hy (tent_mem ha) (tent_mem hb)
    exact mul_le h₅.1 h₆.1 (by grind) (by grind)
  rw [projected hc hz hx hy]
  have := hz h₂ (chain hx hy h₃) h₄
  have hp' : 0 < Z (xy a ρ b ρ) := hp _ hρ
  grind


end CapOrder101

#print axioms CapOrder101.is_top
#print axioms CapOrder101.extends_lip
#print axioms CapOrder101.increasing
#print axioms CapOrder101.difference
#print axioms CapOrder101.projected
#print axioms CapOrder101.support_hit
