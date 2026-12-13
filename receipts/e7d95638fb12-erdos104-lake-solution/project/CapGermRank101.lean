import CapProtectCycles101
import CapViewAD101
import CapLift101
import Mathlib.Order.Filter.FilterProduct
import Mathlib.Algebra.Field.Basic
import Mathlib.FieldTheory.IntermediateField.Basic

/- The necessary rank tests hold simultaneously on a large set of
indices. A coefficient vector in the germ field has representatives
on that same index set; no limit exchange of inequalities is used. -/
namespace CapGermRank101
open Filter CapProtect101 CapVal101
noncomputable section
variable {I V F K : Type} [Field F] [Field K]
   {U : Ultrafilter I} {s : List V} {C : List Nat} {P : Nat}


abbrev Product (U : Ultrafilter I) (F : Type) := Germ (U : Filter I) F

def Rep (φ : K →+* Product U F) (x : K) (f : I → F) : Prop := φ x=(f:Product U F)

variable {φ : K →+* Product U F} {x y : K} {f g : I → F}

theorem represents (φ : K →+* Product U F) (x : K) : ∃ f, Rep φ x f :=
  Germ.inductionOn (φ x) (p:=fun a => ∃ f : I → F, a=(f:Product U F))
    (fun f => ⟨f,rfl⟩)

theorem Rep.zero (φ : K →+* Product U F) : Rep φ 0 (fun _ => 0) :=
  (map_zero φ).trans (Germ.coe_zero (l:=(U : Filter I)) (M:=F)).symm

theorem Rep.one (φ : K →+* Product U F) : Rep φ 1 (fun _ => 1) :=
  (map_one φ).trans (Germ.coe_one (l:=(U : Filter I)) (M:=F)).symm

theorem Rep.add (hf : Rep φ x f) (hg : Rep φ y g) : Rep φ (x+y) (fun k => f k+g k) :=
  (map_add φ x y).trans ((congrArg₂ (· + ·) hf hg).trans (Germ.coe_add f g).symm)

theorem Rep.mul (hf : Rep φ x f) (hg : Rep φ y g) : Rep φ (x*y) (fun k => f k*g k) :=
  (map_mul φ x y).trans ((congrArg₂ (· * ·) hf hg).trans (Germ.coe_mul f g).symm)

theorem Rep.eq_zero (h : Rep φ x f) (hx : x=0) :
    ∀ᶠ l in (U : Filter I), f l=0 := by
  subst x
  exact Germ.coe_eq.mp (h.symm.trans (Rep.zero φ))

theorem Rep.ne_zero (h : Rep φ x f) (hx : x≠0) :
    ∀ᶠ l in (U : Filter I), f l≠0 := by
  apply Ultrafilter.eventually_not.mpr
  intro hf
  have he : (f : Product U F)=((fun _ : I => (0:F)) : Product U F) := Germ.coe_eq.mpr hf
  exact hx (φ.injective (h.trans (he.trans (Rep.zero φ).symm)))

theorem Rep.sum {A : ℕ → K} {B : I → ℕ → F} (C : List ℕ)
    (h : ∀ j, Rep φ (A j) (fun k => B k j)) :
    Rep φ (fs C A) (fun k => fs C (B k)) := by
  induction C with
  | nil => exact zero φ
  | cons j C ih =>
    simp only [fs_cons]
    exact (h j).add ih

theorem Rep.monomial {A : XYZ → K} {B : I → XYZ → F} (C : List XYZ)
    (h : ∀ j, Rep φ (A j) (fun k => B k j)) :
    Rep φ (word A C) (fun k => word (B k) C) := by
  unfold word
  induction C with
  | nil => exact one φ
  | cons j C ih =>
    simp only [List.map_cons,List.prod_cons]
    exact (h j).mul ih


theorem all_list (l : List V) (p : V → I → Prop)
    (h : ∀ a∈l, ∀ᶠ i in (U : Filter I), p a i) :
    ∀ᶠ i in (U : Filter I), ∀ a∈l, p a i := by
  induction l with
  | nil => exact Eventually.of_forall (by simp)
  | cons a l ih =>
    have ht := ih (fun _ hh => h _ (List.mem_cons_of_mem _ hh))
    apply ((h a List.mem_cons_self).and ht).mono
    intro i hi b hb
    rcases List.mem_cons.mp hb with rfl|hb
    · exact hi.1
    exact hi.2 _ hb

theorem all_sub (l : List V) (p : List V → I → Prop)
    (h : ∀ t, t.Sublist l → ∀ᶠ i in (U : Filter I), p t i) :
    ∀ᶠ i in (U : Filter I), ∀ t, t.Sublist l → p t i := by
  induction l generalizing p with
  | nil =>
    apply (h [] (List.Sublist.refl _)).mono
    intro i hi t ht
    rwa [List.sublist_nil.mp ht]
  | cons a l ih =>
    have h₁ := ih p (fun _ ht => h _ (ht.cons _))
    have h₂ := ih (fun t => p (a::t)) (fun _ ht => h _ (ht.cons_cons _))
    apply (h₁.and h₂).mono
    intro i hi t ht
    rcases List.sublist_cons_iff.mp ht with he|⟨r,rfl,hr⟩
    · exact hi.1 _ he
    exact hi.2 _ hr

theorem rank (φ : K →+* Product U F) {A : V → ℕ → K} {B : I → V → ℕ → F}
    (rep : ∀ a∈s, ∀ j, Rep φ (A a j) (fun k => B k a j)) (C : List ℕ) :
    ∀ᶠ k in (U : Filter I), Full C (B k) s → Full C A s := by
  by_cases h : Full C A s
  · exact Eventually.of_forall (fun _ _ => h)
  obtain ⟨c,⟨j,hj,hc⟩,he⟩ := nonfull h
  let coeff := fun j => Classical.choose (represents φ (c j))
  have hcoeff (j) : Rep φ (c j) (coeff j) := Classical.choose_spec (represents φ (c j))
  have eqs (a) (ha : a∈s) :
      ∀ᶠ k in (U : Filter I), line C (B k) (fun j => coeff j k) a=0 := by
    have hom : Rep φ (line C A c a) (fun k => line C (B k) (fun j => coeff j k) a) :=
      Rep.sum C (fun j => (rep _ ha j).mul (hcoeff j))
    exact hom.eq_zero (he _ ha)
  have ht := all_list (U:=U) s (fun a k => line C (B k) (fun j => coeff j k) a=0) eqs
  apply (((hcoeff j).ne_zero hc).and ht).mono
  intro k hk hfull
  exact False.elim (hk.1 (hfull _ hk.2 j hj))


theorem keeps (φ : K →+* Product U F) {X : V → XYZ → K} {Y : I → V → XYZ → F}
    (rep : ∀ a∈s, ∀ j, Rep φ (X a j) (fun k => Y k a j)) (P : ℕ) :
    ∀ᶠ l in (U : Filter I), Keeps P s (Y l) X := by
  let H := fun n t l => Full (plane n).cols (ver (Y l) n) t → Full (plane n).cols (ver X n) t
  have ht (n) : ∀ᶠ l in (U : Filter I), ∀ t, t.Sublist s → H n t l := by
    apply all_sub
    intro t sub
    apply rank φ (A:=ver X n) (B:=fun l => ver (Y l) n)
    intro a ha j
    exact Rep.monomial (A:=X a) (B:=fun k => Y k a) _ (rep a (sub.subset ha))
  have h := all_list (U:=U) (List.range (P+1))
    (fun n l => ∀ t, t.Sublist s → H n t l) (fun n _ => ht n)
  exact h.mono (fun _ hl n hn => hl n (List.mem_range.mpr (Nat.lt_succ_of_le hn)))

open CapViewAD101 (point)

theorem point_keeps (φ : K →+* Product U F) {x y : V → K} {u w : V → I → F}
    (hx : ∀ a∈s, φ (x a)=(u a : Product U F)) (hy : ∀ a∈s, φ (y a)=(w a : Product U F))
    (P : ℕ) :
    ∀ᶠ l in (U : Filter I),
      Keeps P s (point (fun a => u a l) (fun a => w a l)) (point x y) := by
  apply keeps φ
  intro a ha j
  unfold point
  by_cases h₁ : j=0
  · simp only [if_pos h₁]; exact hx a ha
  by_cases h₂ : j=1
  · simp only [if_neg h₁,if_pos h₂]; exact hy a ha
  simp only [if_neg h₁,if_neg h₂]
  exact Rep.one φ


open CapLift101 CapRef101 CapBits101 CapCanvas101 CapSquare101

theorem atlas_keeps {A B : Type} {F : Series A B ℝ} {tests : ℕ → Tests B} {ν : Code}
    (T : Atlas F tests ν) (L : IntermediateField ℚ G) {s : List Ref} {X Y : Ref → L}
    (hx : ∀ a∈s, (X a : G)=T.X a) (hy : ∀ a∈s, (Y a : G)=T.Y a) (P : ℕ) :
    ∀ᶠ l in (CapLift101.U : Filter Key),
      Keeps P s (point (fun a => T.rawX a l) (fun a => T.rawY a l)) (point X Y) :=
  point_keeps (U:=CapLift101.U) L.val.toRingHom (u:=T.rawX) (w:=T.rawY) hx hy P

end
end CapGermRank101
#print axioms CapGermRank101.rank
#print axioms CapGermRank101.keeps
#print axioms CapGermRank101.point_keeps
#print axioms CapGermRank101.atlas_keeps
