import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Tactic.Linarith

/-! §7 of Finiteness-Trinomials. The universal group of a support,
its autocorrelation and its compressed presentation. -/
noncomputable section
namespace Trinomial.LabelSupport
open Finset

variable {I J G H : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [AddCommGroup G] [AddCommGroup H]

/-- The map with the indicated columns. -/
def columns (e : I → H) : (I → ℤ) →ₗ[ℤ] H :=
  ∑ i : I, (LinearMap.proj i : (I → ℤ) →ₗ[ℤ] ℤ).smulRight (e i)

omit [DecidableEq I] in
lemma columns_apply (e : I → H) (v : I → ℤ) : columns e v = ∑ i, v i • e i := by
  simp [columns, LinearMap.sum_apply]

@[simp] lemma columns_one (e : I → H) (i : I) :
    columns e (Pi.single i 1) = e i := by
  rw [columns_apply]
  simp [Pi.single_apply,ite_smul]

lemma unit_expansion (v : I → ℤ) : v = ∑ i, v i • (Pi.single i (1:ℤ) : I → ℤ) := by
  ext i
  simp [sum_apply, Pi.single_apply]

def dissociated (e : I → H) (S : Finset I) : Prop :=
  ∀ f : I → ℤ, (∀ i ∈ S, -1 ≤ f i ∧ f i ≤ 1) →
    (∑ i ∈ S, f i • e i) = 0 → ∀ i ∈ S, f i = 0

structure Coordinates (e : I → H) (S : Finset I) (v : I → S → ℤ) : Prop where
  bounded : ∀ i j, -1 ≤ v i j ∧ v i j ≤ 1
  unit : ∀ j : S, v j.val = Pi.single j 1
  represents : ∀ i, columns (fun j : S => e j.val) (v i) = e i

theorem maximal_coordinates (e : I → H) :
    ∃ S : Finset I, dissociated e S ∧ (∀ T, dissociated e T → T.card ≤ S.card) ∧
      ∃ v, Coordinates e S v := by
  classical
  let F := univ.powerset.filter (dissociated e)
  have hF (T : Finset I) : T ∈ F ↔ dissociated e T := by simp [F]
  have hne : F.Nonempty := ⟨∅, (hF _).mpr (by simp [dissociated])⟩
  obtain ⟨S,hS,hm⟩ := exists_max_image F card hne
  have hd := (hF S).mp hS
  have hmax : ∀ T, dissociated e T → T.card ≤ S.card := fun T ht => hm T ((hF T).mpr ht)
  refine ⟨S,hd,hmax,?_⟩
  have hv (i : I) : ∃ v : S → ℤ, (∀ j, -1 ≤ v j ∧ v j ≤ 1) ∧
      (∀ hi : i ∈ S, v = Pi.single ⟨i,hi⟩ 1) ∧
      columns (fun j : S => e j.val) v = e i := by
    by_cases hi : i ∈ S
    · refine ⟨Pi.single ⟨i,hi⟩ 1, ?_, fun _ => rfl, columns_one _ _⟩
      intro j
      simp only [Pi.single_apply]
      split <;> decide
    have hfail : ¬ dissociated e (insert i S) := by
      intro h
      have := hmax _ h
      rw [card_insert_of_notMem hi] at this
      omega
    unfold dissociated at hfail
    push Not at hfail
    obtain ⟨f,hb,hz,y,hy,hny⟩ := hfail
    rw [sum_insert hi] at hz
    have hb' (j : S) := hb j.val (mem_insert_of_mem j.property)
    have hn : f i ≠ 0 := by
      intro h0
      rw [h0,zero_smul,zero_add] at hz
      rcases mem_insert.mp hy with rfl|hy
      · exact hny h0
      · exact hny (hd f (fun j hj => hb j (mem_insert_of_mem hj)) hz y hy)
    rw [sum_subtype S (p:=fun j => j ∈ S) (fun _ => Iff.rfl)] at hz
    have := hb i (mem_insert_self _ _)
    rcases (show f i = -1 ∨ f i = 1 by omega) with h|h
    · refine ⟨fun j => f j.val, hb', fun h' => (hi h').elim,?_⟩
      rw [h,neg_one_smul] at hz
      rw [columns_apply]
      exact neg_add_eq_zero.mp hz |>.symm
    · refine ⟨fun j => -f j.val, fun j => by have := hb' j; dsimp; omega,
        fun h' => (hi h').elim,?_⟩
      rw [h,one_smul] at hz
      rw [columns_apply]
      simp only [neg_smul,sum_neg_distrib]
      exact (eq_neg_of_add_eq_zero_left hz).symm
  choose v h1 h2 h3 using hv
  exact ⟨v, h1, fun j => h2 j.val j.property, h3⟩

omit [Fintype I] in
theorem row_bound {e : I → H} {S : Finset I} {v : I → S → ℤ}
    (hv : Coordinates e S v) (a b c d : I) :
    (∑ j : S, (v a j - v b j - v c j + v d j)^2) ≤ 16*(S.card:ℤ) := by
  have h (j : S) : (v a j - v b j - v c j + v d j)^2 ≤ (16:ℤ) := by
    have ha := hv.bounded a j
    have hb := hv.bounded b j
    have hc := hv.bounded c j
    have hd := hv.bounded d j
    have hl : -4 ≤ v a j - v b j - v c j + v d j := by omega
    have hr : v a j - v b j - v c j + v d j ≤ 4 := by omega
    nlinarith
  simpa [mul_comm] using sum_le_sum (s:=univ) (fun j _ => h j)


/-- The rows of the presentation associated to labels g and coordinates v. -/
def rows (g : I → G) (v : I → J → ℤ) : Submodule ℤ (J → ℤ) :=
  Submodule.span ℤ {x | ∃ a b c d, g a - g b = g c - g d ∧
    x = v a - v b - (v c - v d)}

abbrev Presented (g : I → G) (v : I → J → ℤ) := (J → ℤ) ⧸ rows g v

def basisVec (i : I) : I → ℤ := Pi.single i 1

abbrev Universal (g : I → G) := Presented g basisVec
def generator (g : I → G) (i : I) : Universal g := (rows g basisVec).mkQ (basisVec i)

def Respects (g : I → G) (e : I → H) := ∀ a b c d, g a - g b = g c - g d →
  e a - e b = e c - e d

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem rows_respect (g : I → G) (v : I → J → ℤ) :
    Respects g (fun i => (rows g v).mkQ (v i)) := by
  intro a b c d h
  have hx : v a - v b - (v c - v d) ∈ rows g v := Submodule.subset_span ⟨a,b,c,d,h,rfl⟩
  have hz : (rows g v).mkQ (v a - v b - (v c - v d)) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr hx
  rw [map_sub,map_sub,map_sub] at hz
  exact sub_eq_zero.mp hz

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem rows_killed {g : I → G} {v : I → J → ℤ}
    (L : (J → ℤ) →ₗ[ℤ] H) (h : Respects g (fun i => L (v i))) :
    rows g v ≤ LinearMap.ker L := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a,b,c,d,hab,rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub,map_sub,map_sub,sub_eq_zero]
  exact h a b c d hab

def descend {g : I → G} {e : I → H} (h : Respects g e) : Universal g →ₗ[ℤ] H :=
  (rows g basisVec).liftQ (columns e) (rows_killed _ (by simpa [basisVec] using h))

@[simp] lemma descend_generator {g : I → G} {e : I → H} (h : Respects g e) (i : I) :
    descend h (generator g i) = e i := by
  rw [descend,generator,Submodule.mkQ_apply,Submodule.liftQ_apply]
  exact columns_one e i

theorem difference_iff (g : I → G) (a b c d : I) :
    generator g a - generator g b = generator g c - generator g d ↔ g a - g b = g c - g d := by
  constructor
  · intro h
    have hf : Respects g g := fun _ _ _ _ r => r
    simpa only [map_sub,descend_generator] using congrArg (descend hf) h
  · exact rows_respect g basisVec a b c d

theorem degree_map (g : I → G) :
    ∃ D : Universal g →ₗ[ℤ] ℤ, ∀ i, D (generator g i) = 1 := by
  have h : Respects g (fun _ => (1:ℤ)) := fun _ _ _ _ _ => rfl
  exact ⟨descend h,descend_generator h⟩

theorem generator_inj {g : I → G} (hg : Function.Injective g) :
    Function.Injective (generator g) := by
  intro a b hab
  apply hg
  have h := (difference_iff g a b b b).mp (by rw [hab])
  rwa [sub_self, sub_eq_zero] at h

theorem generator_not_neg (g : I → G) (a b : I) :
    generator g a ≠ -generator g b := by
  obtain ⟨D,hD⟩ := degree_map g
  intro h
  have := congrArg D h
  rw [map_neg,hD,hD] at this
  omega

/-- Check a quotient endomorphism on the standard columns. -/
lemma on_basis (P : Submodule ℤ (I → ℤ))
    (f : ((I → ℤ) ⧸ P) →ₗ[ℤ] ((I → ℤ) ⧸ P))
    (h : ∀ i, f (P.mkQ (basisVec i)) = P.mkQ (basisVec i)) :
    f = LinearMap.id := by
  apply LinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := P.mkQ_surjective x
  rw [LinearMap.id_apply,unit_expansion v]
  unfold basisVec at h
  simp only [map_sum,map_smul,h]

/-- Equation (14). The signed representatives may be nonunique. -/
theorem compress {g : I → G} {S : Finset I} {v : I → S → ℤ}
    (hv : Coordinates (generator g) S v) :
    ∃ F : Universal g ≃ₗ[ℤ] Presented g v,
      ∀ i, F (generator g i) = (rows g v).mkQ (v i) := by
  let A := (rows g v).mkQ
  let L := columns (fun j : S => generator g j.val)
  let f := descend (rows_respect g v)
  have hf (i : I) : f (generator g i) = A (v i) :=
    descend_generator (rows_respect g v) i
  have hL : Respects g (fun i => L (v i)) := by
    have hgen : Respects g (generator g) := rows_respect g basisVec
    have he : (fun i => L (v i)) = generator g := funext hv.represents
    rwa [he]
  let u := (rows g v).liftQ L (rows_killed L hL)
  have hu (z : S → ℤ) : u (A z) = L z := by
    dsimp only [u,A]
    rw [Submodule.mkQ_apply,Submodule.liftQ_apply]
  have hfu : f.comp u = LinearMap.id := by
    apply on_basis
    intro j
    change f (u (A (basisVec j))) = A (basisVec j)
    rw [hu]
    have hcol : L (basisVec j) = generator g j.val := columns_one _ _
    rw [hcol,hf,hv.unit]
    rfl
  have huf : u.comp f = LinearMap.id := by
    apply on_basis
    intro i
    change u (f (generator g i)) = generator g i
    rw [hf,hu]
    exact hv.represents i
  exact ⟨LinearEquiv.ofLinearMap f u hfu huf,hf⟩


theorem compressed_presentation (g : I → G) :
    ∃ (S : Finset I) (v : I → S → ℤ), dissociated (generator g) S ∧
      (∀ T, dissociated (generator g) T → T.card ≤ S.card) ∧
      Coordinates (generator g) S v ∧
      (∀ a b c d, (∑ j : S, ((v a - v b - (v c - v d)) j)^2) ≤ 16*(S.card:ℤ)) ∧
      ∃ F : Universal g ≃ₗ[ℤ] Presented g v, ∀ i, F (generator g i) = (rows g v).mkQ (v i) := by
  obtain ⟨S,hd,hm,v,hv⟩ := maximal_coordinates (generator g)
  refine ⟨S,v,hd,hm,hv,?_,compress hv⟩
  intro a b c d
  convert row_bound hv a b c d using 1
  apply sum_congr rfl
  intro j _
  simp only [Pi.sub_apply]
  congr 1
  omega

open scoped Classical

/-- Coefficient form of (13), including coefficients outside the difference set.
The specialization c i j = x i * conj (x j) gives autocorrelation. -/
def flat {R : Type} [AddCommMonoid R] (g : I → G) (c : I → I → R) (w : R) :=
  ∀ z : G, (∑ i, ∑ j, if g i - g j = z then c i j else 0) = if z = 0 then w else 0

omit [DecidableEq I] in
theorem flat_transfer {R : Type} [AddCommMonoid R] [Nonempty I] {g : I → G} {e : I → H}
    {c : I → I → R} {w : R} (h : flat g c w)
    (he : ∀ i j a b, e i - e j = e a - e b ↔ g i - g j = g a - g b) :
    flat e c w := by
  classical
  intro z
  by_cases hz : ∃ a b, e a - e b = z
  · obtain ⟨a,b,rfl⟩ := hz
    have h0 : e a - e b = 0 ↔ g a - g b = 0 := by simpa using he a b b b
    simpa only [he,h0] using h (g a - g b)
  · push Not at hz
    obtain ⟨a⟩ := ‹Nonempty I›
    have h0 : z ≠ 0 := by simpa [ne_comm] using hz a a
    simp [hz,h0]

theorem flat_lift {R : Type} [AddCommMonoid R] [Nonempty I]
    {g : I → G} {c : I → I → R} {w : R} (h : flat g c w) :
    flat (generator g) c w := flat_transfer h (difference_iff g)

#print axioms compressed_presentation
#print axioms flat_lift
end Trinomial.LabelSupport
