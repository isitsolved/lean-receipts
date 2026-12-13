import CapInjectiveCycles101
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace CapAnchorForms101
open CapAD101 CapBall101 CapVal101
noncomputable section
open Classical
set_option autoImplicit false
variable {F U V : Type} [Field F] [AddCommGroup U] [Module F U]
    {s : List V} {E : List (Quad V)} {X : V → U}
    {f g : U →ₗ[F] F}
/-- Choose one functional avoiding the specified finite nonzero list. -/
theorem avoid (F : Type) [Field F] [Infinite F] [Module F U] (l : List U) :
    ∃ f : U →ₗ[F] F, ∀ u ∈ l, u ≠ 0 → f u ≠ 0 := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons x l ih =>
    obtain ⟨g,hg⟩ := ih
    by_cases hx : x = 0
    · exact ⟨g,by
        intro u hu hn
        exact hg u ((List.mem_cons.mp hu).resolve_left (fun h => hn (h.trans hx))) hn⟩
    obtain ⟨h,hh⟩ := Module.Projective.exists_dual_ne_zero F hx
    let bad : U → F := fun u => -g u / h u
    obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset ((x::l).map bad).toFinset
    refine ⟨g+t • h,?_⟩
    intro u hu hn hz
    rw [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at hz
    by_cases hv : h u = 0
    · rw [hv,mul_zero,add_zero] at hz
      exact hg u ((List.mem_cons.mp hu).resolve_left (fun he => hh (he ▸ hv))) hn hz
    have he : bad u = t := (div_eq_iff hv).mpr (neg_eq_of_add_eq_zero_right hz)
    exact ht (List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,hu,he⟩))

structure Rows (s : List V) (E : List (Quad V)) (X : V → U) (F : Type)
    [Field F] [Module F U] : Prop where
  nz : ∀ a ∈ s, X a ≠ 0
  apart : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ∀ c : F, X a ≠ c • X b
  line : ∀ e ∈ E, ∀ a b c : V, attends e a → attends e b → attends e c → a ≠ b →
    ∃ r t : F, X c = r • X a + t • X b

def coord (f g : U →ₗ[F] F) (X : V → U) (a : V) := g (X a) / f (X a)

theorem chart [Infinite F] (h : Rows s E X F) (f : U →ₗ[F] F) :
    ∃ g : U →ₗ[F] F, (∀ a ∈ s, g (X a) ≠ 0) ∧
      ∀ a ∈ s, ∀ b ∈ s, f (X a) ≠ 0 → f (X b) ≠ 0 →
        coord f g X a = coord f g X b → a = b := by
  let Z := fun (p : V × V) => f (X p.2) • X p.1 - f (X p.1) • X p.2
  obtain ⟨g,hg⟩ := avoid F (s.map X ++ (CapForm101.ordered s).map Z)
  refine ⟨g, fun a ha => hg _ (List.mem_append.mpr (.inl (List.mem_map.mpr
    ⟨a,ha,rfl⟩))) (h.nz a ha),?_⟩
  intro a ha b hb fa fb he
  by_contra ne
  have nz : Z (a,b) ≠ 0 := by
    intro eq
    have u : f (X b) • X a = f (X a) • X b := sub_eq_zero.mp eq
    apply h.apart a ha b hb ne ((f (X b))⁻¹ * f (X a))
    rw [mul_smul,←u,inv_smul_smul₀ fb]
  have hv := hg _ (List.mem_append.mpr (.inr
    (List.mem_map.mpr ⟨(a,b),CapForm101.mem_ordered.mpr ⟨ha,hb,ne⟩,rfl⟩))) nz
  apply hv
  change g (f (X b) • X a - f (X a) • X b) = 0
  rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, sub_eq_zero,
    mul_comm _ (g (X a)), mul_comm _ (g (X b))]
  exact (div_eq_div_iff fa fb).mp he
def ordinate (f g h : U →ₗ[F] F) (X : V → U) (a : V) :=
  if f (X a) = 0 then coord g h X a else coord f h X a

/-- A row with exactly one endpoint at infinity. -/
def Pointed (f : U →ₗ[F] F) (X : V → U) (q : Four V) :=
  f (X q.a) ≠ 0 ∧ f (X q.b) ≠ 0 ∧ f (X q.c) ≠ 0 ∧ f (X q.d) = 0

theorem on_line (h : U →ₗ[F] F) {a d u : V}
    (fa : f (X a) ≠ 0) (fu : f (X u) ≠ 0) (fd : f (X d) = 0)
    (gd : g (X d) ≠ 0) (span : ∃ r t : F, X u = r • X a + t • X d) :
    ordinate f g h X u = ordinate f g h X d * coord f g X u +
      (h (X a) - coord g h X d * g (X a)) / f (X a) := by
  obtain ⟨r,t,e⟩ := span
  let m := coord g h X d
  let b := (h (X a) - m*g (X a))/f (X a)
  have hd : h (X d) = m*g (X d) := (div_mul_cancel₀ _ gd).symm
  have ha : h (X a) = m*g (X a)+b*f (X a) := by
    unfold b
    rw [div_mul_cancel₀ _ fa]
    ring
  have hu : h (X u) = m*g (X u)+b*f (X u) := by
    rw [e,map_add,map_smul,map_smul,map_add,map_smul,map_smul,map_add,map_smul,map_smul,fd,ha,hd]
    simp only [smul_eq_mul]
    ring
  rw [ordinate,if_neg fu,ordinate,if_pos fd]
  change h (X u)/f (X u)=m*(g (X u)/f (X u))+b
  rw [hu,add_div,mul_div_cancel_right₀ _ fu,mul_div_assoc]

theorem incident (rows : Rows s E X F) (gg : ∀ a∈s, g (X a) ≠ 0)
    (h : U →ₗ[F] F) {e : Quad V} {q : Four V} (he : e∈E)
    (hr : Reorder (convert e) q) (mem : q.InList s) (hp : Pointed f X q) :
    CapAffineSplit101.Incides (coord f g X) (ordinate f g h X) q := by
  obtain ⟨fa,fb,fc,fd⟩ := hp
  have ha : attends e q.a := hr.2 q.a (.inl rfl)
  have hd : attends e q.d := hr.2 q.d (.inr (.inr (.inr rfl)))
  have neq : q.a ≠ q.d := by intro e; rw [e,fd] at fa; contradiction
  have sp := fun u hu => rows.line e he q.a q.d u ha hd hu neq
  have gd := gg _ mem.2.2.2
  exact ⟨_,on_line h fa fa fd gd (sp _ ha),
    on_line h fa fb fd gd (sp _ (hr.2 q.b (.inr (.inl rfl)))),
    on_line h fa fc fd gd (sp _ (hr.2 q.c (.inr (.inr (.inl rfl)))))⟩
end
end CapAnchorForms101
#print axioms CapAnchorForms101.avoid
#print axioms CapAnchorForms101.chart
#print axioms CapAnchorForms101.incident
