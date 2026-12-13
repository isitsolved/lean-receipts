import CapBoundedProject101
import Mathlib.Algebra.Field.MinimalAxioms
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin

namespace CapResidueBridge101
open CapVal101 CapWide101 CapReduction101
open CapBoundedCone101 (Units first)
open Filter
open scoped Cardinal
noncomputable section
open Classical
set_option autoImplicit false
variable {F : Type} [Field F] {v : Place F}
/-- Upgrade the elementary exact residue operations for the
ultraproduct only; addition, multiplication, zero and one are unchanged. -/
abbrev fieldOfCore (A : Type) [Lean.Grind.Field A] : Field A :=
  let : Zero A := ⟨OfNat.ofNat 0⟩
  let : One A := ⟨OfNat.ofNat 1⟩
  Field.ofMinimalAxioms A
    Lean.Grind.Semiring.add_assoc
    (fun a => (Lean.Grind.Semiring.add_comm _ a).trans (Lean.Grind.Semiring.add_zero _))
    Lean.Grind.Ring.neg_add_cancel Lean.Grind.Semiring.mul_assoc
    Lean.Grind.CommSemiring.mul_comm Lean.Grind.Semiring.one_mul
    (fun _ h => Lean.Grind.Field.mul_inv_cancel h) Lean.Grind.Field.inv_zero
    Lean.Grind.Semiring.left_distrib ⟨0,1,Lean.Grind.Field.zero_ne_one⟩

scoped instance instMath (v : Place F) : Field (K v) := fieldOfCore (K v)

theorem cnt_map (v : Place F) (n : ℕ) : (n : K v) = natv v n := by
  induction n with
  | zero => rw [Nat.cast_zero];rfl
  | succ n ih =>
    rw [Nat.cast_succ,ih]
    exact eq_of (hx:=(CapResidue101.cnt_at v n).add (CapResidue101.cnt_at v 1))
      (hy:=CapResidue101.cnt_at v (n+1)) (by rw [cnt_succ n,cnt_succ 0,cnt_zero,zero_add])

theorem cast_nz {n m : ℕ} (h : Units (first v) n) (hm : 0<m) (hl : m≤n) :
    (m : K v) ≠ 0 := by
  rw [cnt_map,natv]
  intro hz
  exact h m hm hl (zero_iff.mp hz)
def Θ : Ultrafilter ℕ := Ultrafilter.of atTop
abbrev U : Filter ℕ := (Θ : Filter ℕ)
theorem large (n : ℕ) : ∀ᶠ i : ℕ in U, n ≤ i :=
  (eventually_ge_atTop n).filter_mono (Ultrafilter.of_le _)

variable (A : ℕ → Type) [∀ n, Field (A n)]
abbrev Seq (A : ℕ → Type) := ∀ n, A n

def vanishes : Ideal (Seq A) where
  carrier := {f | ∀ᶠ i in U, f i=0}
  zero_mem' := Eventually.of_forall (fun _ => rfl)
  add_mem' {f g} h k := by
    change ∀ᶠ i in U, f i + g i = 0
    exact (h.and k).mono fun _ he => by rw [he.1,he.2,add_zero]
  smul_mem' r f h := by
    change ∀ᶠ i in U, r i * f i = 0
    exact h.mono fun _ he => by rw [he,mul_zero]

theorem in_zero {x : Seq A} : x∈vanishes A ↔ ∀ᶠ i in U, x i=0 := Iff.rfl

instance maximal : (vanishes A).IsMaximal := by
  apply Ideal.isMaximal_iff.mpr
  constructor
  · intro h
    obtain ⟨i,hi⟩ := ((in_zero A).mp h).exists
    exact one_ne_zero (α:=A i) hi
  intro J x sub hn hx
  have nz : ∀ᶠ i in U, x i≠0 := Ultrafilter.eventually_not.mpr (fun h => hn ((in_zero A).mpr h))
  let y : Seq A := fun n => (x n)⁻¹
  have he : 1-y*x ∈ vanishes A := (in_zero A).mpr (by
    filter_upwards [nz] with i hi
    exact sub_eq_zero.mpr (inv_mul_cancel₀ hi).symm)
  have h := J.add_mem (sub he) (J.mul_mem_left y hx)
  rwa [sub_add_cancel] at h

abbrev Limit := (Seq A) ⧸ vanishes A

scoped instance instField : Field (Limit A) := Ideal.Quotient.field _

abbrev project : Seq A →+* Limit A := Ideal.Quotient.mk _

theorem eq_project (x y : Seq A) :
    project A x=project A y ↔ ∀ᶠ i in U,x i=y i := by
  rw [project,Ideal.Quotient.eq,in_zero]
  simp only [Pi.sub_apply,sub_eq_zero]
theorem characteristic (ok : ∀ i m : ℕ, 0<m → m≤ i → (m : A i)≠0) :
    CharZero (Limit A) := by
  have nz (m : ℕ) (hm : 0<m) : (m : Limit A)≠0 := by
    intro he
    have ht : project A (m : Seq A) = project A 0 := by rw [map_natCast,map_zero,he]
    obtain ⟨i,hi,h⟩ := ((large m).and ((eq_project A _ _).mp ht)).exists
    rw [Pi.natCast_apply] at h
    exact ok i m hm hi h
  have comp (n m : ℕ) (he : (n : Limit A)=m) : n≤m := by
    by_contra! hn
    exact nz (n-m) (by omega) (by rw [Nat.cast_sub hn.le,he,sub_self])
  exact ⟨fun n m he => Nat.le_antisymm (comp n m he) (comp m n he.symm)⟩

open Cardinal
theorem size [∀ i, Countable (A i)] : #(Limit A) ≤ #ℂ := by
  choose e h using fun n => Countable.exists_injective_nat (A n)
  let f : Seq A → (ℕ → ℕ) := fun x n => e n (x n)
  have hi : Function.Injective f := by
    intro x y he
    exact funext fun n => h n (congrFun he n)
  have hs : Function.Surjective (project A) := Ideal.Quotient.mk_surjective
  apply (Cardinal.mk_le_of_surjective hs).trans
  apply (Cardinal.mk_le_of_injective hi).trans
  rw [Cardinal.mk_complex,Cardinal.mk_arrow,lift_id,mk_nat]
  exact (power_le_power_right aleph0_lt_continuum.le).trans continuum_power_aleph0.le

theorem embed {J : Type} [Field J] [CharZero J] (card : #J ≤ #ℂ) :
    Nonempty (J →+* ℂ) := by
  obtain ⟨s,hb⟩ := exists_isTranscendenceBasis ℚ J
  obtain ⟨u,hu⟩ := exists_isTranscendenceBasis ℚ ℂ
  have h : ℵ₀ < #ℂ := by rw [Cardinal.mk_complex];exact aleph0_lt_continuum
  have eq := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
    _ hu Cardinal.mk_le_aleph0 h
  have le : #s ≤ #u := by rw [←eq];exact (mk_subtype_le _).trans card
  obtain ⟨j⟩ := (Cardinal.le_def _ _).mp le
  let x : s → ℂ := Subtype.val ∘ j
  have hx : AlgebraicIndependent ℚ x := hu.1.comp _ j.injective
  let B := Algebra.adjoin ℚ (Set.range (Subtype.val : s → J))
  let D := Algebra.adjoin ℚ (Set.range x)
  let e : B ≃ₐ[ℚ] D := hb.1.aevalEquiv.symm.trans hx.aevalEquiv
  let f : B →+* ℂ := D.val.toRingHom.comp e.toRingEquiv.toRingHom
  let : Algebra B ℂ := f.toAlgebra
  let : Algebra.IsAlgebraic B J := hb.isAlgebraic
  let : Module.IsTorsionFree B ℂ := Module.isTorsionFree_iff_algebraMap_injective.mpr
    (Subtype.val_injective.comp e.injective)
  let g : J →ₐ[B] ℂ := IsAlgClosed.lift
  exact ⟨g.toRingHom⟩
theorem map_ultra [∀ i, Countable (A i)]
    (ok : ∀ i m : ℕ, 0<m → m≤ i → (m : A i)≠0) :
    ∃ ψ : Seq A →+* ℂ, ∀ x y, ψ x=ψ y ↔ ∀ᶠ i in U, x i=y i := by
  let : CharZero (Limit A) := characteristic A ok
  obtain ⟨f⟩ := embed (size A)
  exact ⟨f.comp (project A),fun _ _ => f.injective.eq_iff.trans (eq_project A _ _)⟩

variable {J : Type}

structure Table {B : Type} [Zero B] [Add B] [Mul B] (x : J → B) (y : J → ℂ) : Prop where
  zero : ∀ a, x a=0 ↔ y a=0
  eq : ∀ a b, x a=x b ↔ y a=y b
  compare : ∀ a b c d e f,
    x a + x b*x c = x d + x e*x f ↔ y a + y b*y c = y d + y e*y f

theorem uniform_tables [Finite J] [∀ i, Countable (A i)]
    (ok : ∀ i m : ℕ, 0<m → m≤ i → (m : A i)≠0)
    (x : ∀ i, J → A i) :
    ∃ y : J → ℂ, ∀ᶠ i in U, Table (x i) y := by
  obtain ⟨ψ,test⟩ := map_ultra A ok
  have agree (a b : Seq A) : ∀ᶠ i in U, a i=b i ↔ ψ a=ψ b := by
    by_cases h : ψ a=ψ b
    · exact ((test a b).mp h).mono fun _ ha => iff_of_true ha h
    have ne : ∀ᶠ i in U, a i≠b i := Ultrafilter.eventually_not.mpr (mt (test a b).mpr h)
    exact ne.mono fun _ hn => iff_of_false hn h
  let z (j : J) : Seq A := fun i => x i j
  let y : J → ℂ := fun j => ψ (z j)
  have h₀ : ∀ᶠ i in U, ∀ a, x i a=0 ↔ y a=0 := by
    apply eventually_all.mpr
    intro a
    have h := agree (z a) 0
    rw [map_zero] at h
    exact h
  have h₁ : ∀ᶠ i in U, ∀ a b, x i a=x i b ↔ y a=y b := by
    exact eventually_all.mpr fun a => eventually_all.mpr fun b => agree (z a) (z b)
  have h₂ : ∀ᶠ i in U, ∀ a b c d e f,
      x i a + x i b*x i c = x i d + x i e*x i f ↔ y a + y b*y c = y d + y e*y f := by
    simp only [eventually_all]
    intro a b c d e f
    have h := agree (z a+z b*z c) (z d+z e*z f)
    rw [map_add,map_add,map_mul,map_mul] at h
    exact h
  refine ⟨y,?_⟩
  filter_upwards [h₀,h₁,h₂] with i a b c
  exact ⟨a,b,c⟩

def HasTables (v : Place F) (J : Type) :=
  ∀ x : J → K v, ∃ y : J → ℂ, Table x y

theorem finite_transfer (F J : Type) [Field F] [Countable F] [Finite J] :
    ∃ N : ℕ, ∀ v : Place F, Units (first v) N → HasTables v J := by
  by_contra! h
  choose v hv bad using h
  unfold HasTables at bad
  push Not at bad
  choose x hx using bad
  obtain ⟨y,hy⟩ := uniform_tables (fun n => K (v n)) (fun n _ => cast_nz (hv n)) x
  obtain ⟨n,hn⟩ := hy.exists
  exact hx n y hn
end
end CapResidueBridge101
#print axioms CapResidueBridge101.characteristic
#print axioms CapResidueBridge101.embed
#print axioms CapResidueBridge101.uniform_tables
#print axioms CapResidueBridge101.finite_transfer
