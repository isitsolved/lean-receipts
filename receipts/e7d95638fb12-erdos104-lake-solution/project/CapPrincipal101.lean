import CapScaledPlace101
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Pi

namespace CapScaleVal101
open CapVal101 WithZero Valuation.HasExtension
noncomputable section
variable {F K Ω ι : Type} [Field F] [Field K] [Field Ω] [Algebra F K] [Algebra F Ω]
def Good (W : ι → Valuation F ℤᵐ⁰) (x : F) : Prop :=
  ∃ s : Finset ι, (∀ p ∉ s, W p x = 1) ∧ ∑ p ∈ s, (place (W p)).ord x = 0

def Principal (W : ι → Valuation F ℤᵐ⁰) : Prop := ∀ x, x ≠ 0 → Good W x

variable {W : ι → Valuation F ℤᵐ⁰} {x y : F}

theorem good_const (h : ∀ p, W p x = 1) : Good W x :=
  ⟨∅,fun p _ => h p,by simp⟩

theorem good_total {s t : Finset ι} (h : ∀ p ∉ s, W p x = 1)
    (hz : ∑ p ∈ s, (place (W p)).ord x = 0) (hs : s ⊆ t) :
    ∑ p ∈ t, (place (W p)).ord x = 0 := by
  rw [← Finset.sum_subset hs]
  · exact hz
  · intro p _ hn
    rw [ord_place,h p hn,log_one,neg_zero]

theorem Good.mul (gx : Good W x) (gy : Good W y) (hx : x ≠ 0) (hy : y ≠ 0) :
    Good W (x*y) := by
  classical
  obtain ⟨s,hs,sz⟩ := gx
  obtain ⟨t,ht,tz⟩ := gy
  refine ⟨s∪t,?_,?_⟩
  · intro p hp
    have h := not_or.mp (mt Finset.mem_union.mpr hp)
    rw [map_mul,hs p h.1,ht p h.2,mul_one]
  · simp only [Place.prod _ x y hx hy,Finset.sum_add_distrib]
    rw [good_total hs sz Finset.subset_union_left,good_total ht tz Finset.subset_union_right,
      add_zero]

theorem Good.div (gx : Good W x) (gy : Good W y) (hx : x ≠ 0) (hy : y ≠ 0) :
    Good W (x/y) := by
  classical
  obtain ⟨s,hs,sz⟩ := gx
  obtain ⟨t,ht,tz⟩ := gy
  refine ⟨s∪t,?_,?_⟩
  · intro p hp
    have h := not_or.mp (mt Finset.mem_union.mpr hp)
    rw [map_div₀,hs p h.1,ht p h.2,div_one]
  · have aux : ∀ p, (place (W p)).ord (x/y) =
        (place (W p)).ord x - (place (W p)).ord y := by
      intro p
      have h := (place (W p)).prod (x/y) y (div_ne_zero hx hy) hy
      rw [div_mul_cancel₀ x hy] at h
      omega
    simp only [aux,Finset.sum_sub_distrib]
    rw [good_total hs sz Finset.subset_union_left,good_total ht tz Finset.subset_union_right,
      sub_zero]
def Principal.domain (D : Principal W) (a : F) : Finset ι := by
  classical
  exact if ha : a = 0 then ∅ else (D a ha).choose

theorem Principal.outside (D : Principal W) {a : F} (ha : a ≠ 0) :
    ∀ p ∉ D.domain a, W p a = 1 := by
  classical
  rw [domain,dif_neg ha]
  exact (D a ha).choose_spec.1

theorem Principal.total (D : Principal W) {a : F} (ha : a ≠ 0) :
    ∑ p ∈ D.domain a, (place (W p)).ord a = 0 := by
  classical
  rw [domain,dif_neg ha]
  exact (D a ha).choose_spec.2

def Principal.divisors (D : Principal W) : Divisors (fun p => place (W p)) where
  supp a := (D.domain a).toList
  nd _ := Finset.nodup_toList _
  off a ha p hp := (ord_zero_iff (W p) ha).mpr (D.outside ha p (by simpa using hp))
  principal a ha := by
    classical
    rw [zsum,← List.sum_toFinset _ (Finset.nodup_toList _),Finset.toList_toFinset]
    exact D.total ha

variable (W : ι → Valuation F ℤᵐ⁰) (Ω : Type) [Field Ω] [Algebra F Ω]
def prolongRing (p : ι) : ValuationSubring Ω := (prolong (W p) Ω).choose

instance extendsBase (p : ι) : (W p).HasExtension (prolongRing W Ω p).valuation :=
  (prolong (W p) Ω).choose_spec

variable (K : Type) [Field K] [Algebra F K] [FiniteDimensional F K]
def tower (a : ι × (K →ₐ[F] Ω)) : Valuation K ℤᵐ⁰ :=
  pull (W a.1) (prolongRing W Ω a.1).valuation a.2

theorem tower_base (a : ι × (K →ₐ[F] Ω)) (x : F) :
    tower W Ω K a (algebraMap F K x) = W a.1 x ^ (Module.finrank F K).factorial :=
  pull_base _ _ _ _
/-- The finite support upstairs is bounded by one explicit base set
times all embeddings. The norm formula handles every fiber at once. -/
theorem tower_principal [Algebra.IsSeparable F K] [IsAlgClosed Ω] (D : Principal W) :
    Principal (tower W Ω K) := by
  classical
  intro a ha
  let p := minpoly F a
  let S := D.domain (Algebra.norm F a) ∪ p.support.biUnion (fun i => D.domain (p.coeff i))
  refine ⟨S ×ˢ Finset.univ,?_,?_⟩
  · rintro ⟨u,σ⟩ hu
    change pull (W u) (prolongRing W Ω u).valuation σ a = 1
    apply pull_away _ _ _ ha
    intro i hi
    apply D.outside (Polynomial.mem_support_iff.mp hi)
    intro hm
    exact hu (Finset.mem_product.mpr ⟨Finset.mem_union.mpr (.inr
      (Finset.mem_biUnion.mpr ⟨i,hi,hm⟩)),Finset.mem_univ _⟩)
  · rw [Finset.sum_product]
    have e : ∀ u, (∑ σ : K →ₐ[F] Ω, (place (tower W Ω K (u,σ))).ord a) =
        (Module.finrank F K).factorial * (place (W u)).ord (Algebra.norm F a) :=
      fun u => pull_sum (W u) (prolongRing W Ω u).valuation ha
    have hn := (Algebra.norm_ne_zero_iff (R:=F)).mpr ha
    simp only [e,← Finset.mul_sum]
    rw [good_total (D.outside hn) (D.total hn) (show D.domain (Algebra.norm F a) ⊆ S
      from Finset.subset_union_left),mul_zero]
end
end CapScaleVal101
#print axioms CapScaleVal101.Good.mul
#print axioms CapScaleVal101.Good.div
#print axioms CapScaleVal101.Principal.divisors
#print axioms CapScaleVal101.tower_base
#print axioms CapScaleVal101.tower_principal
