module
public import Localisation_I_Tracial_v001
public import Mathlib.Analysis.Normed.Operator.Extend
@[expose] public section
noncomputable section
namespace Ballistic
open Filter Set MeasureTheory
open scoped Topology ComplexConjugate RealInnerProductSpace lp

/-! The real Hilbert space obtained from origin columns of bounded fields. -/
variable {d : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]

def regular (d : ℕ) : Submodule ℝ (Field d) where
  carrier := {A | Reg A}
  zero_mem' := by
    refine ⟨fun a ω x => ?_,fun x => measurable_const (a := (0 : State d)),0,fun ω => ?_⟩
    · simp
    · simp
  add_mem' := fun {A B} (h : Reg A) (g : Reg B) => h.add g
  smul_mem' := fun r A (h : Reg A) => h.smul r

abbrev BF (d : ℕ) := ↥(regular d)
theorem goodF (A : BF d) : Reg A.val := A.property

theorem colmem (A : BF d) : MemLp (fun ω => A.val ω (site 0)) 2 (law d μ) := by
  obtain ⟨C,b⟩ := (goodF A).bd
  exact MemLp.of_bound ((goodF A).meas _).aestronglyMeasurable (C*‖site (0 : Lattice d)‖)
    (Eventually.of_forall fun ω => (A.val ω).le_of_opNorm_le (b ω) _)

def columnMap (d : ℕ) : BF d →ₗ[ℝ] Lp (State d) 2 (law d μ) where
  toFun A := (colmem μ A).toLp _
  map_add' A B := MemLp.toLp_add (colmem μ A) (colmem μ B)
  map_smul' r A := MemLp.toLp_const_smul r (colmem μ A)

def traceSub (d : ℕ) := (LinearMap.range (columnMap μ d)).topologicalClosure
abbrev HT (d : ℕ) := ↥(traceSub μ d)
instance traceComplete (d : ℕ) : CompleteSpace (HT μ d) :=
  by
    have h : IsClosed (↑(traceSub μ d) : Set (Lp (State d) 2 (law d μ))) := isClosed_closure
    exact h.completeSpace_coe

def embed (d : ℕ) : BF d →ₗ[ℝ] HT μ d := (columnMap μ d).codRestrict (traceSub μ d)
  fun A => subset_closure (LinearMap.mem_range_self _ A)

theorem dense_embed (d : ℕ) : DenseRange (embed μ d) := by
  intro x
  apply closure_subtype.mpr
  refine closure_mono ?_ (show x.val ∈ closure (Set.range (columnMap μ d)) from x.property)
  rintro _ ⟨A,rfl⟩
  exact ⟨embed μ d A,mem_range_self _,rfl⟩

theorem column_ae (A : BF d) :
    (fun ω => (embed μ d A).val ω) =ᵐ[law d μ] fun ω => A.val ω (site 0) :=
  (colmem μ A).coeFn_toLp

theorem ht_inner (A B : BF d) : ⟪embed μ d A,embed μ d B⟫ =
    ∫ ω, ⟪A.val ω (site 0),B.val ω (site 0)⟫ ∂law d μ := by
  change ⟪(embed μ d A).val,(embed μ d B).val⟫ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [column_ae μ A,column_ae μ B] with ω ha hb
  rw [ha,hb]

theorem ht_sq (A : BF d) : ‖embed μ d A‖^2 = tauSq μ A.val := by
  rw [← real_inner_self_eq_norm_sq,ht_inner]
  simp only [real_inner_self_eq_norm_sq,tauSq]

def turn (c t : ℝ) : BF d →ₗ[ℝ] BF d where
  toFun A := ⟨alpha c t A.val,(goodF A).alphaReg c t⟩
  map_add' A B := by
    apply Subtype.ext; funext ω; ext x : 1
    exact map_add ((andersonFlow c ω).U (-t)) _ _
  map_smul' r A := by
    apply Subtype.ext; funext ω; ext x : 1
    exact ContinuousLinearMap.map_smul_of_tower ((andersonFlow c ω).U (-t)) r _

theorem turn_norm (c t : ℝ) (A : BF d) : ‖embed μ d (turn c t A)‖ = ‖embed μ d A‖ := by
  have e : ‖embed μ d (turn c t A)‖^2 = ‖embed μ d A‖^2 := by
    rw [ht_sq,ht_sq]; exact (goodF A).isometry μ c t
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp e

def heisIso (d : ℕ) (c t : ℝ) : HT μ d →ₗᵢ[ℝ] HT μ d :=
  ((embed μ d).comp (turn c t)).extendOfIsometry (dense_embed μ d) (turn_norm μ c t)

theorem heis_on (c t : ℝ) (A : BF d) :
    heisIso μ d c t (embed μ d A) = embed μ d (turn c t A) :=
  LinearMap.extendOfIsometry_eq _ _ _ _

theorem heis_zero (c : ℝ) (x : HT μ d) : heisIso μ d c 0 x = x := by
  refine (dense_embed μ d).induction ?_ (isClosed_eq (by fun_prop) continuous_id) x
  rintro _ ⟨A,rfl⟩
  rw [heis_on]; congr 1
  apply Subtype.ext; funext ω; ext v : 1
  change (andersonFlow c ω).U (-0) (A.val ω ((andersonFlow c ω).U 0 v)) = A.val ω v
  rw [neg_zero,Flow.init,Flow.init]

theorem heis_mul (c t s : ℝ) (x : HT μ d) :
    heisIso μ d c t (heisIso μ d c s x) = heisIso μ d c (t+s) x := by
  refine (dense_embed μ d).induction ?_ (isClosed_eq (by fun_prop) (by fun_prop)) x
  rintro _ ⟨A,rfl⟩
  rw [heis_on,heis_on,heis_on]; congr 1
  apply Subtype.ext; funext ω; ext v : 1
  let F := andersonFlow c ω
  change F.U (-t) (F.U (-s) (A.val ω (F.U s (F.U t v)))) = F.U (-(t+s)) (A.val ω (F.U (t+s) v))
  rw [andersonGroup c ω,andersonGroup c ω,add_comm s t,neg_add]

#print axioms heis_on
#print axioms heis_mul
end Ballistic
