import Localisation_II_Green_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace LinearPMap
namespace LocalisationII.Separation
open Orbit

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A : H →ₗ.[ℂ] H} {s : ℂ}

/-! Existence of the inverse of a shifted self-adjoint operator from
the two lower bounds. No spectral theorem for unbounded operators is used. -/

def shift (A : H →ₗ.[ℂ] H) (s : ℂ) : A.domain →ₗ[ℂ] H := A.toFun + s • A.domain.subtype

def Lower (A : H →ₗ.[ℂ] H) (s : ℂ) : Prop :=
  ∀ x : A.domain, ‖(x:H)‖ ≤ ‖shift A s x‖

omit [CompleteSpace H] in
theorem shift_eq (A : H →ₗ.[ℂ] H) (s : ℂ) (x : A.domain) :
    shift A s x = A x + s • (x:H) := rfl

theorem symmetric (ha : IsSelfAdjoint A) (x y : A.domain) :
    ⟪A x,(y:H)⟫_ℂ = ⟪(x:H),A y⟫_ℂ := by
  have h := LinearPMap.adjoint_isFormalAdjoint ha.dense_domain
  rw [LinearPMap.isSelfAdjoint_def.mp ha] at h
  exact h x y

theorem shift_dense (ha : IsSelfAdjoint A) (hl : Lower A (conj s)) :
    Dense (↑(shift A s).range : Set H) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top,Submodule.topologicalClosure_eq_top_iff]
  apply eq_bot_iff.mpr
  intro y hy
  have h (u : A.domain) : ⟪-(conj s) • y,(u:H)⟫_ℂ = ⟪y,A u⟫_ℂ := by
    have he := (Submodule.mem_orthogonal' _ _).mp hy _ (LinearMap.mem_range_self (shift A s) u)
    rw [shift_eq,inner_add_right,inner_smul_right] at he
    rw [inner_smul_left,map_neg,starRingEnd_self_apply,neg_mul]
    exact (eq_neg_of_add_eq_zero_left he).symm
  have hm : y ∈ A†.domain := LinearPMap.mem_adjoint_domain_of_exists y ⟨_,h⟩
  have hx : ∃ u : A†.domain, (u:H) = y ∧ A† u = -conj s • y :=
    ⟨⟨y,hm⟩,rfl,LinearPMap.adjoint_apply_eq ha.dense_domain _ h⟩
  rw [LinearPMap.isSelfAdjoint_def.mp ha] at hx
  obtain ⟨u,rfl,hu⟩ := hx
  have hh := hl u
  rw [shift_eq,hu,neg_smul,neg_add_cancel,norm_zero] at hh
  exact norm_le_zero_iff.mp hh

omit [CompleteSpace H] in
theorem Lower.dist (hl : Lower A s) (x y : A.domain) :
    dist (x:H) (y:H) ≤ dist (shift A s x) (shift A s y) := by
  rw [dist_eq_norm,dist_eq_norm,← map_sub]
  exact hl (x-y)

theorem shift_bijective (ha : IsSelfAdjoint A) (hl : Lower A s) (hr : Lower A (conj s)) :
    Function.Bijective (shift A s) := by
  constructor
  · intro x y he
    have h := hl.dist x y
    rw [he,dist_self] at h
    exact Subtype.ext (dist_eq_zero.mp (le_antisymm h dist_nonneg))
  · intro z
    obtain ⟨f,hf,ht⟩ := mem_closure_iff_seq_limit.mp (shift_dense ha hr z)
    choose u hu using (show ∀ n, ∃ x, shift A s x = f n from fun n => hf n)
    obtain ⟨d,_,hd,h0⟩ := cauchySeq_iff_le_tendsto_0.mp ht.cauchySeq
    have hc : CauchySeq (fun n => (u n:H)) := by
      refine cauchySeq_of_le_tendsto_0 d ?_ h0
      intro n m k hn hm
      apply (hl.dist (u n) (u m)).trans
      rw [hu,hu]
      exact hd n m k hn hm
    obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hc
    have hv : Tendsto (fun n => A (u n)) atTop (𝓝 (z - s • x)) := by
      apply (ht.sub (hx.const_smul s)).congr'
      filter_upwards with n
      rw [← hu n,shift_eq,add_sub_cancel_right]
    have hg : IsClosed (A.graph : Set (H × H)) := ha.isClosed
    obtain ⟨v,hv1,hv2⟩ := A.mem_graph_iff.mp
      (hg.mem_of_tendsto (hx.prodMk_nhds hv) (Eventually.of_forall fun n => A.mem_graph (u n)))
    exact ⟨v,by rw [shift_eq,hv1,hv2]; exact sub_add_cancel _ _⟩

end LocalisationII.Separation
