import CapAuxWindow101
namespace CapAuxX101
open Filter Classical
noncomputable section

open CapScaleVal101 CapAuxWindow101 CapAD101 CapVal101
variable {K:IntermediateField RF AC} [FiniteDimensional RF K]
def total (W:Window K) : ℕ := mass W.marks (fun e => sizeH (ffDiv K) (W.ratio e))

def Low (W:Window K) (H:ℕ) : Prop :=
  ∀a∈W.ids,sizeH (ffDiv K) (W.x a)≤H ∧ sizeH (ffDiv K) (W.y a)≤H

def SmallMean :=
  ∀ J C:ℕ, ∃N:ℕ, ∀K:IntermediateField RF AC, ∀[_f:FiniteDimensional RF K],
    ∀W:Window K, W.ids.length^2≤J*W.marks.length → N≤W.marks.length → ∀H:ℕ,
      Low W H → C*total W ≤ H*W.marks.length

theorem total_pos (W:Window K) (h:0<W.marks.length) : 0<total W := by
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos h)
  exact (W.positive a ha).trans_le (mass_elem ha (fun e => sizeH (ffDiv K) (W.ratio e)))


end
end CapAuxX101
#print axioms CapAuxX101.total_pos
