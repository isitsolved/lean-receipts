import Frankl78.FrontierV50
import Frankl78.Low31V50
import Frankl78.ActualElevenV50
import Frankl78.ActualBoundV50

namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}

/-- The span-eight argument applies to every 11-point root at k=31. -/
theorem root_eleven_63_v50 (R : Root F) (hn : (activeGround F).card=11)
    (hk : R.k=31) : R.h ≤ 22 := by
  by_contra! h
  exact actual_eleven_v50 R hn hk (by omega) (actual_double_count_v50 R hn hk (by omega))

/-- The single j=1 key is the head of the preliminary list. -/
def remaining63V50 := keys63V50.tail

theorem remaining63_count_v50 : remaining63V50.length=11 ∧ remaining63V50.Nodup ∧
    (∀ x∈remaining63V50, 2≤x.1 ∧ x.2.2.1≤22) := by decide +kernel

def Pattern63V50 {F : Family α} (R : Root F) : Prop :=
  ((activeGround F).card=11 ∨ (activeGround F).card=12) ∧
    ∃ t, R.h+R.j+R.g+t=32 ∧ (R.j,R.d,R.h,R.g,t)∈remaining63V50

theorem root_63_v50 (R : Root F) (hk : R.k=31) : Pattern63V50 R := by
  have hn := root_ge_ten_v49 R
  have ht := root_ten_32_v50 R
  obtain ⟨h,t,hs,hm⟩ := frontier_of_dimension_v50 R hk
    (root_no_small_dimension_31_v50 R (by omega) (by omega))
  refine ⟨h,t,hs,?_⟩
  change (R.j,R.d,R.h,R.g,t) ∈ (1,9,26,5,0) :: remaining63V50 at hm
  rcases List.mem_cons.mp hm with he|he
  · simp only [Prod.mk.injEq] at he
    have := root_n_identity R
    have := root_eleven_63_v50 R (by omega) hk
    omega
  exact he

def Target64 (α : Type*) [DecidableEq α] : Prop :=
  ∀ F : Family α, UC F → HasNonemptyMember F → F.card≤64 → HalfPoint F

def Exclude63 (α : Type*) [DecidableEq α] : Prop :=
  ∀ (F : Family α) (R : Root F), R.k=31 → Pattern63V50 R → False

/-- Exactly the size-63 roots on the listed parameter domain remain
for the size-64 target. No realizability or impossibility is assumed. -/
theorem target64_iff_v50 : Target64 α ↔ Exclude63 α := by
  constructor
  · intro H F R hk _
    have hc := R.size
    obtain ⟨x,hx,hf⟩ := H F R.minimal.1.1 R.minimal.1.2.1 (by omega)
    exact (not_lt_of_ge hf) (R.minimal.1.2.2 x hx)
  · intro O F hu hne hc
    apply bounded_transfer_v50 64 (by decide) _ hu hne hc
    intro G R
    have := root_k_ge_31_v50 R
    by_contra! h
    exact O G R (by omega) (root_63_v50 R (by omega))

#print axioms root_eleven_63_v50
#print axioms remaining63_count_v50
#print axioms root_63_v50
#print axioms target64_iff_v50
end Frankl78
