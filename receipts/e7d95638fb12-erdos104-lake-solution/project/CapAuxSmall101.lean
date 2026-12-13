import CapAuxBudget101
import CapAuxGerm101
namespace CapAuxSmall101
open Filter Classical
noncomputable section

open CapScaleVal101 CapVal101 CapAuxRoot101 CapAuxBudget101 CapAuxGerm101
open Finset
set_option maxHeartbeats 1400000

variable (K:IntermediateField RF AC) [FiniteDimensional RF K] (M:ℕ→ℕ)
def Bounded (z:G) := ∃f:ℕ→AC,(f:G)=z ∧ ∃c:ℕ,∀ᶠ j in U,Safe K (c*M j) (f j)

theorem of_const (c:ℂ) : Bounded K M (embed (algebraMap ℂ AC c)) := by
  refine ⟨fun _=>_,rfl,0,Eventually.of_forall fun _=>?_⟩
  rw [zero_mul]
  exact CapAuxBudget101.constant _ _

theorem bounded_zero : Bounded K M 0 := by simpa using of_const K M 0
theorem bounded_one : Bounded K M 1 := by simpa using of_const K M 1

theorem binary (op:AC→AC→AC)
    (hop:∀x y a b,Safe K a x → Safe K b y → Safe K (a+b) (op x y))
    (f g:ℕ→AC) (hf:Bounded K M f) (hg:Bounded K M g) :
    Bounded K M ((fun j=>op (f j) (g j)):G) := by
  obtain ⟨f',ef,A,hA⟩ := hf
  obtain ⟨g',eg,B,hB⟩ := hg
  refine ⟨_,rfl,A+B,?_⟩
  filter_upwards [Germ.coe_eq.mp ef,Germ.coe_eq.mp eg,hA,hB] with j ej ek hj hk
  rw [←ej,←ek,add_mul]
  exact hop _ _ _ _ hj hk

def small : Subfield G := by
  have sub {x y:G} (hx:Bounded K M x) (hy:Bounded K M y) : Bounded K M (x-y) := by
    obtain ⟨f,rfl⟩ := rep x
    obtain ⟨g,rfl⟩ := rep y
    exact binary K M (·-·) (fun _ _ _ _=>Safe.sub) f g hx hy
  have neg {x:G} (hx:Bounded K M x) : Bounded K M (-x) := by
    simpa using sub (bounded_zero K M) hx
  refine {
    carrier:=Bounded K M, zero_mem':=bounded_zero K M, one_mem':=bounded_one K M
    neg_mem':=(fun hx=>neg hx), add_mem':=?_,mul_mem':=?_,inv_mem':=?_}
  · intro x y hx hy
    obtain ⟨f,rfl⟩ := rep x
    obtain ⟨g,rfl⟩ := rep y
    exact binary K M (·*·) (fun _ _ _ _=>Safe.mul) f g hx hy
  · intro x y hx hy
    change Bounded K M (x+y)
    simpa using sub hx (neg hy)
  · intro x hx
    obtain ⟨f,rfl⟩ := rep x
    rw [← Germ.coe_inv]
    have := binary K M (·/·) (fun _ _ _ _=>Safe.div) (fun _=>1) f (bounded_one K M) hx
    change Bounded K M ((fun j=>(f j)⁻¹):G)
    simpa using this

theorem coe_iff (f:ℕ→AC) :
    (f:G)∈small K M ↔ ∃c:ℕ,∀ᶠj in U,Safe K (c*M j) (f j) := by
  constructor
  · rintro ⟨g,e,c,h⟩
    refine ⟨c,?_⟩
    filter_upwards [Germ.coe_eq.mp e,h] with j ej hj
    exact (ej:g j=f j) ▸ hj
  exact fun h=>⟨f,rfl,h⟩

theorem closed : IsAlgClosed (small K M) := by
  apply CapAuxGerm101.roots
  intro n hn c
  choose f ef using fun i=>rep (c i:G)
  have low (i:ℕ) : ∃b:ℕ,∀ᶠj in U,Safe K (b*M j) (f i j) :=
    (coe_iff K M _).mp (by rw [ef];exact (c i).2)
  choose b hb using low
  choose x hx using fun j => CapAuxRoot101.exists_root hn (fun i=>f i j)
  have bd : (x:G)∈small K M := by
    refine (coe_iff K M x).mpr ⟨∑i∈range n,b i,?_⟩
    have h : ∀ᶠj in U, ∀i∈range n,Safe K (b i*M j) (f i j) :=
      (eventually_all_finset _).mpr (fun i _=>hb i)
    filter_upwards [h] with j hj
    rw [sum_mul]
    exact Safe.root _ _ (hx j) hj
  refine ⟨⟨_,bd⟩,?_⟩
  apply (small K M).subtype.injective
  rw [map_pow,map_sum]
  have he := (root_iff (c:=f) (x:=x) (n:=n)).mpr (Eventually.of_forall hx)
  refine he.trans (sum_congr rfl fun i _=>?_ )
  simp only [map_mul,map_pow,ef]
  rfl


end
end CapAuxSmall101
#print axioms CapAuxSmall101.coe_iff
#print axioms CapAuxSmall101.closed
