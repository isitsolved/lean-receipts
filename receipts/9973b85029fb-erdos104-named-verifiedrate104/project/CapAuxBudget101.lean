import CapAuxScale101
import CapAuxRoot101
namespace CapAuxBudget101
open Filter Classical
noncomputable section

open CapScaleVal101 CapVal101 CapAuxRoot101 CapAuxScale101
open Finset
set_option maxHeartbeats 1500000

variable (K:IntermediateField RF AC) [FiniteDimensional RF K]

structure Layer (K:IntermediateField RF AC) [FiniteDimensional RF K] (s:Finset AC) where
  L : IntermediateField RF AC
  finite : FiniteDimensional RF L
  ext : K≤L
  includes : ∀x∈s,x∈L
  c : ℕ
  pos : 0<c
  eqn : ∀x:K,fac K * sizeH (ffDiv L) (IntermediateField.inclusion ext x) = c * sizeH (ffDiv K) x

attribute [instance] Layer.finite

theorem cover (s:Finset AC) : Nonempty (Layer K s) := by
  let T := IntermediateField.adjoin RF (s:Set AC)
  have : FiniteDimensional RF T :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  let L := K ⊔ T
  have hk : K≤L := le_sup_left
  obtain ⟨c,hc,eqn⟩ := extends_by hk
  exact ⟨⟨L,inferInstance,hk,fun _ hx => (show T≤L from le_sup_right)
    (IntermediateField.subset_adjoin _ _ hx),c,hc,eqn⟩⟩

def layer (s:Finset AC) := Classical.choice (cover K s)

def fee (s:Finset AC) (x:AC) (hx:x∈(layer K s).L) :=
    fac K * sizeH (ffDiv (layer K s).L) ⟨x,hx⟩

def Safe (B:ℕ) (x:AC) :=
    ∀ᶠ s in (atTop:Filter (Finset AC)), ∃hx:x∈(layer K s).L,fee K s x hx≤ (layer K s).c*B

theorem inside (x:AC) : ∀ᶠ s in (atTop:Filter (Finset AC)), x∈(layer K s).L := by
  filter_upwards [eventually_ge_atTop {x}] with s hs
  exact (layer K s).includes _ (hs (by simp))

variable {K} {x y:AC} {A B:ℕ}

theorem Safe.mono (h:Safe K A x) (hab:A≤B) : Safe K B x := by
  filter_upwards [h] with s hs
  exact ⟨hs.choose,hs.choose_spec.trans (Nat.mul_le_mul_left _ hab)⟩

theorem of_base (x:K) (h:sizeH (ffDiv K) x≤B) : Safe K B x := by
  exact Eventually.of_forall (fun s => ⟨(layer K s).ext x.2,
    ((layer K s).eqn x).le.trans (Nat.mul_le_mul_left _ h)⟩)

theorem constant (K:IntermediateField RF AC) [FiniteDimensional RF K] (c:ℂ) :
    Safe K 0 (algebraMap ℂ AC c) := by
  have eq := of_base (algebraMap ℂ K c) (constant_zero K c).le
  rw [IsScalarTower.algebraMap_apply ℂ RF AC]
  rw [IsScalarTower.algebraMap_apply ℂ RF K] at eq
  exact eq

theorem Safe.combine (hx:Safe K A x) (hy:Safe K B y) (z:AC)
    (op:∀(L:IntermediateField RF AC) [FiniteDimensional RF L] (a b:L),
      (a:AC)=x → (b:AC)=y → ∃r:L,(r:AC)=z ∧
        sizeH (ffDiv L) r ≤ sizeH (ffDiv L) a + sizeH (ffDiv L) b) :
    Safe K (A+B) z := by
  filter_upwards [hx,hy] with s hs ht
  obtain ⟨ha,hb⟩ := hs
  obtain ⟨hc,hd⟩ := ht
  obtain ⟨r,rfl,he⟩ := op (layer K s).L ⟨x,ha⟩ ⟨y,hc⟩ rfl rfl
  refine ⟨r.2,(Nat.mul_le_mul_left (fac K) he).trans ?_⟩
  rw [mul_add,mul_add]
  exact Nat.add_le_add hb hd

theorem Safe.sub (hx:Safe K A x) (hy:Safe K B y) : Safe K (A+B) (x-y) := by
  exact hx.combine hy _ (fun L _ a b ha hb => ⟨a-b,by rw [←ha,←hb];rfl,sizeH_sub _ _ _⟩)

theorem Safe.mul (hx:Safe K A x) (hy:Safe K B y) : Safe K (A+B) (x*y) := by
  exact hx.combine hy _ (fun L _ a b ha hb => ⟨a*b,by rw [←ha,←hb];rfl,sizeH_mul _ _ _⟩)

theorem Safe.div (hx:Safe K A x) (hy:Safe K B y) : Safe K (A+B) (x/y) := by
  refine hx.combine hy _ ?_
  intro L _ a b ha hb
  refine ⟨a/b,by rw [←ha,←hb];rfl,?_⟩
  by_cases hz:b=0
  · simp [hz]
  exact sizeH_solve _ hz (div_mul_cancel₀ _ hz)

theorem Safe.root {n:ℕ} (c:ℕ→AC) (cost:ℕ→ℕ) (h:Root n c x)
    (hc:∀ i∈range n, Safe K (cost i) (c i)) : Safe K (∑ i∈range n,cost i) x := by
  have hf : ∀ᶠ s in (atTop:Filter (Finset AC)), ∀i∈range n,
      ∃hm:c i∈(layer K s).L,fee K s (c i) hm ≤ (layer K s).c*cost i :=
    (eventually_all_finset _).mpr hc
  filter_upwards [hf,inside K x] with s hs hx
  let L := (layer K s).L
  let a : L := ⟨x,hx⟩
  let b (i:ℕ) : L := if hi:i∈range n then ⟨c i,(hs i hi).choose⟩ else 0
  have eq : Root n b a := by
    apply L.val.injective
    rw [map_pow,map_sum]
    refine h.trans (sum_congr rfl ?_)
    intro i hi
    rw [map_mul,map_pow]
    simp only [b,dif_pos hi]
    rfl
  refine ⟨hx,(Nat.mul_le_mul_left (fac K) (root_height (ffDiv L) eq)).trans ?_⟩
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun i hi => ?_
  simp only [b,dif_pos hi]
  exact (hs i hi).choose_spec


end
end CapAuxBudget101
#print axioms CapAuxBudget101.cover
#print axioms CapAuxBudget101.of_base
#print axioms CapAuxBudget101.constant
#print axioms CapAuxBudget101.Safe.div
#print axioms CapAuxBudget101.Safe.root
