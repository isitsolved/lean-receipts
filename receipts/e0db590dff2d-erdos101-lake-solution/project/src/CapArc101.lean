import CapConic101
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod

namespace CapArc101
open CapImplicit101 CapConic101
noncomputable section
open Classical
set_option autoImplicit false
set_option maxHeartbeats 700000
variable {Y:ℝ→ℝ} {T S:Finset ℝ} {x y m b:ℝ}
def line (Y:ℝ→ℝ) (T:Finset ℝ) (m b:ℝ) :=
  T.filter (fun x=>Y x=m*x+b)
def Thin (Y:ℝ→ℝ) (S:Finset ℝ) :=
  ∀m b,(line Y S m b).card≤4
def Clear (Y:ℝ→ℝ) (T:Finset ℝ) :=
  ∀m b,(line Y T m b).card≤2

def chord (Y:ℝ→ℝ) (x y:ℝ) := (Y x-Y y)/(x-y)
def offset (Y:ℝ→ℝ) (x y:ℝ) := Y x-chord Y x y*x


theorem canonical (hne:x≠y) (hx:Y x=m*x+b) (hy:Y y=m*y+b) :
    chord Y x y=m ∧ offset Y x y=b := by
  have e : chord Y x y=m := by
    rw [chord,div_eq_iff (sub_ne_zero.mpr hne),hx,hy];ring
  exact ⟨e,by rw [offset,e,hx];ring⟩

theorem Thin.sub (h:Thin Y S) (hs:T⊆S) : Thin Y T :=
  fun m b=>(Finset.card_le_card (Finset.filter_subset_filter _ hs)).trans (h m b)

theorem select (h:Thin Y S) (hn:69≤S.card) (k:ℕ) (hk:k≤5) :
    ∃T:Finset ℝ,T⊆S ∧ T.card=k ∧ Clear Y T := by
  induction k with
  | zero => exact ⟨∅,Finset.empty_subset _,rfl,fun _ _=>by simp [line]⟩
  | succ k ih =>
    obtain ⟨T,ht,he,hc⟩:=ih (by omega)
    let bad := fun a:ℝ×ℝ=>line Y S (chord Y a.1 a.2) (offset Y a.1 a.2)
    let A := T ∪ (T×ˢT).biUnion bad
    have le : A.card≤k+k*k*4 := by
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add he.le ?_)
      refine Finset.card_biUnion_le.trans ?_
      calc
        _ ≤ ∑ _∈T×ˢT,4 := Finset.sum_le_sum (fun _ _=>h _ _)
        _ = _ := by simp [he]
    have lt : A.card<S.card := by
      have h₁ : k*k≤4*4 := Nat.mul_le_mul (by omega) (by omega)
      omega
    obtain ⟨v,hv,ho⟩ := Finset.exists_mem_notMem_of_card_lt_card lt
    have n : v∉T := fun hv'=>ho (Finset.mem_union_left _ hv')
    refine ⟨insert v T,Finset.insert_subset hv ht,by rw [Finset.card_insert_of_notMem n,he],?_⟩
    intro m b
    by_cases step:Y v=m*v+b
    · have h1 : (line Y T m b).card≤1 := by
        apply Finset.card_le_one.mpr
        intro x hx y hy
        obtain ⟨xt,ey⟩:=Finset.mem_filter.mp hx
        obtain ⟨yt,ez⟩:=Finset.mem_filter.mp hy
        by_contra ne
        obtain ⟨em,eb⟩:=canonical ne ey ez
        apply ho
        apply Finset.mem_union_right
        refine Finset.mem_biUnion.mpr ⟨(x,y),Finset.mem_product.mpr ⟨xt,yt⟩,?_⟩
        change v∈line Y S (chord Y x y) (offset Y x y)
        rw [em,eb]
        exact Finset.mem_filter.mpr ⟨hv,step⟩
      rw [line,Finset.filter_insert,if_pos step]
      exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right h1 1)
    rw [line,Finset.filter_insert,if_neg step]
    exact hc m b

theorem determine (h:Thin Y S) (hn:69≤S.card) :
    ∃f:Poly,f≠0 ∧ f.totalDegree≤2 ∧ ∀ c:Six ℝ,c≠0 →
      (∀x∈S,form c x (Y x)=0) → ∀a b,form c a b=0 → ev f a b=0 := by
  obtain ⟨T,ht,he,hc⟩:=select h hn 5 le_rfl
  let e:Fin 5≃T := (Finset.equivFinOfCardEq he).symm
  let p:Fin 5→ℝ := fun i=>(e i).val
  have hp : Function.Injective p := fun _ _ eq=>e.injective (Subtype.ext eq)
  have arc : Arc p (Y ∘ p) := by
    intro i j k ij ik jk m b a t l
    have h₁ : ({p i,p j,p k}:Finset ℝ) ⊆ line Y T m b :=
      Finset.insert_subset (Finset.mem_filter.mpr ⟨(e i).property,a⟩)
        (Finset.insert_subset (Finset.mem_filter.mpr ⟨(e j).property,t⟩)
          (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨(e k).property,l⟩)))
    have h₂ := (Finset.card_le_card h₁).trans (hc m b)
    simp [hp.ne ij,hp.ne ik,hp.ne jk] at h₂
  obtain ⟨f,nz,hd,hf⟩:=CapConic101.determine p _ hp arc
  exact ⟨f,nz,hd,fun c hn h₀=>hf c hn (fun i=>h₀ _ (ht (e i).property))⟩

def Scarce (Y:ℝ→ℝ) (S:Finset ℝ) (d k:ℕ) :=
  ∀f:Poly,f≠0→f.totalDegree≤d → (S.filter (fun x=>ev f x (Y x)=0)).card≤k

theorem nearby {P W:Finset ℝ} {k b:ℕ} (h:Thin Y S) (hw:W.card≤b)
    (hp:Scarce Y P 2 k) :
    ∃A:Finset ℝ,A.card≤2^b*k ∧ ∀p∈P,∀Z:Finset ℝ,Z⊆W→Z⊆S→69≤Z.card →
      ∀c:Six ℝ,c≠0→form c p (Y p)=0→(∀z∈Z,form c z (Y z)=0)→p∈A := by
  have each (Z:Finset ℝ) :
      ∃A:Finset ℝ,A.card≤k ∧ ∀p∈P,Z⊆S→69≤Z.card →
        ∀c:Six ℝ,c≠0→form c p (Y p)=0→(∀z∈Z,form c z (Y z)=0)→p∈A := by
    by_cases hz:Z⊆S ∧ 69≤Z.card
    · obtain ⟨f,nz,hd,hh⟩:=determine (h.sub hz.1) hz.2
      exact ⟨_,hp f nz hd,fun p h₀ _ _ c n h₁ h₂=>Finset.mem_filter.mpr
        ⟨h₀,hh c n h₂ _ _ h₁⟩⟩
    exact ⟨∅,by simp,fun _ _ hs hn=>(hz ⟨hs,hn⟩).elim⟩
  choose C hC useC using each
  refine ⟨W.powerset.biUnion C,?_,?_⟩
  · apply Finset.card_biUnion_le.trans
    calc
      _ ≤ ∑ _∈W.powerset,k := Finset.sum_le_sum fun _ _=>hC _
      _ = 2^W.card*k := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hw)
  exact fun p ep Z zw zs hn c n hp hz =>
    Finset.mem_biUnion.mpr ⟨Z,Finset.mem_powerset.mpr zw,useC Z p ep zs hn c n hp hz⟩
end
end CapArc101
#print axioms CapArc101.select
#print axioms CapArc101.determine
#print axioms CapArc101.nearby
