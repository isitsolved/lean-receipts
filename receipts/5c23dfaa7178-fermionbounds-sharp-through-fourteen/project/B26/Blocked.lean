import B26.Canonical
import B26.Restriction

/-! A singly occupied pair gives a smaller exterior product with
the same extremal ratio. This works without a uniqueness assumption. -/
namespace B26.Fock
open Finset
open scoped ComplexConjugate
noncomputable section
variable {ι : Type*} [LinearOrder ι]

lemma isolated_mem {x : State ι} (hx : Degree 2 x) {i j : ι}
    (a : isolated x i j) {s : Finset ι} (hs : x s ≠ 0) (hi : i ∈ s) : j ∈ s := by
  have hc : s.card = 2 := by_contra fun h => hs (hx s h)
  obtain ⟨k,hk⟩ := card_eq_one.mp (show (s.erase i).card = 1 by
    rw [card_erase_of_mem hi,hc])
  have e := insert_erase hi
  rw [hk] at e
  have ik : i ∉ ({k} : Finset ι) := hk ▸ notMem_erase i s
  by_contra hj
  have kj : k ≠ j := by rintro rfl; exact hj (by rw [← e]; simp)
  have h := a k kj
  rw [ann,if_neg ik,e] at h
  have hn := phase_sq i {k}
  exact hs ((mul_eq_zero.mp h).resolve_left (by intro h0; simp [h0] at hn))

def mask (i j : ι) (z : State ι) : State ι :=
  fun t => if i ∈ t ∧ j ∉ t then z t else 0

lemma mask_deg {p : ℕ} {y : State ι} (hy : Degree p y) (i j : ι) :
    Degree p (mask i j y) := by
  intro t ht; simp [mask,hy t ht]

lemma wedge_mask {x : State ι} (hx : Degree 2 x) {i j : ι} (a : isolated x i j)
    (b : isolated x j i) (y : State ι) : wedge x (mask i j y) = mask i j (wedge x y) := by
  funext t
  rw [mask, wedge,wedge,ite_sum_zero]
  refine sum_congr rfl fun s hs => ?_
  by_cases hz : x s = 0
  · simp [hz]
  have h : i ∈ s ↔ j ∈ s := ⟨isolated_mem hx a hz,isolated_mem hx b hz⟩
  have eq : (i ∈ t \ s ∧ j ∉ t \ s) ↔ (i ∈ t ∧ j ∉ t) := by
    simp only [mem_sdiff,h]
    have he : j ∈ s → j ∈ t := fun e => (mem_powerset.mp hs) e
    tauto
  simp only [mask,eq,mul_ite,mul_zero]

variable [Fintype ι]

lemma mask_ip (i j : ι) (y : State ι) : ip (mask i j y) y = sq (mask i j y) := by
  unfold sq ip
  refine sum_congr rfl fun t _ => ?_
  by_cases h : i ∈ t ∧ j ∉ t <;> simp [mask,h]

lemma mask_sq {i j : ι} (hij : i ≠ j) (y : State ι) :
    sq (mask i j y) = sq (shrink ({i,j}:Finset ι)ᶜ (ann i y)) := by
  let s := ({i,j}:Finset ι)ᶜ
  have e : cre i (ann i (mask i j y)) = mask i j y := by
    funext t; rw [occ]; by_cases h : i ∈ t <;> simp [mask,h]
  have ht (t : Finset ι) (h : ¬t ⊆ s) : ann i (mask i j y) t = 0 := by
    obtain ⟨k,hk,hkn⟩ := not_subset.mp h
    simp only [s,mem_compl,not_not,mem_insert,mem_singleton] at hkn
    rcases hkn with rfl | rfl
    · simp [ann,hk]
    · simp [ann,mask,hk]
  have h : shrink s (ann i (mask i j y)) = shrink s (ann i y) := by
    funext t
    have hn : j ∉ t.map (embedSites s) := fun hj =>
      (show j ∉ s by simp [s]) (embed_subset s t hj)
    simp [shrink,ann,mask,hn,hij.symm]
  rw [← h,shrink_full _ _ ht]
  unfold sq; rw [← adjoint,e]

lemma remove_pair {x : State ι} (hx : Degree 2 x) {i j : ι}
    (a : isolated x i j) (y : State ι) :
    let s := ({i,j}:Finset ι)ᶜ
    shrink s (ann i (wedge x y)) = wedge (shrink s x) (shrink s (ann i y)) := by
  intro s
  have h : shrink s (ann i x) = 0 := by
    funext t
    by_cases hc : (t.map (embedSites s)).card = 1
    · obtain ⟨k,hk⟩ := card_eq_one.mp hc
      have hm : k ∈ s := embed_subset s t (by rw [hk]; simp)
      rw [shrink,hk,a k (by rintro rfl; simp [s] at hm)]; rfl
    · exact ann_deg hx i _ hc
  have he : shrink s (wedge (ann i x) y) = 0 := by
    rw [shrink_product,h]; funext t; simp [wedge]
  rw [ann_wedge hx,show (-1:ℂ)^2 = 1 by norm_num,one_smul,← shrink_product]
  funext t
  exact add_eq_right.mpr (congrFun he t)

end
end B26.Fock
