import PermUnique
import PermSets
namespace Blockwise
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
variable {n j k : ℕ}
theorem lift_spread {i s t : Fin j} (h : s<t) (hk : 0<k) :
    liftAt i.val k s.val + (if s=i then k else 1) ≤ liftAt i.val k t.val := by
  unfold liftAt
  split_ifs <;> omega

theorem blow_event (size : n+1=j+k) (hk : 0 < k) (σ : P j) (i : Fin j) (α : P k)
    (hj : 4 ≤ j) (hkl : 4 ≤ k) (hσ : Simple σ) (hα : Simple α) :
    blow size hk σ i α ∈ event n := by
  let len := fun t : Fin j => if t=i then k else 1
  let a := fun t : Fin j => (⟨liftAt i.val k t.val,by
    unfold len liftAt; split_ifs <;> omega⟩ : Fin (n-len t+1))
  let b := fun t : Fin j => (⟨liftAt (σ i).val k (σ t).val,by
    have hh : (σ t).val = (σ i).val ↔ t=i := by rw [←Fin.ext_iff,σ.injective.eq_iff]
    unfold len liftAt; split_ifs <;> omega⟩ : Fin (n-len t+1))
  have ht : ∑ t, len t = n := by
    rw [←add_sum_erase _ len (mem_univ i)]
    have h : ∑ t ∈ univ.erase i, len t = ∑ _t ∈ univ.erase i, (1:ℕ) :=
      sum_congr rfl (fun t ht => if_neg (mem_erase.mp ht).1)
    rw [h,sum_const,smul_eq_mul,mul_one,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    simp [len]
    omega
  have he (t : Fin j) : ∃ β : P (len t), BS β ∧ ∀ u : Fin (len t), ∀ h : (a t).val+u.val < n,
      (blow size hk σ i α ⟨(a t).val+u.val,h⟩).val = (b t).val+(β u).val := by
    dsimp only [a,b,len]
    by_cases h : t=i
    · subst t
      rw [if_pos rfl]
      simp only [liftAt,le_refl,if_true]
      refine ⟨α,BS.simple α hkl hα,fun u _ => ?_⟩
      exact congrArg Fin.val (blow_inner size hk σ i α u)
    · rw [if_neg h]
      refine ⟨Equiv.refl _,BS.one _,fun u hu => ?_⟩
      have hz : u.val = 0 := by omega
      have hx : (⟨liftAt i.val k t.val+u.val,hu⟩:Fin n) = loc size hk i t :=
        Fin.ext (by simp [loc,hz])
      rw [hx]
      have hy : blow size hk σ i α (loc size hk i t) = loc size hk (σ i) (σ t) := by
        change repl size hk σ i α _ = _
        rw [repl,dif_neg (by rw [collapse_loc];exact h),collapse_loc]
      rw [hy]
      simp [loc,hz]
  choose block hblock hcompat using he
  refine mem_filter.mpr ⟨mem_univ _,BS.inflate _ σ hj hσ len ht
    (by intro t; unfold len; split <;> omega) ⟨i,by simp [len];omega⟩ a b
    (fun t u h => lift_spread h hk) ?_ block hblock hcompat,?_⟩
  · intro t u h
    have hb := lift_spread (i:=σ i) h hk
    simp only [σ.injective.eq_iff] at hb
    exact hb
  · intro hs
    exact hs k (by omega) (by omega) (band_mem (by omega) (by omega) (blow_band size hk σ i α))
end
end Blockwise


