import PermTop
import PermSets
namespace Blockwise
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2000000

theorem short_simple {n : ℕ} {π : P n} (h : BS π) (hn : n ≤ 5) : Simple π := by
  cases h with
  | one => intro k hk hl; omega
  | simple _ _ hs => exact hs
  | inflate _ _ hr _ len total hp large _ _ _ _ _ hb =>
    obtain ⟨i,hi⟩ := large
    have := not_small (hb i)
    have := lengths hr len total hp i
    omega

theorem split_event {n : ℕ} {π : P n} (hp : π ∈ event n) :
    ∃ j k : ℕ, ∃ size : n+1=j+k, ∃ hk : 0<k, ∃ (τ : P j) (I : Fin j) (α : P k),
      4 ≤ j ∧ 4 ≤ k ∧ (Simple τ ∨ (7 ≤ j ∧ τ ∈ broad j)) ∧ BS α ∧
      π = blow size hk τ I α := by
  obtain ⟨hb,hn⟩ := (mem_filter.mp hp).2
  cases hb with
  | one => exact (hn (fun k hk h => by omega)).elim
  | simple _ _ h => contradiction
  | @inflate n r π σ hr hσ len total pos large a b oa ob block hblock comp =>
    obtain ⟨i,hi⟩ := large
    have hki := not_small (hblock i)
    have hi' : 4 ≤ len i := by omega
    have hl := lengths hr len total pos i
    obtain ⟨j,hj⟩ : ∃ j, j=n-len i+1 := ⟨_,rfl⟩
    have size : n+1=j+len i := by omega
    let I : Fin j := ⟨(a i).val,by omega⟩
    let B : Fin j := ⟨(b i).val,by omega⟩
    have compat (t : Fin (len i)) : π (inner size I t) = inner size B (block i t) :=
      Fin.ext (comp i t (by omega))
    obtain ⟨τ,ht,hπ⟩ := recover size (pos i) I (block i) π B compat
    refine ⟨j,len i,size,pos i,τ,I,block i,by omega,hi',?_,hblock i,hπ⟩
    by_cases hmany : ∃ t, t ≠ i ∧ 1 < len t
    · obtain ⟨t,ht₁,ht₂⟩ := hmany
      have ht₃ := not_small (hblock t)
      have hsize := two_lengths hr len total pos i t ht₁
      have hband := own_band π (show (a t).val+len t ≤ n by omega)
        (show (b t).val+len t ≤ n by omega) (block t) (comp t)
      rw [hπ] at hband
      right
      refine ⟨by omega,mem_biUnion.mpr ⟨len t,mem_Icc.mpr ⟨by omega,by omega⟩,
        project_second size (pos i) τ I (block i) _ _ _ (by omega) (by omega) (pos t) hband ?_ ?_⟩⟩
      · rcases lt_or_gt_of_ne ht₁ with h | h
        · exact .inl (oa _ _ h)
        · exact .inr (oa _ _ h)
      · rw [ht]
        rcases lt_or_gt_of_ne (σ.injective.ne ht₁) with h | h
        · exact .inl (ob _ _ h)
        · exact .inr (ob _ _ h)
    · left
      have hrj : r=j := by have := singleton_length len total pos i hmany;omega
      
      subst hrj
      let A : Fin r → Fin n := fun t => ⟨(a t).val,by have := lengths hr len total pos t; have := pos t;omega⟩
      let C : Fin r → Fin n := fun t => ⟨(b t).val,by have := lengths hr len total pos t; have := pos t;omega⟩
      have hA (t : Fin r) : collapse size (pos i) I (A t) = t :=
        sorted_collapse len i size pos A I rfl (Equiv.refl _) oa t
      have hC := sorted_collapse len i size pos C B rfl σ ob
      have he : τ = σ := by
        apply Equiv.ext
        intro t
        by_cases hti : t=i
        · subst t
          have hI : i = I := (hA i).symm.trans ((collapsed size (pos i) I (A i)).mpr (by simp [I,A,pos i]))
          rw [←hC i]
          conv_lhs => rw [hI,ht]
          exact ((collapsed size (pos i) B (C i)).mpr (by simp [B,C,pos i])).symm
        · have h1 : len t = 1 := by
            have := pos t
            by_contra h
            exact hmany ⟨t,hti,by omega⟩
          have he : π (A t) = C t := by
            let z : Fin (len t) := ⟨0,pos t⟩
            have h₁ := comp t z (by have := lengths hr len total pos t;omega)
            have h₂ : (block t z).val = 0 := by omega
            rw [h₂] at h₁
            simp only [z,Nat.add_zero] at h₁
            exact Fin.ext h₁
          have hh := blow_pin size (pos i) τ I (block i) (A t)
          rw [hA,←hπ,he,ht,hC] at hh
          exact hh
      rwa [he]
end
end Blockwise



