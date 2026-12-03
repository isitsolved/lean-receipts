import QuarticBasic

namespace QuarticGreedy
open Finset

/-- Bit i records whether i is a sum of fourth powers of distinct listed roots. -/
def quarticBits : List ℕ → ℕ
  | [] => 1
  | r :: rs =>
    let z := quarticBits rs
    z ||| (z <<< (r^4))

theorem bit_iff {rs : List ℕ} (hnd : rs.Nodup) (i : ℕ) :
    (quarticBits rs).testBit i = true ↔
      ∃ s : Finset ℕ, (∀ r ∈ s, r ∈ rs) ∧ ∑ r ∈ s, r^4 = i := by
  induction rs generalizing i with
  | nil =>
    rw [quarticBits,Nat.testBit_one_eq_true_iff_self_eq_zero]
    constructor
    · rintro rfl
      exact ⟨∅,by simp,by simp⟩
    · rintro ⟨s,hs,h⟩
      have : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by simpa using hs)
      simpa [this] using h.symm
  | cons r rs ih =>
    obtain ⟨hr,hnd⟩ := List.nodup_cons.mp hnd
    rw [quarticBits,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,Bool.and_eq_true,
      decide_eq_true_eq,ih hnd,ih hnd]
    constructor
    · rintro (⟨s,hs,h⟩|⟨hle,s,hs,h⟩)
      · exact ⟨s,fun x hx => List.mem_cons_of_mem _ (hs x hx),h⟩
      · refine ⟨insert r s,?_,?_⟩
        · intro x hx
          rcases mem_insert.mp hx with rfl|hx
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hs x hx)
        · rw [sum_insert (fun hx => hr (hs _ hx)),h]
          omega
    · rintro ⟨s,hs,h⟩
      by_cases hmem : r ∈ s
      · right
        have hs' := s.add_sum_erase (fun x => x^4) hmem
        rw [h] at hs'
        dsimp only at hs'
        refine ⟨by omega,s.erase r,?_,by omega⟩
        intro x hx
        exact (List.mem_cons.mp (hs x (mem_of_mem_erase hx))).resolve_left (ne_of_mem_erase hx)
      · left
        refine ⟨s,?_,h⟩
        intro x hx
        exact (List.mem_cons.mp (hs x hx)).resolve_left (fun he => hmem (he ▸ hx))

end QuarticGreedy
