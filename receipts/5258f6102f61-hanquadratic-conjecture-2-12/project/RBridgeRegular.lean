import RBridgeIndex
import RBridgePrefix

namespace BinaryHan.Two.Table

variable (T : Table)

theorem initial (n : ℕ) (hn : 20 ≤ n) (hu : n < 40) :
    Fits (slot n) (T.s n) ∧ Prior (slot n) (T.r n) := by
  rw [slot_start n hu]
  interval_cases n
  · exact T.initial20
  · exact T.initial21
  · exact T.initial22
  · exact T.initial23
  · exact T.initial24
  · exact T.initial25
  · exact T.initial26
  · exact T.initial27
  · exact T.initial28
  · exact T.initial29
  · exact T.initial30
  · exact T.initial31
  · exact T.initial32
  · exact T.initial33
  · exact T.initial34
  · exact T.initial35
  · exact T.initial36
  · exact T.initial37
  · exact T.initial38
  · exact T.initial39

theorem fits_all (cert : Certified) (n : ℕ) (hn : 20 ≤ n) :
    Fits (slot n) (T.s n) ∧ Prior (slot n) (T.r n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hs : n < 40
    · exact T.initial n hn hs
    let m := n/2
    have hm : 20 ≤ m := by unfold m; omega
    obtain ⟨hf, hr⟩ := ih m (by unfold m; omega) hm
    obtain ⟨_,he,ho,_⟩ := cert _ (slot_bound m) _ _ hf hr
    constructor
    · rcases (show n=2*m ∨ n=2*m+1 by unfold m; omega) with e | e
      · rw [e, slot_even m hm, T.even m (by omega)]
        exact he
      · rw [e, slot_odd m hm, T.odd m (by omega)]
        exact ho
    · obtain ⟨hf',hr'⟩ := ih (n-1) (by omega) (by omega)
      obtain ⟨_,_,_,hp⟩ := cert _ (slot_bound (n-1)) _ _ hf' hr'
      rw [show n=n-1+1 by omega, T.next _ (by omega)]
      exact hp _ (slot_adjacent (n-1) (by omega))

theorem regular (cert : Certified) (n : ℕ) (hn : 2 ≤ n) :
    Regular (T.s n) (T.r n) := by
  by_cases h : 20 ≤ n
  · obtain ⟨hf,hr⟩ := T.fits_all cert n h
    exact (cert _ (slot_bound n) _ _ hf hr).1
  have hu : n < 20 := by omega
  interval_cases n
  · exact T.regular2
  · exact T.regular3
  · exact T.regular4
  · exact T.regular5
  · exact T.regular6
  · exact T.regular7
  · exact T.regular8
  · exact T.regular9
  · exact T.regular10
  · exact T.regular11
  · exact T.regular12
  · exact T.regular13
  · exact T.regular14
  · exact T.regular15
  · exact T.regular16
  · exact T.regular17
  · exact T.regular18
  · exact T.regular19
end BinaryHan.Two.Table
