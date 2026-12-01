import EightChecks
import PaletteDomains

namespace ProgressionColours.Eight

theorem every_word_valid (w : Word) : Valid 78 2 (shade w) := by
  intro a d hd hi u v
  have hzero := masks_correct u v ⟨d,by omega⟩ hd
  let m := mask u ||| mask v
  by_contra! h
  have two (x : ℕ) (hx : x∈progression a d (2+1)) : shade w x=u ∨ shade w x=v := by
    by_cases he : shade w x=u
    · exact Or.inl he
    · exact Or.inr (h x hx he)
  have bit (j : ℕ) (hj : j≤3) : m.testBit ((128*w.val+a)+j*d)=true := by
    have bound : a+j*d<78 := by have := Nat.mul_le_mul_right d hj;omega
    have hh := bit_correct w ⟨a+j*d,bound⟩
    change (mask (shade w (a+j*d))).testBit (128*w.val+(a+j*d))=true at hh
    rw [←Nat.add_assoc] at hh
    rcases two _ (term_mem (k:=3) hj) with h'|h' <;> rw [h'] at hh <;> simp [m,Nat.testBit_or,hh]
  have bz := congrArg (fun x : ℕ => x.testBit (128*w.val+a)) hzero
  change (forbidden m d).testBit (128*w.val+a) = (0:ℕ).testBit (128*w.val+a) at bz
  have bi0 := bit 0 (by decide); have bi1 := bit 1 (by decide);have bi2 := bit 2 (by decide);have bi3 := bit 3 (by decide)
  simp only [Nat.zero_mul,Nat.add_zero,Nat.one_mul] at bi0 bi1
  simp [forbidden,Nat.testBit_and,Nat.testBit_shiftRight,Nat.add_comm _ (128*w.val+a),bi0,bi1,bi2,bi3] at bz

theorem reflect_valid {α : Type*} {c : ℕ → α} (hv : Valid 78 2 c) : Valid 78 2 (fun i => c (77-i)) := by
  intro a d hd hi u v
  obtain ⟨x,hx,hu,hv'⟩ := hv (77-(a+3*d)) d hd (by omega) u v
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
  have hj' : j≤3 := by have := Finset.mem_range.mp hj;omega
  have hsum : (3-j)*d+j*d=3*d := by rw [←Nat.add_mul,Nat.sub_add_cancel hj']
  have eq : 77-(a+(3-j)*d)=77-(a+3*d)+j*d := by omega
  refine ⟨a+(3-j)*d,term_mem (by omega),?_,?_⟩
  · change c (77-(a+(3-j)*d))≠u; rwa [eq]
  · change c (77-(a+(3-j)*d))≠v; rwa [eq]

theorem full_eight_spectrum (a d : ℕ) (h : Blocked 78 2 a d) :
    ∃ c : ℕ → Fin 8, Valid 78 2 c ∧ Mono c (progression a d 2) := by
  obtain ⟨hd,hi,hl,hr⟩ := h
  have hh := marked_checks ⟨a,by omega⟩ ⟨d,by omega⟩ hd hi hl hr
  change witness a d a=witness a d (a+d) ∧ witness a d a=witness a d (a+2*d) at hh
  refine ⟨witness a d,?_,witness a d a,?_⟩
  · unfold witness
    by_cases even : pick a d % 2=0
    · simp only [if_pos even]; exact every_word_valid _
    · simp only [if_neg even]; exact reflect_valid (every_word_valid _)
  · intro x hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    have ht := Finset.mem_range.mp hj
    have : j=0 ∨ j=1 ∨ j=2 := by omega
    rcases this with rfl|rfl|rfl <;> simp [hh.1.symm,hh.2.symm]

theorem eight_iff_unrestricted (S : Finset ℕ) (hs : S⊆Finset.range 78) :
    SafeFor (Fin 8) 78 2 S ↔ Universal 78 2 S :=
  (safe_iff_hits_of_attainable S hs full_eight_spectrum).trans (universal_iff (by decide) S hs).symm

theorem eight_optimum : ∃ S ⊆ Finset.range 78, SafeFor (Fin 8) 78 2 S ∧ S.card=52 ∧
    ∀ A ⊆ Finset.range 78, SafeFor (Fin 8) 78 2 A → A.card≤S.card := by
  obtain ⟨S,hs,hu,hc,hm⟩ := sharp_for_erdos160 78 (by decide)
  exact ⟨S,hs,(eight_iff_unrestricted S hs).2 hu,hc,fun A ha hA => hm A ha ((eight_iff_unrestricted A ha).1 hA)⟩

end ProgressionColours.Eight
