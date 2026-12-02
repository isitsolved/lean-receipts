import LeanTrace
import LeanBoxes

namespace SplitSandpile

noncomputable section
open Finset

open Classical in
def burnLength {n d : ℕ} (o : Order) (g : Gaps n d) : ℕ :=
  if h : ∃ i, afterRound o g i = (n,d) then Nat.find h else n+d

def coloredTrace {n d : ℕ} (o : Order) (g : Gaps n d) : List Counts :=
  (List.range (burnLength o g)).map (wave o g)

@[simp] theorem coloredTrace_length {n d : ℕ} (o : Order) (g : Gaps n d) :
    (coloredTrace o g).length = burnLength o g := by simp [coloredTrace]

@[simp] theorem coloredTrace_get {n d : ℕ} (o : Order) (g : Gaps n d)
    (i : ℕ) (hi : i < (coloredTrace o g).length) : (coloredTrace o g)[i] = wave o g i := by
  simp [coloredTrace]

theorem first_finish {n d : ℕ} (o : Order) (g : Gaps n d) (hf : finishes o g) :
    afterRound o g (burnLength o g) = (n,d) ∧
    ∀ i, afterRound o g i = (n,d) → burnLength o g ≤ i := by
  classical
  have h : ∃ i, afterRound o g i = (n,d) := ⟨n+d,hf⟩
  simp only [burnLength,dif_pos h]
  exact ⟨Nat.find_spec h,fun _ hi ↦ Nat.find_min' h hi⟩

theorem after_mono_all {n d : ℕ} (o : Order) (g : Gaps n d) :
    Monotone (afterRound o g) := monotone_nat_of_le_succ (after_mono_succ o g)

theorem update_wave {n d : ℕ} (o : Order) (g : Gaps n d) (i : ℕ) :
    ((afterRound o g i).1+(wave o g i).1,(afterRound o g i).2+(wave o g i).2) =
       afterRound o g (i+1) := by
  obtain ⟨h1,h2⟩ := after_mono_succ o g i
  apply Prod.ext <;> dsimp [wave] <;> omega

theorem trace_prefix {n d : ℕ} (o : Order) (g : Gaps n d) (i : ℕ)
    (hi : i ≤ (coloredTrace o g).length) :
    prefixState (coloredTrace o g) i = afterRound o g i := by
  induction i with
  | zero => simp [afterRound]
  | succ i ih =>
    rw [prefixState_next _ i hi,coloredTrace_get,ih (by omega)]
    exact update_wave o g i

private theorem stays {n d : ℕ} (o : Order) (g : Gaps n d) (i : ℕ)
    (hi : afterRound o g i = afterRound o g (i+1)) (j : ℕ) :
    afterRound o g (i+j) = afterRound o g i := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change step o g (afterRound o g (i+j)) = _
    rw [ih]
    exact hi.symm

theorem trace_positive {n d : ℕ} (o : Order) (g : Gaps n d) (hf : finishes o g)
    (c : Counts) (hc : c ∈ coloredTrace o g) : 0 < c.1+c.2 := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hc
  rw [coloredTrace_get]
  have h := first_finish o g hf
  have hlen : i < burnLength o g := by simpa using hi
  by_contra! hzero
  have hs := update_wave o g i
  have heq : afterRound o g i = afterRound o g (i+1) := by
    simpa [show (wave o g i).1=0 by omega,show (wave o g i).2=0 by omega] using hs
  have hback := stays o g i heq (burnLength o g-i)
  rw [show i+(burnLength o g-i) = burnLength o g by omega,h.1] at hback
  exact (Nat.not_le_of_gt hlen) (h.2 i hback.symm)

theorem trace_endpoint {n d : ℕ} (o : Order) (g : Gaps n d) (hf : finishes o g) :
    prefixState (coloredTrace o g) (coloredTrace o g).length = (n,d) := by
  rw [trace_prefix _ _ _ (le_refl _),coloredTrace_length]
  exact (first_finish o g hf).1

theorem bounded_trace_length (cs : List Counts) (hpos : ∀ c∈cs,0<c.1+c.2) :
    cs.length ≤ (cs.map Prod.fst).sum + (cs.map Prod.snd).sum := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have h := hpos c (by simp)
    have hi := ih (fun p hp ↦ hpos p (by simp [hp]))
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    omega

theorem prefix_reaches_end_only (cs : List Counts) (hpos : ∀ c ∈ cs, 0 < c.1+c.2)
    (i : ℕ) (hi : i < cs.length) : prefixState cs i ≠ prefixState cs cs.length := by
  intro he
  have h1 := prefixState_next cs i hi
  have hp := hpos cs[i] (List.getElem_mem _)
  have h2 := prefixState_monotone cs (show i+1 ≤ cs.length from hi)
  rw [← he] at h2
  obtain ⟨hu,hv⟩ := h2
  rw [h1] at hu hv
  dsimp only at hu hv
  omega

/-- Positive coloured waves determine the exact first finishing time. -/
theorem trace_fiber_iff {n d : ℕ} (o : Order) (g : Gaps n d) (cs : List Counts)
    (hpos : ∀ c ∈ cs, 0<c.1+c.2) (hend : prefixState cs cs.length = (n,d)) :
    (finishes o g ∧ coloredTrace o g = cs) ↔
      ∀ i ≤ cs.length, afterRound o g i = prefixState cs i := by
  constructor
  · rintro ⟨_,rfl⟩ i hi
    exact (trace_prefix o g i hi).symm
  · intro ht
    have hfinal := (ht _ (le_refl _)).trans hend
    have hlen : cs.length ≤ n+d := by
      have he := hend
      simp only [prefixState_end,Prod.mk.injEq] at he
      simpa only [← he.1,← he.2] using bounded_trace_length cs hpos
    have hf : finishes o g := le_antisymm (after_bound o g _)
      (hfinal ▸ after_mono_all o g hlen)
    have h := first_finish o g hf
    have he : burnLength o g = cs.length := by
      apply le_antisymm (h.2 _ hfinal)
      by_contra! hlt
      exact (prefix_reaches_end_only cs hpos _ hlt)
        ((ht _ hlt.le).symm.trans (h.1.trans hend.symm))
    refine ⟨hf,List.ext_getElem (by simpa using he) ?_⟩
    intro i hi hi'
    rw [coloredTrace_get]
    have hs := update_wave o g i
    rw [ht i hi'.le, ht (i+1) hi', prefixState_next cs i hi'] at hs
    have hpair := Prod.mk.inj hs
    apply Prod.ext <;> omega

end
end SplitSandpile
