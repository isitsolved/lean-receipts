import StairBlocks

namespace Stair
open Finset
set_option maxHeartbeats 4000000

variable {q r i j : ℕ} {c d : Bool} {s t : Profile} {x y : Vertex q r}

structure Critical (q r : ℕ) (t : Profile) : Prop where
  rank : corners t = r+1
  size : bill t = q+1

def cells (x : Vertex q r) := shape x.val.1 x.val.2

def ordinary (x y : Vertex q r) := Ordinary x.val.1 x.val.2 y.val.1 y.val.2

def join (x y : Vertex q r) : Pair := cells x ∪ cells y

theorem cells_size (x : Vertex q r) : (cells x).card = q := shape_size x.property

theorem cells_unique (h : cells x = cells y) : x=y := by
  obtain ⟨hs,hx⟩ := shape_injective x.property y.property h
  exact Subtype.ext (Prod.ext hs hx)

theorem ordinary_symm (x y : Vertex q r) : ordinary x y ↔ ordinary y x := by
  unfold ordinary Ordinary
  rw [union_comm]
  have h₁ := x.property.size
  have h₂ := y.property.size
  by_cases e : x.val.1=y.val.1
  · rw [e] at h₁ ⊢
    rw [show x.val.2.card=y.val.2.card by omega]
  · simp [e,Ne.symm e]

def dropAt (t : Profile) (c : Bool) : Profile := fun d => if d=c then t c - 1 else t d

def hole (t : Profile) (c : Bool) (i : ℕ) : Cell := (c,i,t c - 1 - i)

theorem hole_mem (h : i<t c) : hole t c i ∈ core t := by
  rw [hole,core_mem]
  omega

theorem drop_bump (hc : 0<t c) : bump (dropAt t c) c=t := by
  funext d
  by_cases e : d=c
  · subst d;simp [bump,dropAt];omega
  · simp [bump,dropAt,e]

theorem drop_eq (ht : Critical q r t) (hc : 0<t c) :
    corners (dropAt t c) = r ∧ bill (dropAt t c)+(dropAt t c) c=q := by
  have h₁ := bump_rank (dropAt t c) c
  have h₂ := bump_size (dropAt t c) c
  rw [drop_bump hc,ht.rank] at h₁
  rw [drop_bump hc,ht.size] at h₂
  omega

theorem deleted_label (hb : Budget q r) (ht : Critical q r t) (hi : i<t c) :
    Label q r (dropAt t c) (cut c (t c-1) i) := by
  obtain ⟨hr,hq⟩ := drop_eq ht (show 0<t c by omega)
  have hdc : dropAt t c c = t c-1 := by simp [dropAt]
  have hm : ∀ d, dropAt t c c ≤ dropAt t c d := fun d => by
    have := budget_fits hb hr d
    omega
  have h' := cut_label (dropAt t c) c i (by omega) hm
  rw [hr,hq,hdc] at h'
  exact h'

def deletion (hb : Budget q r) (ht : Critical q r t) (c : Bool) (i : ℕ) (hi : i<t c) :
    Vertex q r := ⟨(dropAt t c,cut c (t c-1) i),deleted_label hb ht hi⟩

theorem deleted_cells (hb : Budget q r) (ht : Critical q r t) (hi : i<t c) :
    cells (deletion hb ht c i hi) = (core t).erase (hole t c i) := by
  have hc : 0<t c := by omega
  have he : dropAt t c c = t c-1 := by simp [dropAt]
  change shape (dropAt t c) (cut c (t c-1) i) = _
  rw [←he,cut_shape _ _ _ (by omega),drop_bump hc,he,hole]

theorem deletion_unique (hb : Budget q r) (ht : Critical q r t) (hi : i<t c) (hj : j<t d)
    (e : deletion hb ht c i hi = deletion hb ht d j hj) : c=d ∧ i=j := by
  have hh := congrArg cells e
  rw [deleted_cells,deleted_cells] at hh
  have he : hole t c i = hole t d j := by
    by_contra hn
    have hmem := mem_erase.mpr ⟨hn,hole_mem hi⟩
    rw [←hh] at hmem
    exact notMem_erase _ _ hmem
  simp [hole] at he
  exact ⟨he.1,he.2.1⟩

theorem deletion_recovers (hb : Budget q r) (ht : Critical q r t) (h : cells x ⊆ core t) :
    ∃ (c : Bool) (i : ℕ) (hi : i<t c), x=deletion hb ht c i hi := by
  have hs := card_sdiff_add_card_eq_card h
  rw [core_size,ht.size,cells_size] at hs
  obtain ⟨⟨c,i,j⟩,he⟩ := Finset.card_eq_one.mp (show (core t \ cells x).card=1 by omega)
  have hmem : (c,i,j) ∈ core t \ cells x := by rw [he];simp
  obtain ⟨hcore,hnot⟩ := mem_sdiff.mp hmem
  rw [core_mem] at hcore
  have hl : i+j+1=t c := by
    by_contra hn
    have h' : (c,i,j+1) ∈ core t := (core_mem _ _ _ _).mpr (by omega)
    have h'' : (c,i,j+1) ∈ cells x := by
      by_contra hn'
      have h₁ := mem_sdiff.mpr ⟨h',hn'⟩
      rw [he] at h₁
      simp at h₁
    exact hnot (ferrers_shape x.property c i (j+1) i j h'' (by omega) (by omega))
  refine ⟨c,i,by omega,cells_unique ?_⟩
  rw [deleted_cells,hole,show t c-1-i=j by omega]
  ext z
  rw [mem_erase]
  constructor
  · intro hz
    exact ⟨fun eq => hnot (eq ▸ hz),h hz⟩
  · rintro ⟨hne,hz⟩
    by_contra hn
    have hh := mem_sdiff.mpr ⟨hz,hn⟩
    rw [he,mem_singleton] at hh
    exact hne hh

def Far (c : Bool) (i : ℕ) (d : Bool) (j : ℕ) := c≠d ∨ i+1<j ∨ j+1<i

theorem same_side_step (hb : Budget q r) (ht : Critical q r t) (hi : i<t c)
    (hj : j<t c) (lt : i<j) :
    ordinary (deletion hb ht c i hi) (deletion hb ht c j hj) ↔ j=i+1 := by
  have hd : dropAt t c c = t c-1 := by simp [dropAt]
  have h := cut_ordinary (dropAt t c) c i j lt (by omega)
  rw [hd] at h
  exact h

theorem deletion_extra (hb : Budget q r) (ht : Critical q r t) (hi : i<t c) (hj : j<t d) :
    let x := deletion hb ht c i hi
    let y := deletion hb ht d j hj
    join x y = core t ∧ ¬ordinary x y ↔ Far c i d j := by
  dsimp only
  constructor
  · rintro ⟨he,hn⟩
    by_cases eq : c=d
    · subst d
      by_cases ij : i=j
      · subst j
        have hh := congrArg Finset.card he
        rw [join,union_idempotent,cells_size,core_size,ht.size] at hh
        omega
      rcases Nat.lt_or_ge i j with hij|hij
      · rw [same_side_step hb ht hi hj hij] at hn
        exact Or.inr (Or.inl (by omega))
      · rw [ordinary_symm,same_side_step hb ht hj hi (by omega)] at hn
        exact Or.inr (Or.inr (by omega))
    · exact Or.inl eq
  intro hf
  unfold Far at hf
  constructor
  · have hn : hole t c i ≠ hole t d j := by
      intro e
      simp [hole] at e
      rcases hf with h|h|h
      · exact h e.1
      · omega
      · omega
    rw [join,deleted_cells,deleted_cells]
    ext z
    simp only [mem_union,mem_erase]
    by_cases e : z=hole t c i
    · subst z;simp [hn]
    · tauto
  · by_cases eq : c=d
    · subst d
      rcases hf with h|h|h
      · exact False.elim (h rfl)
      · rw [same_side_step hb ht hi hj (by omega)]
        omega
      · rw [ordinary_symm,same_side_step hb ht hj hi (by omega)]
        omega
    intro h
    have he : dropAt t c = dropAt t d := h.1
    have hc := congrFun he c
    simp [dropAt,eq] at hc
    omega

#print axioms deletion_recovers
#print axioms deletion_extra
end Stair

