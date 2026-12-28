import SmallScan
import EncodeGraph
import ClassSize

/-! Integer data of every candidate graph. Threshold d counts vertices
of degree at least d. Its outgoing edges form the cut after d-1. -/

noncomputable section
namespace Prizmic.Small

structure Instance where
  s : Spec
  E : Edges
  valid : Valid s.n s.m E
  npos : 2 ≤ s.n
  nbound : s.n ≤ 34
  rpos : 6 ≤ s.R
  budget : 1000 * totalCost s.R (ends E) ≤ s.cap

namespace Instance
variable (G : Instance)

def part (d : ℕ) := (List.range G.s.n).filter fun v => decide (d ≤ degree G.E v)
def num (d : ℕ) := (G.part d).length
def vol (d : ℕ) := volume (G.part d) G.E
def cut (d : ℕ) := boundary (G.part d) G.E
def mult (d : ℕ) := (degreeClass G.s.n d G.E).length

theorem part_mem {v : ℕ} (hv : v < G.s.n) (d : ℕ) :
    v ∈ G.part d ↔ d ≤ degree G.E v := by simp [part,hv]

theorem part_index {v d : ℕ} (hv : v ∈ G.part d) : v < G.s.n :=
  List.mem_range.mp (List.mem_filter.mp hv).1

theorem degree_pos {v : ℕ} (hv : v < G.s.n) : 0 < degree G.E v := by
  by_contra! h
  have other : ∀ y < G.s.n, v = y := by
    intro y hy
    have w := G.valid.2.2.2 v hv y hy
    have ht : ∀ a b, Walk G.E a b → (v=a ↔ v=b) := by
      intro a b hwalk
      induction hwalk with
      | refl => exact Iff.rfl
      | rev _ ih => exact ih.symm
      | join _ _ ih jh => exact ih.trans jh
      | @edge x y he =>
        have hp : (degree G.E x,degree G.E y) ∈ ends G.E :=
          List.mem_map.mpr ⟨(x,y),he,rfl⟩
        obtain ⟨h₁,h₂⟩ := ends_positive hp
        dsimp only at h₁ h₂
        constructor
        · rintro rfl; omega
        · rintro rfl; omega
    exact (ht _ _ w).mp rfl
  have hn := G.npos
  have h₁ := other 0 (by omega)
  have h₂ := other 1 (by omega)
  omega

theorem degree_le (v : ℕ) : degree G.E v ≤ G.s.n := by
  have hsub : Construct.neighbors G.E v ⊆ List.range G.s.n := by
    intro y hy
    rcases Construct.neighbors_mem.mp hy with h|h
    · exact List.mem_range.mpr (G.valid.2.2.1 _ h).2
    · obtain ⟨hx,hv⟩ := G.valid.2.2.1 _ h
      exact List.mem_range.mpr (Nat.lt_trans hx hv)
  have hh := (List.subperm_of_subset
    (Construct.neighbors_nodup v G.valid.2.1 G.valid.2.2.1) hsub).length_le
  simpa only [Construct.neighbors,List.length_map,List.length_range] using hh

theorem mult_pos {v : ℕ} (hv : v < G.s.n) : 0 < G.mult (degree G.E v) :=
  List.length_pos_of_mem ((degreeClass_mem hv).mpr rfl)

theorem initial : G.num 1 = G.s.n ∧ G.vol 1 = 2*G.s.m ∧ G.cut 1 = 0 := by
  have he : G.part 1 = List.range G.s.n := by
    apply List.filter_eq_self.mpr
    intro v hv
    exact decide_eq_true (G.degree_pos (List.mem_range.mp hv))
  unfold num vol cut
  rw [he,List.length_range,handshake G.valid.2.2.1,G.valid.1]
  have h : ∀ es : Edges, (∀ p ∈ es, p.1 < p.2 ∧ p.2 < G.s.n) →
      boundary (List.range G.s.n) es = 0 := by
    intro es
    induction es with
    | nil => exact fun _ => rfl
    | cons p es ih =>
      intro h
      obtain ⟨x,y⟩ := p
      obtain ⟨hxy,hy⟩ : x < y ∧ y < G.s.n := h (x,y) (by simp)
      simp [boundary,hy,Nat.lt_trans hxy hy,ih (fun _ h' => h _ (by simp [h']))]
  exact ⟨rfl,rfl,h _ G.valid.2.2.1⟩

theorem split_data (d : ℕ) :
    G.num d = G.mult d + G.num (d+1) ∧ G.vol d = d*G.mult d + G.vol (d+1) := by
  unfold num mult degreeClass vol part low volume
  simp only [Nat.add_sub_cancel]
  generalize List.range G.s.n = vs
  induction vs with
  | nil => simp
  | cons v vs ih =>
    rcases lt_trichotomy (degree G.E v) d with h|h|h
    · have h₁ : ¬d ≤ degree G.E v := by omega
      have h₂ : ¬d+1 ≤ degree G.E v := by omega
      simpa only [List.filter_cons,decide_eq_true_eq,beq_iff_eq,if_neg h₁,if_neg h₂,if_neg h.ne] using ih
    · simp only [List.filter_cons,decide_eq_true_eq,beq_iff_eq] at ih ⊢
      rw [if_pos (by omega : d ≤ degree G.E v),if_pos h,
        if_neg (by omega : ¬d+1 ≤ degree G.E v)]
      simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.mul_succ]
      omega
    · have h₁ : d ≤ degree G.E v := by omega
      have h₂ : d+1 ≤ degree G.E v := by omega
      simp only [List.filter_cons,decide_eq_true_eq,beq_iff_eq,
        if_pos h₁,if_pos h₂,if_neg h.ne',List.length_cons,List.map_cons,List.sum_cons] at ih ⊢
      omega

theorem mean_bound (d : ℕ) : d*G.num d ≤ G.vol d := by
  have h : ∀ vs : List ℕ, (∀ v ∈ vs, d ≤ degree G.E v) →
      d*vs.length ≤ volume vs G.E := by
    intro vs
    induction vs with
    | nil => simp
    | cons v vs ih =>
      intro hm
      specialize ih (fun x hx => hm x (by simp [hx]))
      rw [List.length_cons,Nat.mul_succ]
      change _ ≤ degree G.E v + volume vs G.E
      have := hm v (by simp)
      omega
  exact h (G.part d) (fun _ hv => (G.part_mem (G.part_index hv) d).mp hv)

theorem cut_parity (d : ℕ) : G.cut d % 2 = G.vol d % 2 :=
  (boundary_parity (S:=G.part d) (List.Pairwise.filter _ List.nodup_range)
    G.valid.2.2.1).symm

theorem cut_empty (d : ℕ) (h : G.num d = 0) : G.cut d = 0 := by
  have he : G.part d = [] := List.length_eq_zero_iff.mp h
  unfold cut
  rw [he]
  generalize G.E = es
  induction es with
  | nil => rfl
  | cons p es ih => obtain ⟨x,y⟩ := p; simp [boundary,ih]

theorem cut_pos (d : ℕ) (hm : G.num d ≠ 0) (hn : G.num d ≠ G.s.n) :
    0 < G.cut d := by
  obtain ⟨v,hv⟩ := List.exists_mem_of_length_pos
    (show 0 < (G.part d).length from Nat.pos_of_ne_zero hm)
  apply Nat.pos_of_ne_zero
  intro h
  have hf : G.part d = List.range G.s.n := by
    apply List.filter_eq_self.mpr
    intro x hx
    have hx' := List.mem_range.mp hx
    have hw := G.valid.2.2.2 v (G.part_index hv) x hx'
    have hmem := (no_boundary_walk (S:=G.part d) h hw).mp hv
    exact decide_eq_true ((G.part_mem hx' d).mp hmem)
  exact hn (by unfold num; rw [hf,List.length_range])

theorem cut_capacity (d : ℕ) :
    G.vol d - G.num d*(G.num d-1) ≤ G.cut d := by
  have h₁ := internal_capacity (G.part d) G.valid.2.2.1 G.valid.2.1
  have h₂ := volume_formula (S:=G.part d) (List.Pairwise.filter _ List.nodup_range)
    G.valid.2.2.1
  unfold vol num cut
  omega

theorem cut_missing (d : ℕ) (h : G.mult d = 0) : G.cut d = G.cut (d+1) := by
  have he : G.part d = G.part (d+1) := by
    apply List.filter_congr
    intro v hv
    have hn : degree G.E v ≠ d := by
      intro ht
      have := G.mult_pos (List.mem_range.mp hv)
      rw [ht,h] at this
      omega
    simp only [decide_eq_decide]
    omega
  unfold cut
  rw [he]

theorem cut_class (d : ℕ) :
    G.mult d*d - G.mult d*(G.mult d-1) - G.cut d ≤ G.cut (d+1) := by
  let S := degreeClass G.s.n d G.E
  have h₁ := internal_capacity S G.valid.2.2.1 G.valid.2.1
  have h₂ := volume_formula (S:=S) (List.Pairwise.filter _ List.nodup_range) G.valid.2.2.1
  have h₃ : volume S G.E = d*S.length := degreeClass_volume _ _ _
  have hl : ∀ es : Edges, (∀ p ∈ es, p.1 < p.2 ∧ p.2 < G.s.n) →
      boundary S es ≤ boundary (G.part d) es + boundary (G.part (d+1)) es := by
    intro es
    induction es with
    | nil => exact fun _ => le_rfl
    | cons p es ih =>
      intro h
      obtain ⟨x,y⟩ := p
      obtain ⟨hxy,hy⟩ : x < y ∧ y < G.s.n := h (x,y) (by simp)
      have hx := Nat.lt_trans hxy hy
      specialize ih (fun _ hm => h _ (by simp [hm]))
      have hsx : x ∈ S ↔ degree G.E x=d := degreeClass_mem hx
      have hsy : y ∈ S ↔ degree G.E y=d := degreeClass_mem hy
      simp only [boundary,hsx,hsy,G.part_mem hx,G.part_mem hy]
      split_ifs <;> omega
  specialize hl G.E G.valid.2.2.1
  unfold cut
  change S.length*d-S.length*(S.length-1)-_ ≤ _
  rw [Nat.mul_comm S.length d]
  omega

end Instance
end Prizmic.Small
end

#print axioms Prizmic.Small.Instance.cut_class

