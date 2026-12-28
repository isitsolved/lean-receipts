import InternalPairs
import Mathlib.Data.List.Dedup

/-! Constructing a valid simple edge list from a symmetric zero-diagonal
0-1 matrix. The degree is proved equal to the corresponding row sum. -/

namespace Prizmic.Construct

def rowSum (n : ℕ) (f : ℕ → ℕ) := ((List.range n).map f).sum

def encode (n : ℕ) (A : ℕ → ℕ → ℕ) : Edges :=
  (((List.range n).flatMap fun x => (List.range n).map fun y => (x,y)).filter
    fun p => decide (p.1 < p.2 ∧ A p.1 p.2 = 1)).dedup

theorem encode_mem {n x y : ℕ} {A : ℕ → ℕ → ℕ} :
    (x,y) ∈ encode n A ↔ x < y ∧ y < n ∧ A x y = 1 := by
  simp [encode,List.mem_flatMap]
  omega

theorem ordered (n : ℕ) (A : ℕ → ℕ → ℕ) :
    ∀ p ∈ encode n A, p.1 < p.2 ∧ p.2 < n := by
  rintro ⟨x,y⟩ h
  exact ⟨(encode_mem.mp h).1,(encode_mem.mp h).2.1⟩

theorem simple (n : ℕ) (A : ℕ → ℕ → ℕ) : (encode n A).Nodup :=
  List.nodup_dedup _

def neighbors (E : Edges) (v : ℕ) :=
  (E.filter fun p => p.1 == v || p.2 == v).map fun p => if p.1 = v then p.2 else p.1

theorem neighbors_nodup {n : ℕ} {E : Edges} (v : ℕ) (h : E.Nodup)
    (he : ∀ p ∈ E, p.1 < p.2 ∧ p.2 < n) :
    (neighbors E v).Nodup := by
  apply List.Nodup.map_on _ (List.Pairwise.filter _ h)
  rintro ⟨a,b⟩ hab ⟨x,y⟩ hxy hh
  obtain ⟨hab,ha⟩ := List.mem_filter.mp hab
  obtain ⟨hxy,hx⟩ := List.mem_filter.mp hxy
  have h₁ : a < b := (he _ hab).1
  have h₂ : x < y := (he _ hxy).1
  simp only [Bool.or_eq_true,beq_iff_eq,Prod.mk.injEq] at ha hx hh ⊢
  split_ifs at hh <;> omega

theorem neighbors_mem {E : Edges} {x y : ℕ} :
    y ∈ neighbors E x ↔ (x,y) ∈ E ∨ (y,x) ∈ E := by
  constructor
  · intro hm
    obtain ⟨⟨a,b⟩,h,h'⟩ := List.mem_map.mp hm
    obtain ⟨h,he⟩ := List.mem_filter.mp h
    simp only [Bool.or_eq_true,beq_iff_eq] at he h'
    split at h'
    · next hax => left; rwa [← hax,← h']
    · next hax =>
      have hb : b=x := he.resolve_left hax
      right; rwa [← hb,← h']
  · rintro (h|h)
    · exact List.mem_map.mpr ⟨(x,y),List.mem_filter.mpr ⟨h,by simp⟩,by simp⟩
    · exact List.mem_map.mpr ⟨(y,x),List.mem_filter.mpr ⟨h,by simp⟩,
        by by_cases he : y=x <;> simp [he]⟩

theorem same_length {α : Type} {s t : List α}
    (hs : s.Nodup) (ht : t.Nodup) (h : ∀ a, a ∈ s ↔ a ∈ t) :
    s.length = t.length := by
  exact Nat.le_antisymm (List.subperm_of_subset hs (fun x hx => (h x).mp hx)).length_le
    (List.subperm_of_subset ht (fun x hx => (h x).mpr hx)).length_le

theorem degree_encode {n x : ℕ} {A : ℕ → ℕ → ℕ} (hx : x < n)
    (diag : A x x = 0) (symm : ∀ y < n, A x y = A y x)
    (bit : ∀ y < n, A x y ≤ 1) : degree (encode n A) x = rowSum n (A x) := by
  let N := (List.range n).filter fun y => A x y == 1
  have he : (neighbors (encode n A) x).length = N.length := by
    refine same_length (neighbors_nodup x (simple _ _) (ordered _ _))
      (List.Pairwise.filter _ List.nodup_range) ?_
    intro y
    simp only [neighbors_mem,encode_mem,N,List.mem_filter,List.mem_range,beq_iff_eq]
    by_cases hy : y < n
    · rw [← symm y hy]
      by_cases he : x=y
      · subst y; simp [diag]
      · omega
    · omega
  rw [neighbors,List.length_map] at he
  have hN : ∀ vs : List ℕ, (∀ y ∈ vs, y < n) →
      (vs.filter fun y => A x y == 1).length = (vs.map (A x)).sum := by
    intro vs
    induction vs with
    | nil => exact fun _ => rfl
    | cons y vs ih =>
      intro h
      specialize ih (fun z hz => h z (by simp [hz]))
      have hy := bit y (h y (by simp))
      simp only [List.filter_cons,beq_iff_eq,List.map_cons,List.sum_cons]
      split
      · simp only [List.length_cons]; omega
      · omega
  exact he.trans (hN (List.range n) (fun _ h => List.mem_range.mp h))

end Prizmic.Construct

#print axioms Prizmic.Construct.degree_encode

