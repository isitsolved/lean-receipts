import WallisEncoding
import Mathlib.Tactic

namespace WallisEncoding
open Finset WallisGap
open scoped Classical

private def containing {n : ℕ} (m : ℕ) (i : Fin n) : Finset (SubsetOfSize n m) :=
  univ.filter fun a => i ∈ a.val

private lemma uniform_containing {n m : ℕ} (i j : Fin n) :
    (containing m i).card = (containing m j).card := by
  let f := Equiv.swap i j
  let e : SubsetOfSize n m ≃ SubsetOfSize n m := f.finsetCongr.subtypeEquiv
    (fun a => by simp [Equiv.finsetCongr_apply])
  have he (a : SubsetOfSize n m) : j ∈ (e a).val ↔ i ∈ a.val := by
    change j ∈ a.val.map f.toEmbedding ↔ _
    simp [Finset.mem_map_equiv, f]
  simp only [containing, card_filter]
  simpa only [he] using e.sum_comp (fun a => if j ∈ a.val then (1:ℕ) else 0)

/-- Each point has the same inclusion probability in an m-subset, including at m=0. -/
private lemma incidence {n m : ℕ} (i : Fin n) :
    n * (containing m i).card = m * Fintype.card (SubsetOfSize n m) := by
  calc
    _ = ∑ _j : Fin n, (containing m i).card := by simp
    _ = ∑ j : Fin n, (containing m j).card := by
      apply sum_congr rfl
      intro j _
      exact uniform_containing i j
    _ = ∑ a : SubsetOfSize n m, ∑ j : Fin n, if j ∈ a.val then 1 else 0 := by
      simp only [containing,card_filter]
      rw [sum_comm]
    _ = ∑ _a : SubsetOfSize n m, m := by
      apply sum_congr rfl
      intro a _
      simpa using a.property
    _ = _ := by simp [mul_comm]

private def hits {n : ℕ} (m : ℕ) (T : Finset (Fin n)) : Finset (SubsetOfSize n m) :=
  univ.filter fun b => ∃ i ∈ T, i ∈ b.val

private lemma hit_bound {n m : ℕ} (T : Finset (Fin n)) :
    n * (hits m T).card ≤ T.card * (m * Fintype.card (SubsetOfSize n m)) := by
  have eq : hits m T = T.biUnion (containing m) := by
    ext b
    simp [hits,containing]
  rw [eq]
  calc
    _ ≤ n * ∑ i ∈ T, (containing m i).card := Nat.mul_le_mul_left _ card_biUnion_le
    _ = _ := by simp [mul_sum,incidence]

private noncomputable def neighbours {n : ℕ} (m : ℕ) (i : Fin n) : Finset (Fin n) :=
  univ.filter fun j => near m i j

private lemma near_count {n m : ℕ} (i : Fin n) :
    (neighbours m i).card ≤ 2*m+1 := by
  calc
    _ ≤ (Icc (i.val-m) (i.val+m)).card := by
      apply card_le_card_of_injOn Fin.val _ (Fin.val_injective.injOn)
      intro j hj
      obtain ⟨a,b⟩ := (mem_filter.mp hj).2
      exact mem_Icc.mpr ⟨by omega,b⟩
    _ ≤ _ := by rw [Nat.card_Icc]; omega

private lemma near_target {n m : ℕ} (a : SubsetOfSize n m) :
    n * (univ.filter (fun b : SubsetOfSize n m => ¬ Separated a b)).card ≤
      (m*m*(2*m+1))*Fintype.card (SubsetOfSize n m) := by
  let T := a.val.biUnion (neighbours m)
  have hT : T.card ≤ m*(2*m+1) := by
    calc
      _ ≤ ∑ i ∈ a.val, (neighbours m i).card := card_biUnion_le
      _ ≤ ∑ _i ∈ a.val, (2*m+1) := sum_le_sum fun i _ => near_count i
      _ = _ := by simp [a.property]
  have eq : univ.filter (fun b : SubsetOfSize n m => ¬ Separated a b) = hits m T := by
    ext b
    simp only [hits, T, neighbours, mem_filter, mem_univ, true_and, mem_biUnion]
    unfold Separated
    push_neg
    constructor
    · rintro ⟨i,hi,j,hj,hn⟩
      exact ⟨j,⟨i,hi,hn⟩,hj⟩
    · rintro ⟨j,⟨i,hi,hn⟩,hj⟩
      exact ⟨i,hi,j,hj,hn⟩
  rw [eq]
  calc
    _ ≤ _ := hit_bound T
    _ ≤ (m*(2*m+1)) * (m*Fintype.card (SubsetOfSize n m)) := Nat.mul_le_mul_right _ hT
    _ = _ := by ring

private lemma product_count {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (p : α × β × γ → Prop) [DecidablePred p] :
    (univ.filter p).card =
      ∑ a : α, ∑ b : β, (univ.filter fun c : γ => p (a,b,c)).card := by
  simp only [card_filter, Fintype.sum_prod_type]

/-- Union bound for a close pair among the two exceptional m-subsets. -/
theorem bad_separated_bound (n m : ℕ) :
    n * (univ.filter (fun c : Code n m => ¬ Separated c.1 c.2.1)).card ≤
      m*m*(2*m+1) * Fintype.card (Code n m) := by
  let N := Fintype.card (SubsetOfSize n m)
  let M := Fintype.card (Equiv.Perm (Fin m))
  let L := m*m*(2*m+1)
  have inner (a : SubsetOfSize n m) :
      (∑ b : SubsetOfSize n m, (univ.filter fun _ : Equiv.Perm (Fin m) =>
        ¬Separated a b).card) = (univ.filter (fun b => ¬Separated a b)).card * M := by
    rw [card_filter, sum_mul]
    apply sum_congr rfl
    intro b _
    by_cases hb : Separated a b <;> simp [hb,M]
  erw [product_count (fun c : Code n m => ¬ Separated c.1 c.2.1)]
  simp only [inner, mul_sum]
  calc
    _ ≤ ∑ _a : SubsetOfSize n m, (L*N)*M := by
      apply sum_le_sum
      intro a _
      simpa only [← mul_assoc] using Nat.mul_le_mul_right M (near_target a)
    _ = _ := by simp [L,N,M,Code,Fintype.card_prod]; ring

private lemma bad_point {n m : ℕ} (a b : SubsetOfSize n m) :
    (univ.filter (fun u : Fin n => ¬ DisjointTriple (a,b,u))).card ≤
      (if ¬Disjoint a.val b.val then 1 else 0)*n + 2*m := by
  by_cases h : Disjoint a.val b.val
  · have eq : univ.filter (fun u : Fin n => ¬ DisjointTriple (a,b,u)) = a.val ∪ b.val := by
      ext u
      by_cases hu : u ∈ a.val <;> simp [DisjointTriple,h,hu]
    rw [eq]
    simpa [h,a.property,b.property,two_mul] using card_union_le a.val b.val
  · simp [DisjointTriple,h]

private lemma overlap_target {n m : ℕ} (a : SubsetOfSize n m) :
    n * (univ.filter (fun b : SubsetOfSize n m => ¬ Disjoint a.val b.val)).card ≤
      m * (m * Fintype.card (SubsetOfSize n m)) := by
  have eq : univ.filter (fun b : SubsetOfSize n m => ¬ Disjoint a.val b.val) = hits m a.val := by
    ext b
    simp [hits,Finset.not_disjoint_iff]
  rw [eq]
  simpa only [a.property] using hit_bound (m := m) a.val

/-- Union bound for intersection of the two m-subsets or membership of the mark in either. -/
theorem bad_triple_bound (n m : ℕ) :
    n * (univ.filter (fun t : Triple n m => ¬ DisjointTriple t)).card ≤
      (m*m+2*m) * Fintype.card (Triple n m) := by
  let N := Fintype.card (SubsetOfSize n m)
  have inner (a : SubsetOfSize n m) :
      ∑ b : SubsetOfSize n m, (univ.filter (fun u : Fin n => ¬DisjointTriple (a,b,u))).card ≤
      (m*m+2*m)*N := by
    calc
      _ ≤ ∑ b : SubsetOfSize n m, ((if ¬Disjoint a.val b.val then 1 else 0)*n + 2*m) :=
        sum_le_sum fun b _ => bad_point a b
      _ = n * (univ.filter (fun b : SubsetOfSize n m => ¬Disjoint a.val b.val)).card + N*(2*m) := by
        rw [sum_add_distrib, ←sum_mul, sum_boole]
        simp [N, mul_comm]
      _ ≤ (m*(m*N))+N*(2*m) := Nat.add_le_add_right (overlap_target a) _
      _ = _ := by ring
  erw [product_count (fun t : Triple n m => ¬ DisjointTriple t),mul_sum]
  calc
    _ ≤ ∑ _a : SubsetOfSize n m, n*((m*m+2*m)*N) := by
      apply sum_le_sum
      intro a _
      exact Nat.mul_le_mul_left n (inner a)
    _ = _ := by simp [N,Triple,Fintype.card_prod]; ring

#print axioms bad_separated_bound
#print axioms bad_triple_bound

end WallisEncoding
