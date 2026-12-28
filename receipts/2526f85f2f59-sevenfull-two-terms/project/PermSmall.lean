import PermSets

/-! The two small simple-permutation counts, by kernel evaluation
of concrete lists of permutations and a verified window test. -/
open Finset
namespace Blockwise

private def noWindow {n : ℕ} (π : P n) (k : ℕ) : Bool :=
  if h : k ≤ n then
    (List.finRange (n-k+1)).all fun i =>
      (List.finRange (n-k+1)).all fun j =>
        decide ((window h i).image π ≠ window h j)
  else true

private def testSimple {n : ℕ} (π : P n) : Bool :=
  (List.range n).all fun k => if 2 ≤ k then noWindow π k else true

private theorem noWindow_iff {n : ℕ} (π : P n) {k : ℕ} (h : k ≤ n) :
    noWindow π k = true ↔ π ∉ intervals n k := by
  simp [noWindow,h,intervals,hits,List.all_eq_true]

private theorem testSimple_iff {n : ℕ} (π : P n) : testSimple π = true ↔ Simple π := by
  simp only [testSimple,List.all_eq_true,List.mem_range]
  constructor
  · intro h k hk hkn
    have ht := h k hkn
    rw [if_pos hk] at ht
    exact (noWindow_iff π hkn.le).mp ht
  · intro h k hkn
    split
    · next hk => exact (noWindow_iff π hkn.le).mpr (h k hk hkn)
    · rfl

private theorem count_simple (n : ℕ) :
    (simples n).card = ((permsOfList (List.finRange n)).filter testSimple).length := by
  let L := (permsOfList (List.finRange n)).filter testSimple
  have hn : L.Nodup := List.Pairwise.filter _ (nodup_permsOfList (List.nodup_finRange n))
  have he : simples n = (⟨L,hn⟩ : Finset (P n)) := by
    ext π
    rw [mem_simples]
    change Simple π ↔ π ∈ L
    have hp : π ∈ permsOfList (List.finRange n) :=
      mem_permsOfList_of_mem (fun x _ => by simp)
    simp only [L,List.mem_filter,hp,true_and,testSimple_iff]
  rw [he]
  rfl

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

theorem simples4 : (simples 4).card = 2 := by
  rw [count_simple]
  decide +kernel

theorem simples5 : (simples 5).card = 6 := by
  rw [count_simple]
  decide +kernel

end Blockwise
#print axioms Blockwise.simples4
#print axioms Blockwise.simples5

