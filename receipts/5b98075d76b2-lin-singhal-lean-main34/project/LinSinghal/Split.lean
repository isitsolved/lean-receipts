import LinSinghal.Box
/-!
# Splitting a certificate along the enumeration tree
-/
namespace LS

theorem all_flatMap' {α β : Type} (l : List α) (g : α → List β) (p : β → Bool) :
    (l.flatMap g).all p = l.all (fun a => (g a).all p) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, List.all_append, ih]

theorem all_seqsAux_split (d m : Nat) (D : List Nat) (f : List Nat → Bool) :
    ∀ (j k : Nat) (pre : List Nat),
      (seqsAux d m D (j + k) pre).all f = (seqsAux d m D j pre).all (fun p => (seqsAux d m D k p).all f) := by
  intro j
  induction j with
  | zero => intro k pre; simp [seqsAux]
  | succ j ih =>
    intro k pre
    rw [show j + 1 + k = (j + k) + 1 by omega]
    simp only [seqsAux, all_flatMap']
    congr 1
    funext v
    exact ih k _

theorem seqs_split (d m : Nat) (D : List Nat) (f : List Nat → Bool) (j k : Nat)
    (h : D.length - 1 = j + k) :
    (seqs d m D).all f = (seqsAux d m D j [1]).all (fun p => (seqsAux d m D k p).all f) := by
  unfold seqs; rw [h]; exact all_seqsAux_split d m D f j k [1]

end LS
