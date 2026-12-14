import Cert
set_option autoImplicit false
namespace Trip.A486
def basepath : Start → Word
 | .z => K
 | .a => K++[true,true,false]
 | .b => K++X++[true,true,false]
theorem initPath (i : Start) : run (basepath i) root = seed i := by cases i <;> rfl
theorem lower (n : Nat) (hn : 7 ≤ n) : joint n seed ≤ M f (n+10) := by
  rw [← best_M]
  have h (i : Start) : best f (n-age i) (seed i) ≤ best f (n+10) root := by
    have e : (basepath i).length = 10 + age i := by cases i <;> decide
    have a : age i ≤ 7 := by cases i <;> decide
    rw [← initPath,show n-age i = n+10-(basepath i).length by omega]
    exact subword _ _ _ (by omega)
  exact Nat.max_le.mpr ⟨h .z,Nat.max_le.mpr ⟨h .a,h .b⟩⟩
def atLevel (k m : Nat) (L : List V) := ∀ v ∈ L, best f k v ≤ m
def jumps (L : List V) : List V → List (Nat × Nat) → Bool
 | [],_ => true
 | _::_,[] => false
 | v::vs,(i,j)::is =>
    match L[i]?,L[j]? with
    | some x,some y => leq (F false v) x && leq (F true v) y && jumps L vs is
    | _,_ => false
theorem level {k m : Nat} {L S : List V} {W : List (Nat × Nat)}
    (h : atLevel k m L) (e : jumps L S W = true) : atLevel (k+1) m S := by
  induction S generalizing W with
  | nil => simp [atLevel]
  | cons v vs ih =>
    cases W with
    | nil => simp [jumps] at e
    | cons ij ws =>
      obtain ⟨i,j⟩ := ij
      simp only [jumps] at e
      split at e
      · rename_i x y hx hy
        simp only [Bool.and_eq_true,leq_spec] at e
        intro u hu
        rcases List.mem_cons.mp hu with rfl|a
        · exact Nat.max_le.mpr ⟨Nat.le_trans (best_mono _ _ e.1.1) (h _ (List.mem_of_getElem? hx)),
            Nat.le_trans (best_mono _ _ e.1.2) (h _ (List.mem_of_getElem? hy))⟩
        · exact ih e.2 u a
      · contradiction
def matchesSeed (p : Item) (v : V) := weight p == 29 && hit p seed == v
theorem last {L : List V} {W : List Item} (k : Nat)
    (e : W.map (fun p => hit p seed) = L)
    (hw : W.all (fun p => weight p == 29) = true) : atLevel k (joint (k+29) seed) L := by
  subst L
  intro v hv
  obtain ⟨⟨j,w⟩,hp,rfl⟩ := List.mem_map.mp hv
  have E := List.all_eq_true.mp hw _ hp
  simp only [weight,beq_iff_eq] at E
  have h := prefix_le w (seed j) k
  rw [show k+w.length = k+29-age j by omega] at h
  exact Nat.le_trans h (member j _ _)
end Trip.A486
