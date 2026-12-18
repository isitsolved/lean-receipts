import SharpCore

/-! A bipartite spectrum witness with one exceptional vertex. -/
namespace DMatch.Spectrum
open Classical Graph Sharp
noncomputable section
set_option autoImplicit false

/-- The small side consists of 0,...,m-1. On the other side only vertex m
can miss any edges, and it keeps precisely the first d neighbours. -/
private def sparseGraph (m d q : Nat) : Graph (Fin (2*m+q)) where
  vs := List.finRange (2*m+q)
  uniq := (multi (2*m+q) id).uniq
  full := (multi (2*m+q) id).full
  E x y := (x.val < m ∧ m ≤ y.val ∧ (y.val ≠ m ∨ x.val < d)) ∨
           (y.val < m ∧ m ≤ x.val ∧ (x.val ≠ m ∨ y.val < d))
  sym := fun {_ _} h => h.symm
  irr := by intro x h; rcases h with h|h <;> omega

private theorem sparseDegrees {m d : Nat} (hd : 1 ≤ d) (dm : d ≤ m) (q : Nat) :
    let G := sparseGraph m d q
    G.Low allV d ∧ (∃ x, G.degree allV x = d) := by
  let G := sparseGraph m d q
  let pref : Nat → S (Fin (2*m+q)) := fun t x => x.val < t
  have size : G.c allV = 2*m+q := by rw [Graph.cardall]; exact List.length_finRange
  have first (t : Nat) (h : t ≤ 2*m+q) : G.c (pref t) = t := initial G h size
  have cd := first d (by omega)
  constructor
  · intro x _
    by_cases hx : x.val < m
    · -- Exactly the tail starting at k is adjacent to this small-side vertex.
      let k := if x.val < d then m else m+1
      have hk : k + d ≤ 2*m+q := by unfold k; split <;> omega
      have ck := first k (by omega)
      have ct := G.sumdiff (A:=allV) (B:=pref k) (fun _ _ => trivial)
      have inc : (allV ∖ₛ pref k) ⊑ G.nb allV x := by
        intro y hy
        have high : ¬ y.val < k := hy.2
        refine ⟨trivial,Or.inl ?_⟩
        change x.val < m ∧ m ≤ y.val ∧ (y.val ≠ m ∨ x.val < d)
        unfold k at high; split at high <;> omega
      exact Nat.le_trans (by omega) (G.mono inc)
    · -- Every large-side vertex sees at least the initial segment of size d.
      have inc : pref d ⊑ G.nb allV x := by
        intro y hy
        have h : y.val < d := hy
        exact ⟨trivial,Or.inr ⟨by omega,by omega,Or.inr h⟩⟩
      exact Nat.le_trans (Nat.le_of_eq cd.symm) (G.mono inc)
  · let z : Fin (2*m+q) := ⟨m,by omega⟩
    refine ⟨z,Eq.trans (G.exte (A:=G.nb allV z) (B:=pref d) ?_) cd⟩
    intro y
    change (True ∧ ((m < m ∧ m ≤ y.val ∧ (y.val ≠ m ∨ m < d)) ∨
                    (y.val < m ∧ m ≤ m ∧ (m ≠ m ∨ y.val < d)))) ↔ y.val < d
    simp only [true_and]; omega

/-- The first two positions of either side furnish a distinct same-side peer. -/
private theorem sparsePeer {m q : Nat} (hm : 2 ≤ m) (u : Fin (2*m+q)) :
    ∃ t : Fin (2*m+q), t ≠ u ∧ (t.val < m ↔ u.val < m) := by
  let i := if u.val < m then 0 else m
  have b : i+1 < 2*m+q ∧ (i < m ↔ u.val < m) ∧ (i+1 < m ↔ u.val < m) := by
    unfold i; split <;> omega
  by_cases h : u.val = i
  · refine ⟨⟨i+1,b.1⟩,?_,b.2.2⟩
    intro e; have : i+1 = u.val := congrArg Fin.val e; omega
  · exact ⟨⟨i,by omega⟩,fun e => h (congrArg Fin.val e.symm),b.2.1⟩

/-- For any deficiency q, every matching size m ≥ max d 2 occurs with
minimum degree exactly d, clique bound two and domination number two. -/
theorem sparse {m d : Nat} (hd : 1 ≤ d) (hm : 2 ≤ m) (dm : d ≤ m) (q : Nat) :
    ∃ G : Graph (Fin (2*m+q)), G.vs = List.finRange (2*m+q) ∧ G.Low allV d ∧
      (∃ x, G.degree allV x = d) ∧
      (∀ C : S (Fin (2*m+q)), (∀ ⦃x y⦄, C x → C y → x ≠ y → G.E x y) → G.c C ≤ 2) ∧
      (∃ x y, G.E x y ∧ G.Dom allV (two x y)) ∧
      (∃ P, G.Best allV P ∧ G.c P = 2*m) ∧
      (∃ D, G.Dom allV D ∧ G.c D = 2 ∧ ∀ A, G.Dom allV A → 2 ≤ G.c A) := by
  let G := sparseGraph m d q
  have cross : ∀ u v, G.E u v → (u.val < m ∧ m ≤ v.val) ∨ (v.val < m ∧ m ≤ u.val) := by
    intro u v h
    rcases h with h|h
    · exact Or.inl ⟨h.1,h.2.1⟩
    · exact Or.inr ⟨h.1,h.2.1⟩
  let x : Fin (2*m+q) := ⟨0,by omega⟩
  let y : Fin (2*m+q) := ⟨m+1,by omega⟩
  have hx : x.val < m := by change 0 < m; omega
  have hy : m < y.val := by change m < m+1; omega
  have xy : G.E x y := Or.inl ⟨hx,Nat.le_of_lt hy,Or.inr hd⟩
  have dom : G.Dom allV (two x y) := by
    intro t _
    by_cases h : t.val < m
    · exact ⟨y,Or.inr rfl,Or.inr (Or.inr ⟨h,Nat.le_of_lt hy,Or.inl (Ne.symm (Nat.ne_of_lt hy))⟩)⟩
    · exact ⟨x,Or.inl rfl,Or.inr (Or.inl ⟨hx,Nat.le_of_not_lt h,Or.inr hd⟩)⟩
  obtain ⟨low,hit⟩ := sparseDegrees hd dm q
  refine ⟨G,rfl,low,hit,?_,⟨x,y,xy,dom⟩,?_,⟨two x y,dom,G.twoc (G.ne xy),?_⟩⟩
  · intro C cl
    apply encodeBound G (fun t => if t.val < m then 0 else 1)
    · intro t _; split <;> omega
    · intro u v cu cv eq
      apply Classical.byContradiction; intro ne
      rcases cross u v (cl cu cv ne) with ⟨a,b⟩|⟨a,b⟩ <;>
        simp [a,Nat.not_lt.mpr b] at eq
  · -- With shift m+q, an edge meeting m can only be (0,m) when q=0.
    obtain ⟨P,hp,count⟩ := shift G m (m+q) (by omega) (by omega) (by
      intro u v h
      have := v.isLt
      refine Or.inl ⟨by omega,by omega,?_⟩
      change v.val ≠ m ∨ u.val < d
      omega)
    let K : S (Fin (2*m+q)) := fun u => u.val < m
    have size : G.c allV = 2*m+q := by rw [Graph.cardall]; exact List.length_finRange
    have card : G.c K = m := initial G (by omega) size
    have cover : ∀ u v, G.E u v → K u ∨ K v := by
      intro u v e
      exact (cross u v e).elim (fun a => Or.inl a.1) (fun a => Or.inr a.1)
    refine ⟨P,⟨hp,fun _ _ => trivial,?_⟩,count⟩
    intro Q hQ _
    have bound := coverBound G cover hQ
    rw [card] at bound
    rw [count]; exact bound
  · intro A hA
    obtain ⟨u,au,_⟩ := hA (x:=x) trivial
    obtain ⟨t,ne,same⟩ := sparsePeer hm u
    obtain ⟨v,av,sees⟩ := hA (x:=t) trivial
    refine G.ge2 av au ?_
    intro eq; subst v
    rcases sees with e|e
    · exact ne e
    · have h := cross u t e; omega

end
end DMatch.Spectrum
