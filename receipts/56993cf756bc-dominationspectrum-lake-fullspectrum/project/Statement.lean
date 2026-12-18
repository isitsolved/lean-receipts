import Uniform

/-! Public statements on arbitrary symmetric, irreflexive relations on Fin n.
No graph-specific definitions occur in the final statements. -/
namespace DMatch
open Classical
noncomputable section
set_option autoImplicit false

theorem countFilter {α : Type} (L : List α) (P : α → Prop) :
    (L.filter (fun x => decide (P x))).length = Graph.num L P := by
  induction L with
  | nil => rfl
  | cons x l ih =>
    rw [List.filter_cons, Graph.num]; by_cases h : P x <;> simp [h,ih,Nat.add_comm]

/-- No clique of exactly p+2 distinct vertices. All predicates are expanded.
The witnesses include the attained minimum degree. -/
theorem cliqueUniform {n : Nat} (hn : 0 < n) (E : Fin n → Fin n → Prop)
    (sym : ∀ x y, E x y → E y x) (irr : ∀ x, ¬ E x x)
    (ni : ∀ x, ∃ y, E x y) (p : Nat) (hp : 0 < p)
    (free : ¬ ∃ C : List (Fin n), C.Nodup ∧ C.length = p+2 ∧
      ∀ x ∈ C, ∀ y ∈ C, x ≠ y → E x y) :
    ∃ (D : List (Fin n)) (M : List (Fin n × Fin n)) (δ : Nat),
      D.Nodup ∧ (∀ x, x ∈ D ∨ ∃ y ∈ D, E x y) ∧
      (∀ e ∈ M, E e.1 e.2) ∧ (M.flatMap (fun e => [e.1,e.2])).Nodup ∧
      (∀ x, δ ≤ ((List.finRange n).filter (fun y => decide (E x y))).length) ∧
      (∃ x, ((List.finRange n).filter (fun y => decide (E x y))).length = δ) ∧
      D.length + (δ + (δ+p-1)/p)/2 ≤ M.length + 2 := by
  have nd : (List.finRange n).Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt eq
    rw [List.getElem_finRange, List.getElem_finRange] at eq
    have ij : i = j := congrArg Fin.val eq
    omega
  have full : ∀ x : Fin n, x ∈ List.finRange n := by
    intro x; apply List.mem_iff_getElem.mpr
    refine ⟨x.val,by rw [List.length_finRange]; exact x.isLt,?_⟩
    rw [List.getElem_finRange]; rfl
  let G : Graph (Fin n) := ⟨List.finRange n,nd,full,E,sym,irr⟩
  have ex : ∃ x : Fin n, allV x := ⟨⟨0,hn⟩,trivial⟩
  have cap : G.CapClique allV (p+1) := by
    intro C _ c
    apply Nat.le_of_not_gt; intro big
    obtain ⟨A,i,sz⟩ := G.pick (A:=C) (k:=p+2) big
    let W := (List.finRange n).filter (fun x => decide (A x))
    have mem : ∀ x, x ∈ W ↔ A x := by intro t; simp [W,List.mem_filter,full t]
    have len : W.length = G.c A := countFilter _ A
    apply free
    exact ⟨W,List.Pairwise.filter _ nd,len.trans sz,
      fun u a v b => c (i ((mem u).mp a)) (i ((mem v).mp b))⟩
  obtain ⟨J,M,h,m,c⟩ := G.uniform ex ni hp cap
  obtain ⟨lo,x,dx⟩ := G.minimum ex
  have deg : ∀ t, ((List.finRange n).filter (fun y => decide (E t y))).length = G.degree allV t := by
    intro t; rw [countFilter]
    have h' : G.nb allV t = E t := by funext y; change (True ∧ E t y) = E t y; simp
    unfold Graph.degree; rw [h']; rfl
  let D := (List.finRange n).filter (fun t => decide (J t))
  have mem : ∀ t, t ∈ D ↔ J t := by intro t; simp [D,List.mem_filter,full t]
  refine ⟨D,M,G.minDegree,List.Pairwise.filter _ nd,?_,m.1,m.2,?_,⟨x,(deg x).trans dx⟩,?_⟩
  · intro t
    obtain ⟨w,jw,p⟩ := h (x:=t) trivial
    rcases p with rfl | e
    · exact Or.inl ((mem _).mpr jw)
    · exact Or.inr ⟨w,(mem w).mpr jw,G.sym e⟩
  · intro t; rw [deg]; exact lo trivial
  · have len : D.length = G.c J := countFilter _ J
    rw [len]; exact c

end
end DMatch
