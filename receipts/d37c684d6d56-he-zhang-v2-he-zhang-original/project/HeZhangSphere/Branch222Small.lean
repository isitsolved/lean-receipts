import HeZhangSphere.Branch222Cap
import HeZhangSphere.DualTriangles

namespace HeZhang.FacialMap.Sphere.Branch222
variable {n : ℕ} {G : Map n}

private theorem four_ring (q : Face G) (sq : q.val.length = 4) :
    ∃ (v : Fin 4 → Fin n) (f : Fin 4 → Face G), Function.Injective f ∧
      (∀ i, q ≠ f i) ∧ ∀ i, v i ∈ q.val ∧ v i ∈ (f i).val ∧ v (i+1) ∈ (f i).val := by
  classical
  have unpack {α : Type} (l : List α) (le : l.length = 4) : ∃ a b c d, l = [a,b,c,d] := by
    obtain ⟨a,t,rfl⟩ := List.exists_cons_of_ne_nil (l := l) (fun e => by simp [e] at le)
    obtain ⟨b,t,rfl⟩ := List.exists_cons_of_ne_nil (l := t) (fun e => by simp [e] at le)
    obtain ⟨c,d,rfl⟩ := List.length_eq_two.mp (show t.length = 2 by simpa using le)
    exact ⟨_,_,_,_,rfl⟩
  obtain ⟨a,b,c,d,ring⟩ := unpack q.val sq
  let v : Fin 4 → Fin n := ![a,b,c,d]
  have nd := (G.facial _ (List.mem_toFinset.mp q.property)).1
  rw [ring] at nd
  simp only [List.nodup_cons,List.mem_cons,List.mem_singleton,not_or] at nd
  have vi : Function.Injective v := by
    intro i j eq
    fin_cases i <;> fin_cases j <;> simp_all [v,ne_comm]
  have boundary (i : Fin 4) : (v i,v (i+1)) ∈ darts q.val := by
    rw [ring]; fin_cases i <;> simp [v,darts,List.rotateLeft]
  let D (i : Fin 4) : Dart G := ⟨(v i,v (i+1)),List.mem_toFinset.mpr (List.mem_flatMap.mpr
    ⟨q.val,List.mem_toFinset.mp q.property,boundary i⟩)⟩
  let f (i : Fin 4) := faceOf G (reverseDart G (D i))
  let E (i : Fin 4) := undirected (D i)
  have pair (i) : (E i).val.val = edge (v i) (v (i+1)) := edge_pair _
  have sides' (i) : sides (E i) = {q,f i} := by rw [show E i = _ from rfl,dart_sides,(faceOf_eq G).mpr (boundary i)]
  have inject : Function.Injective f := by
    intro i j eq
    have e := sides_injective ((sides' i).trans ((congrArg (fun t : Face G => ({q,t} : Finset (Face G))) eq).trans (sides' j).symm))
    have z := (pair i).symm.trans ((congrArg (fun t : Edge G => t.val.val) e).trans (pair j))
    unfold edge at z
    split at z <;> split at z <;> simp only [Prod.mk.injEq] at z
    all_goals first | exact vi z.1 | (obtain ⟨h,k⟩ := z; have h' := vi h; have k' := vi k; omega)
  obtain ⟨col,proper⟩ := face_three_color G
  have neq (i) : q ≠ f i := by
    intro eq
    have single := sides' i
    rw [←eq,Finset.insert_eq_of_mem (Finset.mem_singleton_self _)] at single
    have a : left G (E i) ∈ sides (E i) := by simp [sides]
    have b : right G (E i) ∈ sides (E i) := by simp [sides]
    rw [single,Finset.mem_singleton] at a b
    exact proper (E i) (congrArg col (a.trans b.symm))
  refine ⟨v,f,inject,neq,fun i => ?_⟩
  have on := dart_ends ((faceOf_eq G (d := reverseDart G (D i))).mp (rfl : faceOf G _ = f i))
  exact ⟨(dart_ends (boundary i)).1,on.2,on.1⟩

private theorem one_nonsquare {X : List (List (Fin n))} (q : squares X = 2) (small : X.length ≤ 3)
    {f g} (fx : f ∈ X) (gx : g ∈ X) (fg : f ≠ g) : f.length = 4 ∨ g.length = 4 := by
  let rest := X.filter (fun t => !(t.length == 4))
  have le : rest.length ≤ 1 := by
    have h := (List.filter_append_perm (fun t : List (Fin n) => t.length == 4) X).length_eq
    simp only [List.length_append,←List.countP_eq_length_filter] at h
    unfold squares at q; unfold rest; rw [←List.countP_eq_length_filter]; omega
  by_contra! no
  have bound := packing_length [f,g] rest (by simp [fg]) (by simp [rest,fx,gx,no])
  simp at bound
  omega

theorem below_twenty {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2) (small : n < 20) :
    cfSize G (2*A.length+B.length) := by
  obtain ⟨q,ra,sq⟩ := a_source (G := G) part qa
  obtain ⟨v,f,inj,ne,on⟩ := four_ring q sq
  let c := Branch600.classColor (n := n) (G := G) A B
  have proper := Branch600.classColor_proper part ac bc cc
  have diff (i : Fin 4) : c q ≠ c (f i) := fun e => ne i (around_distinct G c proper (on i).1 (on i).2.1 e)
  have step (i : Fin 4) (neIdx : i ≠ i+1) : c (f i) ≠ c (f (i+1)) := fun e =>
    neIdx (inj (around_distinct G c proper (on i).2.2 (on (i+1)).2.1 e))
  have forced : ∀ a b c d : ZMod 3, a ≠ b → a ≠ c → a ≠ d → b ≠ c → c ≠ d → b = d := by decide
  have opp0 := forced _ _ _ _ (diff 0) (diff 1) (diff 2) (step 0 (by decide)) (step 1 (by decide))
  have opp1 := forced _ _ _ _ (diff 1) (diff 2) (diff 3) (step 1 (by decide)) (step 2 (by decide))
  have a := color_incidence G A (fun _ h => part.mem_iff.mp (by simp [h])) ac
  have sizes := balanced_sizes part ac bc cc qa qb qc
  have one {i j : Fin 4} (ij : i ≠ j) (same : c (f i) = c (f j)) :
      (f i).val.length = 4 ∨ (f j).val.length = 4 := by
    have unique : (f i).val ≠ (f j).val := fun h => ij (inj (Subtype.ext h))
    have outside (l : Fin 4) : (f l).val ∉ A := fun h => diff l (by simp [c,Branch600.classColor,h,ra])
    have mem (l) : (f l).val ∈ B ∨ (f l).val ∈ C := by
      simpa [outside l] using part.mem_iff.mpr (List.mem_toFinset.mp (f l).property)
    by_cases ib : (f i).val ∈ B <;> by_cases jb : (f j).val ∈ B
    · exact one_nonsquare qb (by omega) ib jb unique
    · simp [c,Branch600.classColor,outside,ib,jb] at same; contradiction
    · simp [c,Branch600.classColor,outside,ib,jb] at same; contradiction
    · exact one_nonsquare qc (by omega) ((mem i).resolve_left ib) ((mem j).resolve_left jb) unique
  have joint (i : Fin 4) (si : (f i).val.length = 4) (sj : (f (i+1)).val.length = 4) :
      cfSize G (2*A.length+B.length) := by
    apply three_square_root part ac bc cc qa qb qc (v (i+1))
    intro g vg
    have neq : i ≠ i+1 := by omega
    rcases Fold.triangle_faces (on (i+1)).1 (on i).2.2 (on (i+1)).2.1 (ne i) (ne _) (fun e => neq (inj e)) vg with e|e|e
    · exact e ▸ sq
    · exact e ▸ si
    · exact e ▸ sj
  rcases one (i := 0) (j := 2) (by decide) opp0 with h0|h2 <;>
    rcases one (i := 1) (j := 3) (by decide) opp1 with h1|h3
  · exact joint 0 h0 h1
  · exact joint 3 h3 h0
  · exact joint 1 h1 h2
  · exact joint 2 h2 h3

#print axioms below_twenty
end HeZhang.FacialMap.Sphere.Branch222
