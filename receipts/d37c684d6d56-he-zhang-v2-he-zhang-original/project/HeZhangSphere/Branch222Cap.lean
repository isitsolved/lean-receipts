import HeZhangSphere.Branch222ThreeCut
import HeZhangSphere.Branch222SixFaces
import HeZhangSphere.Branch600Link

namespace HeZhang.FacialMap.Sphere.Branch222
open Branch600
variable {n : ℕ} {G : Map n}

private theorem square_opposite (f : Face G) {o} (ho : o ∈ f.val) (sq : f.val.length = 4) :
    ∃ p, p ≠ o ∧ ∀ y, Touch f.val o y → Touch f.val y p := by
  have fst : (darts f.val).map Prod.fst = f.val := by
    rw [darts]
    apply List.map_fst_zip
    dsimp only [List.rotateLeft]; split <;> simp <;> omega
  obtain ⟨⟨v,w⟩,d,rfl⟩ := List.mem_map.mp (fst ▸ ho)
  obtain ⟨tail,perm,ds⟩ := start_at_dart (by omega) d
  have l := perm.length_eq
  simp only [List.length_cons] at l
  obtain ⟨p,u,rfl⟩ := List.length_eq_two.mp (show tail.length = 2 by omega)
  have nd := perm.nodup_iff.mpr (G.facial _ (List.mem_toFinset.mp f.property)).1
  simp at nd
  refine ⟨p,fun e => nd.1.2.1 e.symm,?_⟩
  intro y hy
  have back {a b} : Touch f.val a b ↔ Touch [v,w,p,u] a b := by
    unfold Touch; rw [ds.mem_iff,ds.mem_iff]
  rw [back] at hy ⊢
  simp [Touch,darts,List.rotateLeft,List.zip] at hy ⊢
  tauto

/-- The union of three squares incident to a common vertex contains seven
vertices. Its only outward edges are at the three opposite square corners. -/
theorem square_cap (P : Bipartition G) (o : Fin n)
    (sq : ∀ f : Face G, o ∈ f.val → f.val.length = 4) :
    ∃ R : Fin n → Bool, area R = 7 ∧ largeShore R ∧ boundaryLength (G := G) R = 3 := by
  classical
  obtain ⟨L⟩ := link_exists (G := G) o
  have ex (i) := square_opposite (L.face i) (L.incident i) (sq _ (L.incident i))
  let p (i : Fin 3) := (ex i).choose
  have po (i) : p i ≠ o := (ex i).choose_spec.1
  have touch {i j} (ne : i ≠ j) : Touch (L.face i).val (L.nbr j) (p i) :=
    (ex i).choose_spec.2 _ ((L.touches i j).mpr ne)
  have adj {i j} (ne : i ≠ j) := touch_adj (List.mem_toFinset.mp (L.face i).property) (touch ne)
  have color (j) : P.part (L.nbr j) = !P.part o := P.cross _ _ (L.adjacent j)
  have pc (i) : P.part (p i) = P.part o := by
    obtain ⟨j,hj⟩ := (by decide : ∀ i : Fin 3, ∃ j, i ≠ j) i
    simp [P.cross _ _ (adj hj),color]
  have pi : Function.Injective p := by
    intro i j eq
    by_contra ne
    obtain ⟨k,ik,jk⟩ := (by decide : ∀ i j : Fin 3, ∃ k, i ≠ k ∧ j ≠ k) i j
    have uq : Touch (L.face j).val (L.nbr k) (p i) := eq ▸ touch jk
    exact ne (L.faces (shared_angle_unique (Ne.symm (po i)) ((L.touches i k).mpr ik).symm
      (touch ik) ((L.touches j k).mpr jk).symm uq))
  let W := insert o (Finset.univ.image p)
  let B := Finset.univ.image L.nbr
  let R (v : Fin n) := decide (v ∈ W ∪ B)
  have wc {v} (m : v ∈ W) : P.part v = P.part o := by
    rcases Finset.mem_insert.mp m with e|h
    · rw [e]
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact pc i
  have bc {v} (m : v ∈ B) : P.part v = !P.part o := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp m
    exact color i
  have apart : Disjoint W B := Finset.disjoint_left.mpr (by
    intro v w b; have e := (wc w).symm.trans (bc b); cases h : P.part o <;> simp [h] at e)
  have Wc : W.card = 4 := by
    have no : o ∉ Finset.univ.image p := by simp [po]
    simp [W,Finset.card_insert_of_not_mem no,Finset.card_image_of_injective _ pi]
  have Bc : B.card = 3 := by simp [B,Finset.card_image_of_injective _ L.nbrs]
  have inside : Finset.univ.filter (fun v => R v = true) = W ∪ B := by ext; simp [R]
  have areaEq : area R = 7 := by rw [area,inside,Finset.card_union_of_disjoint apart,Wc,Bc]
  have inner {v} (hv : v ∈ B) (y) (hy : y ∈ G.neighbors v) : R y = true := by
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨i,k,ij,kj,ik⟩ := (by decide : ∀ j : Fin 3, ∃ i k, i ≠ j ∧ k ≠ j ∧ i ≠ k) j
    have mem : y ∈ [o,p i,p k] := by
      by_contra no
      have nd : (y :: [o,p i,p k]).Nodup := List.nodup_cons.mpr ⟨no,by simp [Ne.symm (po i),Ne.symm (po k),show p i ≠ p k from fun e => ik (pi e)]⟩
      have le := packing_length _ (G.neighbors (L.nbr j)) nd (by
        simp [hy,G.symmetric _ _ (L.adjacent j),adj ij,adj kj])
      simp [G.cubic] at le
    simp at mem
    rcases mem with rfl|rfl|rfl <;> simp [R,W]
  have sign := spin P o
  have ws {v} (m : v ∈ W) : spin P v = spin P o := by simp [spin,wc m]
  have bs {v} (m : v ∈ B) : spin P v = -spin P o := by rw [spin,bc m]; cases h : P.part o <;> simp [spin,h]
  have mass := three_times_mass P R
  rw [←Finset.sum_filter,inside,Finset.sum_union apart] at mass
  rw [Finset.sum_congr rfl (fun v h => ws h),Finset.sum_congr (rfl : B = B) (fun v h => bs h),
    Finset.sum_const,Finset.sum_const,Wc,Bc] at mass
  rw [←Finset.sum_filter] at mass
  change _ = ∑ d ∈ crossings R, spin P d.val.1 at mass
  have out (d : Dart G) (h : d ∈ crossings R) : spin P d.val.1 = spin P o := by
    obtain ⟨a,b⟩ := mem_crossings.mp h
    rcases Finset.mem_union.mp (of_decide_eq_true a) with w|s
    · exact ws w
    · exact False.elim (by have eq := inner s _ (adjacent G d); simp [b] at eq)
  rw [Finset.sum_congr rfl out,Finset.sum_const,nsmul_eq_mul] at mass
  change _ = ((boundaryLength (G := G) R : ℕ) : ℤ) * spin P o at mass
  have bound : boundaryLength (G := G) R = 3 := by
    cases h : P.part o <;> simp [spin,h] at mass <;> omega
  exact ⟨R,areaEq,⟨o,L.nbr 0,by simp [R,W],by simp [R,B],fun eq => (G.simple o).2 (by have a := L.adjacent 0; rwa [←eq] at a)⟩,bound⟩

/-- All balanced maps with a three-square triangle root, including arbitrarily
many successive collars. No choice of layer sets is required from the caller. -/
theorem three_square_root {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (o : Fin n) (sq : ∀ f : Face G, o ∈ f.val → f.val.length = 4) :
    cfSize G (2*A.length+B.length) := by
  classical
  obtain ⟨P⟩ := bipartition G
  obtain ⟨R,seven,big,three⟩ := square_cap P o sq
  by_cases other : largeShore (fun z => !R z)
  · exact nontrivial_three_cut part ac bc cc qa qb qc R three big other
  have cap : (Finset.univ.filter (fun x => R x = false)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    by_contra ne
    exact other ⟨a,b,by simp [(Finset.mem_filter.mp ha).2],by simp [(Finset.mem_filter.mp hb).2],ne⟩
  have sum := Finset.filter_card_add_filter_neg_card_eq_card (s := Finset.univ) (fun x => R x = true)
  simp only [Bool.not_eq_true,Finset.card_univ,Fintype.card_fin] at sum
  unfold area at seven
  have chi := G.sphere
  rw [dart_count] at chi
  exact six_faces part ac bc cc qa qb qc (by omega)

#print axioms square_cap
#print axioms three_square_root
end HeZhang.FacialMap.Sphere.Branch222
