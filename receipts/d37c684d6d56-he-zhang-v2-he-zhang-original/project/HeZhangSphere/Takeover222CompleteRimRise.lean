import HeZhangSphere.Takeover222CompleteUpperEntry
import HeZhangSphere.ParallelSharedNineCurvature

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600
open private zip_prefix_darts same_color_path from HeZhangSphere.ParallelSharedNineCurvature
open private dartVal dartVal_load from HeZhangSphere.Branch600Rim

variable {n : ℕ} {G : Map n} (P : Bipartition G)

private theorem zero_rim_arc {F : Fin n → ℚ} (xs : List (Fin n))
    (even : xs.length % 2 = 0)
    (flat : ∀ d ∈ xs.zip xs.tail, d.2 ∈ G.neighbors d.1 ∧ F d.1 = F d.2) :
    (xs.map (signedValue P F)).sum = 0 := by
  cases xs with
  | nil => rfl
  | cons a xs =>
    cases xs with
    | nil => simp at even
    | cons b xs =>
      have touch := flat (a,b) (by simp)
      have col := P.cross a b touch.1
      have pair : signedValue P F a + signedValue P F b = 0 := by
        cases c : P.part a <;> simp [signedValue,col,c,touch.2]
      have tail : ∀ d ∈ xs.zip xs.tail, d.2 ∈ G.neighbors d.1 ∧ F d.1 = F d.2 := by
        intro d dm
        apply flat
        cases xs with
        | nil => simp at dm
        | cons u us =>
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ dm)
      have evenTail : xs.length % 2 = 0 := by simp only [List.length_cons] at even; omega
      have rest := zero_rim_arc xs evenTail tail
      simp only [List.map_cons,List.sum_cons]
      linarith
termination_by xs.length


private theorem arc_internal_darts (a b : Fin n) (xs : List (Fin n)) :
    xs.zip xs.tail ⊆ (a :: xs ++ [b]).zip (xs ++ [b]) := by
  have grow (xs ys : List (Fin n)) :
      xs.zip ys ⊆ (xs ++ [b]).zip (ys ++ [b]) := by
    induction xs generalizing ys with
    | nil => simp
    | cons x xs ih =>
      cases ys with
      | nil => simp
      | cons y ys =>
        intro e he
        simp only [List.cons_append,List.zip_cons_cons,List.mem_cons] at he ⊢
        exact he.imp id (fun h => ih ys h)
  intro d dm
  cases xs with
  | nil => simp at dm
  | cons x xs =>
    exact List.mem_cons_of_mem _ (grow (x::xs) xs dm)


/-- The unit occupation of a face whose live edges all touch two
opposite-color vertices is the difference of their potentials. -/
theorem occupied_rim_polar_difference {F : Fin n → ℚ} {q : Face G} {b w : Fin n}
    (bq : b ∈ q.val) (wq : w ∈ q.val) (black : P.part b = false) (white : P.part w = true)
    (only : ∀ d : Dart G, d.val ∈ darts q.val → d.val.1 ≠ b → d.val.2 ≠ b →
      d.val.1 ≠ w → d.val.2 ≠ w → load P F (undirected d) = 0)
    (unit : occupancyQ P F q = 1) :
    F b = F w+1 := by
  classical
  have len : 2 ≤ q.val.length := by
    rcases (G.facial _ (List.mem_toFinset.mp q.property)).2 with h|h <;> omega
  have fst : (darts q.val).map Prod.fst = q.val := by
    have perm : (q.val.rotateLeft 1).Perm q.val := by
      dsimp only [List.rotateLeft]
      split
      · rfl
      · exact List.perm_append_comm.trans (List.take_append_drop .. ▸ List.Perm.refl _)
    unfold darts
    exact List.map_fst_zip perm.length_eq.ge
  obtain ⟨⟨a,z⟩,az,ab⟩ := List.mem_map.mp (show b ∈ (darts q.val).map Prod.fst by rwa [fst])
  change a = b at ab
  subst a
  obtain ⟨tail,vert,darts'⟩ := start_at_dart len az
  have bw : b ≠ w := fun eq => by simp [eq,white] at black
  have rest : w ∈ z::tail := (List.mem_cons.mp (vert.mem_iff.mpr wq)).resolve_left bw.symm
  obtain ⟨xs,ys,eq⟩ := List.mem_iff_append.mp rest
  let ring := b :: (xs ++ w :: ys)
  have vert' : ring.Perm q.val := by simpa [ring,eq] using vert
  have darts'' : (darts ring).Perm (darts q.val) := by simpa [ring,eq] using darts'
  let flipped := w :: (ys ++ b :: xs)
  have flip : (darts flipped).Perm (darts q.val) := by
    have rot : ring.rotate (b::xs).length = flipped := by
      change ((b::xs) ++ (w::ys)).rotate (b::xs).length = _
      rw [List.rotate_append_length_eq]
      rfl
    rw [←rot,rotate_darts]
    exact (List.rotate_perm _ _).trans darts''
  have nd : ring.Nodup := vert'.nodup_iff.mpr (G.facial _ (List.mem_toFinset.mp q.property)).1
  have excludeA (v : Fin n) (on : v ∈ xs) : v ≠ b ∧ v ≠ w := by
    have tailNd := (List.nodup_cons.mp nd).2
    have noneB := (List.nodup_cons.mp nd).1
    have disj := (List.nodup_append.mp tailNd).2.2
    exact ⟨fun h => noneB (List.mem_append_left _ (h ▸ on)),fun h =>
      disj (h ▸ on) (by simp)⟩
  have excludeB (v : Fin n) (on : v ∈ ys) : v ≠ b ∧ v ≠ w := by
    have tailNd := (List.nodup_cons.mp nd).2
    have noneB := (List.nodup_cons.mp nd).1
    exact ⟨fun h => noneB (List.mem_append_right _ (by simp [h ▸ on])),fun h =>
      (List.nodup_cons.mp (List.nodup_append.mp tailNd).2.1).1 (h ▸ on)⟩
  have edgeA (d : Fin n × Fin n) (m : d ∈ (b :: xs ++ [w]).zip (xs ++ [w])) :
      d ∈ darts q.val := darts''.mem_iff.mp (by
    have hit := zip_prefix_darts b (xs ++ [w]) ys m
    simpa [ring,List.append_assoc] using hit)
  have edgeB (d : Fin n × Fin n) (m : d ∈ (w :: ys ++ [b]).zip (ys ++ [b])) :
      d ∈ darts q.val := flip.mem_iff.mp (by
    have hit := zip_prefix_darts w (ys ++ [b]) xs m
    simpa [flipped,List.append_assoc] using hit)
  have adj {d : Fin n × Fin n} (dm : d ∈ darts q.val) : d.2 ∈ G.neighbors d.1 :=
    dart_iff.mpr ⟨_,List.mem_toFinset.mp q.property,dm⟩
  have evenA : xs.length % 2 = 0 := by
    have parity := same_color_path P b w xs (fun d m => adj (edgeA d m))
    have ne : P.part b ≠ P.part w := by rw [black,white]; decide
    have mod : (xs.length+1)%2 ≠ 0 := fun h => ne (parity.mpr h)
    omega
  have evenB : ys.length % 2 = 0 := by
    have parity := same_color_path P w b ys (fun d m => adj (edgeB d m))
    have ne : P.part w ≠ P.part b := by rw [black,white]; decide
    have mod : (ys.length+1)%2 ≠ 0 := fun h => ne (parity.mpr h)
    omega
  have interior (ls : List (Fin n)) (avoid : ∀ v ∈ ls, v ≠ b ∧ v ≠ w)
      (inFace : ∀ d ∈ ls.zip ls.tail, d ∈ darts q.val) :
      ∀ d ∈ ls.zip ls.tail, d.2 ∈ G.neighbors d.1 ∧ F d.1 = F d.2 := by
    intro d dm
    have ed := inFace d dm
    have dy := adj ed
    let e : Dart G := ⟨d,List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨q.val,List.mem_toFinset.mp q.property,ed⟩)⟩
    have first := avoid d.1 (List.of_mem_zip dm).1
    have last := avoid d.2 (List.mem_of_mem_tail (List.of_mem_zip dm).2)
    have z := only e ed first.1 last.1 first.2 last.2
    rw [←dartVal_load] at z
    change (if P.part d.1 then F d.2-F d.1 else F d.1-F d.2) = 0 at z
    exact ⟨dy,by split at z <;> linarith⟩
  have sumA := zero_rim_arc P xs evenA (interior xs excludeA (fun d m => edgeA d (arc_internal_darts b w xs m)))
  have sumB := zero_rim_arc P ys evenB (interior ys excludeB (fun d m => edgeB d (arc_internal_darts w b ys m)))
  have mass := (vert'.map (signedValue P F)).sum_eq
  change (q.val.map (signedValue P F)).sum = 1 at unit
  rw [unit] at mass
  simp [ring,List.map_append,List.sum_append,signedValue,black,white] at mass sumA sumB
  linarith

#print axioms occupied_rim_polar_difference

end HeZhang.FacialMap.Sphere.Branch222
