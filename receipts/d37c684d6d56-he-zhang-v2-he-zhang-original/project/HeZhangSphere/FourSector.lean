import HeZhangSphere.FourColors

namespace HeZhang.FacialMap.Sphere.Disk
open Seam
variable {n : ℕ} {G : Map n} {A B C : List (List (Fin n))}

def broad (R : Fin n → Bool) := (mixedFaces G R).filter (fun f => sectors R f = 4)

private theorem class_sectors (R : Fin n → Bool) (X : List (List (Fin n)))
    (cov : CoversOnce X) (actual : ∀ l ∈ X, l ∈ G.faces) (nd : X.Nodup) :
    ∑ f ∈ inClass X (Finset.univ : Finset (Face G)), sectors R f = (vertices R).card := by
  classical
  let val (x : Fin n) : ℕ := if R x then 1 else 0
  let total (l : List (Fin n)) := (l.map val).sum
  have term (f : Face G) : sectors R f = total f.val := by
    unfold total
    rw [←List.sum_toFinset val (G.facial _ (List.mem_toFinset.mp f.property)).1]
    simp [sectors,val]
  have sum (ls : List (List (Fin n))) : (ls.map total).sum = (ls.flatten.map val).sum := by
    induction ls with
    | nil => rfl
    | cons l ls ih => simp [total,List.flatten_cons] at ih ⊢; exact ih
  have eq : (inClass X (Finset.univ : Finset (Face G))).image Subtype.val = X.toFinset := by
    ext l; simp only [inClass,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,List.mem_toFinset]
    exact ⟨fun ⟨f,h,e⟩ => e ▸ h,fun h => ⟨⟨l,List.mem_toFinset.mpr (actual l h)⟩,h,rfl⟩⟩
  simp_rw [term]
  rw [←Finset.sum_image (f := total) (g := (Subtype.val : Face G → List (Fin n))) (fun _ _ _ _ eq => Subtype.ext eq),eq,List.sum_toFinset total nd,
    sum X,(cov.map val).sum_eq,←List.sum_toFinset val (List.nodup_finRange n)]
  simp [val,vertices]

theorem hex_class_count (R : Fin n → Bool) (X : List (List (Fin n)))
    (cov : CoversOnce X) (actual : ∀ l ∈ X, l ∈ G.faces) (nd : X.Nodup)
    (hex : ∀ l ∈ X, l.length = 6)
    (profile : ∀ f ∈ mixedFaces G R, sectors R f = 2 ∨ sectors R f = 4) :
    (vertices R).card = 6*(inClass X (innerFaces G R)).card +
      2*(inClass X (mixedFaces G R)).card + 2*(inClass X (broad (G := G) R)).card := by
  classical
  let s := inClass X (Finset.univ : Finset (Face G))
  have form (f : Face G) (hf : f ∈ s) :
      sectors R f = (if f ∈ innerFaces G R then 6 else 0) +
        (if f ∈ mixedFaces G R then 2 else 0) + (if f ∈ broad R then 2 else 0) := by
    by_cases i : f ∈ innerFaces G R
    · have notMixed : f ∉ mixedFaces G R := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ i)
      have full : f.val.toFinset.filter (fun x => R x = true) = f.val.toFinset :=
        Finset.filter_eq_self.mpr (fun x hx => (Finset.mem_filter.mp i).2 x (List.mem_toFinset.mp hx))
      simp [sectors,full,i,notMixed,broad,List.toFinset_card_of_nodup (G.facial _ (List.mem_toFinset.mp f.property)).1,
        hex _ (Finset.mem_filter.mp hf).2]
    · by_cases m : f ∈ mixedFaces G R
      · rcases profile _ m with p|p <;> simp [broad,i,m,p]
      · have h : f ∈ innerFaces G (fun v => !R v) := Classical.byContradiction (fun neg =>
          m (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun u => (Finset.mem_union.mp u).elim i neg⟩))
        have empty : f.val.toFinset.filter (fun x => R x = true) = ∅ := Finset.filter_eq_empty_iff.mpr
          (fun x hx => by simpa using (Finset.mem_filter.mp h).2 x (List.mem_toFinset.mp hx))
        simp [sectors,broad,m,i,empty]
  rw [←class_sectors R X cov actual nd]
  change (∑ f ∈ s, sectors R f) = _
  rw [Finset.sum_congr rfl form,Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.sum_filter,
    ←Finset.sum_filter,←Finset.sum_filter]
  have same (t : Finset (Face G)) : s.filter (· ∈ t) = inClass X t := by ext; simp [s,inClass,and_comm]
  simp only [same,Finset.sum_const,smul_eq_mul,Nat.mul_comm]

theorem uniform_broad_pair {R : Fin n → Bool} (four : boundaryLength (G := G) R = 4)
    (avoid : avoidsClass (G := G) R A) (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qb : squares B = 0) (qc : squares C = 0) :
    (inClass B (broad (G := G) R)).card = (inClass C (broad (G := G) R)).card := by
  obtain ⟨twoB,twoC,_⟩ := two_each_four four avoid part bc cc
  have nd := part.nodup_iff.mpr (faces_nodup G)
  have calcX {X : List (List (Fin n))} (actual : ∀ l ∈ X, l ∈ G.faces)
      (ndX : X.Nodup) (cov : CoversOnce X) (no : squares X = 0)
      (two : (inClass X (mixedFaces G R)).card = 2) :=
    hex_class_count R X cov actual ndX (by
      intro l hl
      rcases (G.facial _ (actual _ hl)).2 with sq|h
      · have no' := List.countP_eq_zero.mp no l hl
        simp [sq] at no'
      · exact h) (fun _ h => sector_two_or_four avoid part ac bc cc h)
  have b := calcX (X := B) (fun l hl => part.mem_iff.mp (by simp [hl]))
    (List.pairwise_append.mp (List.pairwise_append.mp nd).1).2.1 bc qb twoB
  have c := calcX (X := C) (fun l hl => part.mem_iff.mp (by simp [hl]))
    (List.pairwise_append.mp nd).2.1 cc qc twoC
  have limit (X : List (List (Fin n))) : inClass X (broad (G := G) R) ⊆ inClass X (mixedFaces G R) :=
    fun _ h => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1,(Finset.mem_filter.mp h).2⟩
  have lb := Finset.card_le_card (limit B)
  have lc := Finset.card_le_card (limit C)
  omega

end HeZhang.FacialMap.Sphere.Disk
#print axioms HeZhang.FacialMap.Sphere.Disk.uniform_broad_pair
