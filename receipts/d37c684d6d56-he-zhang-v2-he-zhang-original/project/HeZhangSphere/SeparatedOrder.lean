import HeZhangSphere.Branch600ShortCut

namespace HeZhang.FacialMap.Sphere.Disk
variable {n : ℕ} {G : Map n}

private theorem separated_square_packing (sep : ¬AdjacentSquares G) :
    let fs := G.faces.filter (fun f => f.length == 4)
    fs.Pairwise (fun f g => ∀ x ∈ f, x ∉ g) ∧ fs.flatten.length = 24 := by
  let fs := G.faces.filter (fun f => f.length == 4)
  have mem {f : List (Fin n)} (hf : f ∈ fs) : f ∈ G.faces ∧ f.length = 4 := by
    simpa [fs] using hf
  have nd : fs.Nodup := (faces_nodup G).filter _
  have disjoint : fs.Pairwise (fun f g => ∀ x ∈ f, x ∉ g) := by
    apply nd.imp_of_mem
    intro f g hf hg ne x fx gx
    exact sep ⟨⟨f,List.mem_toFinset.mpr (mem hf).1⟩,⟨g,List.mem_toFinset.mpr (mem hg).1⟩,
      x,fun eq => ne (congrArg Subtype.val eq),(mem hf).2,(mem hg).2,fx,gx⟩
  have sum (ls : List (List (Fin n))) (h : ∀ f ∈ ls, f.length = 4) :
      ls.flatten.length = 4*ls.length := by
    induction ls with
    | nil => simp
    | cons f fs ih =>
      simp only [List.flatten_cons,List.length_cons,List.length_append,
        h f (by simp),ih (fun g hg => h g (by simp [hg]))]
      omega
  have count : fs.length = 6 := by
    rw [←six_squares G]
    exact (List.countP_eq_length_filter).symm
  exact ⟨disjoint,(sum _ (fun _ hf => (mem hf).2)).trans (by rw [count])⟩

/-- If the six actual square faces are pairwise nonincident, their
twenty-four boundary vertices are all distinct. -/
theorem order_ge_24_of_separated (sep : ¬AdjacentSquares G) : 24 ≤ n := by
  let fs := G.faces.filter (fun f => f.length == 4)
  obtain ⟨disjoint,cover⟩ := separated_square_packing (G := G) sep
  have flat : fs.flatten.Nodup := by
    apply List.nodup_flatten.mpr
    refine ⟨fun f hf => (G.facial f (List.mem_of_mem_filter hf)).1,?_⟩
    exact disjoint.imp (fun h => List.disjoint_left.mpr h)
  have le := Finset.card_le_univ fs.flatten.toFinset
  rw [List.toFinset_card_of_nodup flat,cover,Fintype.card_fin] at le
  exact le

/-- On a separated input of order at most twenty-six, deleting the
vertices outside the square faces leaves a connected graph. The
colors of the six squares therefore agree. In particular, squares
cannot occupy both of two distinct actual face classes. -/
theorem order_gt_26_of_two_square_classes {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (sep : ¬AdjacentSquares G) (aSquare : 0 < squares A) (bSquare : 0 < squares B) : 26 < n := by
  classical
  by_contra! small
  let fs := G.faces.filter (fun f => f.length == 4)
  obtain ⟨disjoint,cover⟩ := separated_square_packing (G := G) sep
  let color (f : List (Fin n)) : Fin 3 := if f ∈ A then 0 else if f ∈ B then 1 else 2
  have same_color (f : Face G) : ((color f.val).val : ZMod 3) = Branch600.classColor A B f := by
    by_cases a : f.val ∈ A <;> by_cases b : f.val ∈ B <;> simp [color,Branch600.classColor,a,b]
  have unique {f g} {x : Fin n} (hf : f ∈ G.faces) (hg : g ∈ G.faces)
      (xf : x ∈ f) (xg : x ∈ g) (eq : color f = color g) : f = g := by
    let u : Face G := ⟨f,List.mem_toFinset.mpr hf⟩
    let v : Face G := ⟨g,List.mem_toFinset.mpr hg⟩
    have cu : Branch600.classColor A B u = Branch600.classColor A B v := by
      rw [←same_color u,←same_color v]
      exact congrArg (fun i : Fin 3 => (i.val : ZMod 3)) eq
    exact congrArg Subtype.val (around_distinct G _ (Branch600.classColor_proper part ac bc cc) xf xg cu)
  obtain ⟨k,mono⟩ := near_full_monochromatic G color unique fs (fun _ => List.mem_of_mem_filter)
    disjoint (by rw [cover]; omega)
  obtain ⟨f,fa,lenF⟩ := List.countP_pos_iff.mp aSquare
  obtain ⟨g,gb,lenG⟩ := List.countP_pos_iff.mp bSquare
  have fg : f ∈ G.faces := part.mem_iff.mp (by simp [fa])
  have gg : g ∈ G.faces := part.mem_iff.mp (by simp [gb])
  have notA : g ∉ A := fun ga =>
    (List.pairwise_append.mp (List.pairwise_append.mp (part.nodup_iff.mpr (faces_nodup G))).1).2.2
      _ ga _ gb rfl
  have colF := mono f (List.mem_filter.mpr ⟨fg,lenF⟩)
  have colG := mono g (List.mem_filter.mpr ⟨gg,lenG⟩)
  have diff : (0 : Fin 3) = 1 := by
    simpa [color,fa,gb,notA] using colF.trans colG.symm
  exact (by decide : (0 : Fin 3) ≠ 1) diff

end HeZhang.FacialMap.Sphere.Disk
#print axioms HeZhang.FacialMap.Sphere.Disk.order_ge_24_of_separated

#print axioms HeZhang.FacialMap.Sphere.Disk.order_gt_26_of_two_square_classes
