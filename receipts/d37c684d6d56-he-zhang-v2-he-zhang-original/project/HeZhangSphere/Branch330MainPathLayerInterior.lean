import HeZhangSphere.Branch330MainPathLayerOrder

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold
variable {n : ℕ} {G : Map n}

/-- Each noninitial face in an opened layer has a predecessor in the
same layer, consecutive also in the rank of the whole path. -/
theorem LayerLinks.layer_before_nonhead {P Q : Bipartition G} {r p : Face G} {k : ℕ}
    (d : LayerLinks P Q r p k) (path : EndPath Q (d.faces.length-1))
    (rank : ∀ (i : ℕ) (hi : i < d.faces.length), (path.rank d.faces[i]).val = i)
    (j : Fin k) {g : Face G} (gm : g ∈ (d.opened j).faces) (ne : g ≠ head Q (d.removed j)) :
    ∃ a ∈ (d.opened j).faces, (path.rank g).val = (path.rank a).val+1 ∧
      MainLayerArc P Q r (j.val+1) a g := by
  obtain ⟨i,hi,gi⟩ := List.mem_iff_getElem.mp gm
  have pos : 0 < i := by
    by_cases z : i = 0
    · subst i
      have fst := (d.opened j).first
      rw [List.head?_eq_getElem?,List.getElem?_eq_getElem hi] at fst
      exact (ne (gi.symm.trans (Option.some.inj fst))).elim
    · omega
  have before : i-1 < (d.opened j).faces.length-1 := by omega
  have hprev : i-1 < (d.opened j).faces.length := by omega
  let a := (d.opened j).faces[i-1]
  have seq := List.chain'_iff_get.mp (d.opened j).chain (i-1) before
  have eq : i-1+1 = i := by omega
  have step : MainLayerArc P Q r (j.val+1) a g := by
    have vs : (d.opened j).faces[i-1+1] = g := by simpa only [eq] using gi
    exact vs ▸ seq
  obtain ⟨offset,h⟩ := d.layer_entries_order path rank j
  have atA : (path.rank a).val = offset+(i-1) := h (i-1) hprev
  have atG := (congrArg (fun x => (path.rank x).val) gi).symm.trans (h i hi)
  exact ⟨a,List.getElem_mem hprev,by omega,step⟩

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.LayerLinks.layer_before_nonhead
