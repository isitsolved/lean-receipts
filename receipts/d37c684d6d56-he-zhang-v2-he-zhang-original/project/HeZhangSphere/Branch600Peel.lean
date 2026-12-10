import HeZhangSphere.Branch600Cap
import HeZhangSphere.PatchPeel

namespace HeZhang.FacialMap.Sphere.Branch600
open Site Fold Disk Seam
variable {n : Nat} {G : Map n} {A B C : List (List (Fin n))}

theorem FourSeam.reverse {R : Fin n → Bool} (h : FourSeam G A R) : FourSeam G A (fun v => !R v) := by
  refine ⟨(reverse_boundary R).trans h.four,?_,h.outside,by simpa using h.inside⟩
  intro e m
  exact h.bc e ((gateEdges_iff e).mpr (fun eq => (gateEdges_iff e).mp m (congrArg Bool.not eq)))

theorem FourSeam.peel_three (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A)
    (qb : squares B = 0) (qc : squares C = 0) {R : Fin n → Bool} (h : FourSeam G A R)
    {M : Perfect G} (uses : ∀ v, ColorPair B C v (M.mate v)) (alt : ∀ l ∈ B ++ C, alternating M l)
    {q : Face G} (qa : q.val ∈ A) (three : 3 ≤ (border R M q).card) :
    (border R M q).card = 3 ∧ FourSeam G A (Disk.peel R q) ∧
      (vertices (Disk.peel R q)).card < (vertices R).card := by
  classical
  let T := Disk.peel R q
  have pos := Finset.card_pos.mp (show 0 < (border R M q).card by omega)
  obtain ⟨v,vm⟩ := pos
  obtain ⟨vqm,rv,_⟩ := Finset.mem_filter.mp vm
  have vq := List.mem_toFinset.mp vqm
  have full (u) (uq : u ∈ q.val) : R u = true := (class_uniform h.bc qa uq vq).trans rv
  have sub : q.val.toFinset ⊆ vertices R := fun u m => Finset.mem_filter.mpr ⟨by simp,full _ (List.mem_toFinset.mp m)⟩
  have qcard := List.toFinset_card_of_nodup (G.facial _ (List.mem_toFinset.mp q.property)).1
  have notJust : q.val.toFinset ≠ vertices R := by
    intro eq
    have leavesQ : leaves M R = q.val.toFinset := by
      ext u
      have inside (u : Fin n) : R u = true ↔ u ∈ q.val := by
        have e := Finset.ext_iff.mp eq u
        simpa [vertices] using e.symm
      simp only [leaves,Finset.mem_filter,Finset.mem_univ,true_and,List.mem_toFinset,inside]
      exact ⟨And.left,fun uq => ⟨uq,Bool.eq_false_iff.mpr (fun hm => bc_exits_owner part uses qa uq ((inside _).mp hm))⟩⟩
    have length := leaves_count h.bc part ac uses
    rw [leavesQ,eq,h.four] at length
    have := h.inside; omega
  obtain ⟨u,um,out⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨sub,notJust⟩)
  have uT : T u = true := by
    have no : u ∉ q.val := by simpa using out
    simp [T,Disk.peel,(Finset.mem_filter.mp um).2,no]
  have neg : ∃ z, T z = false := ⟨v,by simp [T,Disk.peel,vq]⟩
  have bound := at_least_three_crossings (G := G) T ⟨u,uT⟩ neg
  have length := peel_perimeter h.bc part ac uses qa full
  change boundaryLength (G := G) T + _ = _ at length
  rw [h.four] at length
  have lens := (G.facial _ (List.mem_toFinset.mp q.property)).2
  have four : boundaryLength (G := G) T = 4 := by omega
  have numer : (border R M q).card = 3 := by omega
  have hex : q.val.length = 6 := by omega
  have avoid := peel_avoids h.bc ac qa
  change avoidsClass (G := G) T A at avoid
  have big : 4 < (vertices T).card := by
    apply Classical.byContradiction
    intro small
    have small := Nat.le_of_not_gt small
    obtain ⟨t,ta,ut⟩ := class_owner part ac u
    have ts : t.val.toFinset ⊆ vertices T := fun z m => Finset.mem_filter.mpr ⟨by simp,
      (class_uniform avoid ta (List.mem_toFinset.mp m) ut).trans uT⟩
    have tc := List.toFinset_card_of_nodup (G.facial _ (List.mem_toFinset.mp t.property)).1
    have tl := (G.facial _ (List.mem_toFinset.mp t.property)).2
    have le := Finset.card_le_card ts
    have sq : t.val.length = 4 := by omega
    have same := Finset.eq_of_subset_of_card_le ts (by omega)
    let inward := q.val.toFinset.filter (fun w => R (M.mate w) = true)
    have split := Finset.filter_card_add_filter_neg_card_eq_card (s := q.val.toFinset) (fun w => R (M.mate w) = true)
    have other : q.val.toFinset.filter (fun w => ¬R (M.mate w) = true) = border R M q := by
      ext w
      simp only [border,Finset.mem_filter,List.mem_toFinset]
      by_cases wq : w ∈ q.val <;> simp [wq,full,wq]
    rw [other] at split
    change inward.card + (border R M q).card = q.val.toFinset.card at split
    have mapSub : inward.image M.mate ⊆ t.val.toFinset.filter (fun w => M.mate w ∈ q.val) := by
      intro z m
      obtain ⟨w,wm,rfl⟩ := Finset.mem_image.mp m
      obtain ⟨wq,rw'⟩ := Finset.mem_filter.mp wm
      have no := bc_exits_owner part uses qa (List.mem_toFinset.mp wq)
      have mt : M.mate w ∈ vertices T := by simp [vertices,T,Disk.peel,rw',no]
      exact Finset.mem_filter.mpr ⟨same ▸ mt,by simp [M.invol,List.mem_toFinset.mp wq]⟩
    have inj : Function.Injective M.mate := fun a b e => (M.invol a).symm.trans ((congrArg M.mate e).trans (M.invol b))
    have le := (Finset.card_le_card mapSub).trans (square_mates_limit part ac qb qc uses alt ta sq qa)
    rw [Finset.card_image_of_injective _ inj] at le
    omega
  have extra : vertices (fun z => !R z) ⊆ vertices (fun z => !T z) := by
    intro z m
    have rz : R z = false := by simpa [vertices] using m
    simp [vertices,T,Disk.peel,rz]
  exact ⟨numer,⟨four,avoid,big,h.outside.trans_le (Finset.card_le_card extra)⟩,peel_smaller ⟨v,vq,rv⟩⟩

end HeZhang.FacialMap.Sphere.Branch600
#print axioms HeZhang.FacialMap.Sphere.Branch600.FourSeam.peel_three
