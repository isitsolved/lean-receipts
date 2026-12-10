import HeZhangSphere.SeamForcing

namespace HeZhang.FacialMap.Sphere
open Matrix
open scoped Matrix
variable {n : Nat} {G : Map n}

theorem at_least_three_crossings (R : Fin n → Bool) (inside : ∃ u, R u = true) (outside : ∃ v, R v = false) :
    3 ≤ boundaryLength (G := G) R := by
  by_contra! small
  have bound {S : Fin n → Bool} (lt : boundaryLength (G := G) S < 3) (out : ∃ z, S z = false) :
      (Seam.vertices S).card ≤ 2 := by
    have portsLe : (ports (G := G) S).card ≤ 2 := (Finset.card_image_le).trans (by
      change boundaryLength (G := G) S ≤ 2; omega)
    have sub : Seam.vertices S ⊆ ports (G := G) S := fun z hz =>
      shore_is_ports_of_small S out portsLe _ (Finset.mem_filter.mp hz).2
    exact (Finset.card_le_card sub).trans portsLe
  have a := bound small outside
  have b := bound (S := fun x => !R x) (by rwa [reverse_boundary]) (by simpa using inside)
  have eq := Finset.filter_card_add_filter_neg_card_eq_card (s := (Finset.univ : Finset (Fin n))) (fun z => R z = true)
  have count : (Seam.vertices R).card + (Seam.vertices (fun z => !R z)).card = n := by simpa [Seam.vertices] using eq
  have six := six_squares G
  have len := List.countP_le_length (l := G.faces) (p := fun f => f.length == 4)
  change squares G.faces ≤ G.faces.length at len
  have d := dart_count G
  have sphere := G.sphere
  omega

/-- Two distinct dual edges with the same two endpoints would give a
primal cut of size at most two, by spherical incidence exactness. -/
theorem unique_dual_edge (e f : Edge G)
    (same : (left G e = left G f ∧ right G e = right G f) ∨
      (left G e = right G f ∧ right G e = left G f)) : e = f := by
  classical
  by_contra ne
  let B := incidence (K := ℚ) (left G) (right G)
  have rows : ∃ t : ℚ, ∀ v : Face G, B e v = t * B f v := by
    rcases same with ⟨a,b⟩|⟨a,b⟩
    · exact ⟨1,fun v => by simp [B,incidence,a,b]⟩
    · exact ⟨-1,fun v => by simp [B,incidence,a,b]⟩
  obtain ⟨t,rows⟩ := rows
  let w (d : Edge G) : ℚ := (if d = e then 1 else 0) - (if d = f then t else 0)
  have cls : w ∈ LinearMap.ker Bᵀ.mulVecLin := by
    apply LinearMap.mem_ker.mpr
    funext v
    change (∑ d : Edge G, B d v * w d) = 0
    simp only [w,mul_sub,Finset.sum_sub_distrib,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true,rows]
    ring
  obtain ⟨p,hp⟩ := (exactness (K := ℚ) G).ge cls
  have jump (d : Edge G) : p (src G d) - p (dst G d) = w d := by simpa only [incidence_apply] using congrFun hp d
  let R (v : Fin n) := decide (p v = p (src G e))
  have sep : p (src G e) ≠ p (dst G e) := by
    intro h; have j := jump e; simp [w,ne,h] at j
  have bound := at_least_three_crossings (G := G) R ⟨src G e,by simp [R]⟩ ⟨dst G e,by simp [R,Ne.symm sep]⟩
  rw [← Seam.gateEdges_card_eq] at bound
  have sub : Seam.gateEdges G R ⊆ {e,f} := by
    intro d hd
    have nz := (Seam.gateEdges_iff d).mp hd
    by_contra! notIn
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at notIn
    have j := jump d
    simp [w,notIn.1,notIn.2] at j
    have eq := sub_eq_zero.mp j
    exact nz (congrArg (fun h => decide (h = p (src G e))) eq)
  have le := Finset.card_le_card sub
  simp [ne] at le
  omega

end HeZhang.FacialMap.Sphere
#print axioms HeZhang.FacialMap.Sphere.unique_dual_edge
