import HeZhangSphere.Exact

namespace HeZhang.FacialMap.Sphere
open Matrix
open scoped BigOperators Matrix
variable {n : Nat} (G : Map n) {K : Type} [Field K]

theorem dual_exactness :
    LinearMap.range (incidence (left G) (right G) (K := K)).mulVecLin =
      LinearMap.ker (incidence (src G) (dst G) (K := K))ᵀ.mulVecLin := by
  classical
  let A := incidence (src G) (dst G) (K := K)
  let B := incidence (left G) (right G) (K := K)
  have zero : Bᵀ * A = 0 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_apply',Matrix.mulVecLin_mul,map_zero]
    exact LinearMap.range_le_ker_iff.mp (chain_zero G)
  have rev : Aᵀ * B = 0 := by simpa using congrArg Matrix.transpose zero
  letI : Nonempty (Fin n) := ⟨⟨0,by have := G.order; omega⟩⟩
  have hfaces := six_squares G
  letI : Nonempty (Face G) := by
    cases e : G.faces with
    | nil => simp [e,squares] at hfaces
    | cons f fs => exact ⟨⟨f,List.mem_toFinset.mpr (by simp [e])⟩⟩
  apply exact_of_euler _ _ _ _ (dual_connected G) (primal_connected G)
  · apply LinearMap.range_le_ker_iff.mpr
    change Aᵀ.mulVecLin ∘ₗ B.mulVecLin = 0
    rw [← Matrix.mulVecLin_mul,rev,Matrix.mulVecLin_zero]
  · simpa [Nat.add_comm] using card_euler G

def starEquiv (x : Fin n) :
    {d : Dart G // d.val.1 = x} ≃ ↥(G.neighbors x).toFinset where
  toFun d := ⟨d.val.val.2,List.mem_toFinset.mpr (Eq.mp (congrArg (fun v => d.val.val.2 ∈ G.neighbors v) d.property) (adjacent G d.val))⟩
  invFun y := ⟨dartOf G (List.mem_toFinset.mp y.property),rfl⟩
  left_inv d := by apply Subtype.ext; apply Subtype.ext; exact Prod.ext d.property.symm rfl
  right_inv _ := rfl

private def weight (P : Bipartition G) (x : Fin n) : ZMod 3 := if P.part x then 1 else -1

theorem cubic_closed (P : Bipartition G) :
    (fun e => weight G P (src G e)) ∈
      LinearMap.ker (incidence (src G) (dst G))ᵀ.mulVecLin := by
  classical
  apply LinearMap.mem_ker.mpr
  funext x
  have anti (e : Edge G) : weight G P (dst G e) = -weight G P (src G e) := by
    have cross := P.cross _ _ (adjacent G e.val)
    change P.part (dst G e) = !P.part (src G e) at cross
    simp only [weight,cross]; cases P.part (src G e) <;> simp
  change _ = (0 : ZMod 3)
  rw [show ((incidence (src G) (dst G))ᵀ.mulVecLin (fun e => weight G P (src G e))) x =
    ∑ d : Dart G, if d.val.1 = x then weight G P d.val.1 else 0 from
    sum_orientations G (fun d => d.val.1) x (fun d => weight G P d.val.1) anti]
  have heq (d : Dart G) : (if d.val.1 = x then weight G P d.val.1 else 0) =
      if d.val.1 = x then weight G P x else 0 := by split <;> simp_all
  simp_rw [heq]
  rw [← Finset.sum_filter,Finset.sum_const]
  have card := Fintype.card_congr (starEquiv G x)
  rw [Fintype.card_subtype,Fintype.card_coe,List.toFinset_card_of_nodup (G.simple x).1,G.cubic] at card
  rw [card]
  change (3 : ℕ) • _ = _
  rw [nsmul_eq_mul,show (↑(3 : ℕ) : ZMod 3) = 0 by decide,zero_mul]

/-- Proper three-coloring of actual faces, including the outer face. -/
theorem face_three_color : ∃ c : Face G → ZMod 3, ∀ e : Edge G, c (left G e) ≠ c (right G e) := by
  obtain ⟨P⟩ := bipartition G
  have h := cubic_closed G P
  rw [← dual_exactness] at h
  obtain ⟨c,h⟩ := h
  refine ⟨c,fun e eq => ?_⟩
  have he := congrFun h e
  rw [incidence_apply,eq,sub_self] at he
  change 0 = weight G P (src G e) at he
  unfold weight at he
  split at he <;> norm_num at he

end HeZhang.FacialMap.Sphere
#print axioms HeZhang.FacialMap.Sphere.face_three_color
