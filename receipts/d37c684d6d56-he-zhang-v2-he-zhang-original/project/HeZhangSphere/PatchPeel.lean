import HeZhangSphere.LowPorts

namespace HeZhang.FacialMap.Sphere.Disk
open Seam
variable {n : ℕ} {G : Map n} {A B C : List (List (Fin n))}

theorem avoid_of_uniform {R : Fin n → Bool} (flat : ∀ f : Face G, f.val ∈ A →
    ∀ x ∈ f.val, ∀ y ∈ f.val, R x = R y) : avoidsClass (G := G) R A := by
  intro e h
  have no {f : Face G} (side : f ∈ sides e) (fa : f.val ∈ A) :=
    (gateEdges_iff _).mp h (flat f fa _ (side_contains side).1 _ (side_contains side).2)
  exact ⟨no (Finset.mem_insert_self _ _),no (by simp [sides])⟩

def peel (R : Fin n → Bool) (q : Face G) (v : Fin n) := R v && decide (v ∉ q.val)

theorem peel_avoids {q : Face G} {R : Fin n → Bool} (avoid : avoidsClass (G := G) R A)
    (ac : CoversOnce A) (qa : q.val ∈ A) : avoidsClass (G := G) (peel R q) A := by
  apply avoid_of_uniform
  intro f fa x xf y yf
  have eq := pure_same (avoided_pure avoid fa) xf yf
  by_cases h : f = q
  · subst f; simp [peel,xf,yf]
  · have no {v} (vf : v ∈ f.val) : v ∉ q.val := fun vq =>
      h (Subtype.ext (common_vertex_unique (cover_separates ac) fa qa vf vq))
    simp [peel,eq,no xf,no yf]

def leaves (M : Perfect G) (R : Fin n → Bool) :=
  Finset.univ.filter (fun v => R v = true ∧ R (M.mate v) = false)

theorem leaves_count {R : Fin n → Bool} (avoid : avoidsClass (G := G) R A)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A)
    {M : Perfect G} (uses : ∀ x, ColorPair B C x (M.mate x)) :
    (leaves M R).card = boundaryLength (G := G) R := by
  classical
  let gate (v : ↥(leaves M R)) : Gate G R :=
    ⟨dartOf G (M.adjacent v.val),mem_crossings.mpr (Finset.mem_filter.mp v.property).2⟩
  let E : ↥(leaves M R) ≃ Gate G R := {
    toFun := gate
    invFun := fun d => ⟨x d,Finset.mem_filter.mpr ⟨Finset.mem_univ _,x_in d,gate_mate avoid part ac uses d ▸ y_out d⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun d => Subtype.ext (Subtype.ext (Prod.ext rfl (gate_mate avoid part ac uses d).symm)) }
  simpa only [Fintype.card_coe] using Fintype.card_congr E

private theorem filter_sum (U : Finset (Fin n)) : (∑ v : Fin n, if v ∈ U then (1 : ℕ) else 0) = U.card := by simp

/-- Remove one whole A face. All edges leaving it belong to the BC matching,
and the exact update counts old gates at that face twice. -/
theorem peel_perimeter {R : Fin n → Bool} (avoid : avoidsClass (G := G) R A)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) {M : Perfect G}
    (uses : ∀ x, ColorPair B C x (M.mate x)) {q : Face G} (qa : q.val ∈ A)
    (inside : ∀ v ∈ q.val, R v = true) :
    boundaryLength (G := G) (peel R q) + 2*(border R M q).card =
      boundaryLength (G := G) R + q.val.length := by
  classical
  have next := peel_avoids avoid ac qa
  rw [←leaves_count next part ac uses,←leaves_count avoid part ac uses,
    ←List.toFinset_card_of_nodup (G.facial _ (List.mem_toFinset.mp q.property)).1]
  let I (p : Prop) [Decidable p] : ℕ := if p then 1 else 0
  let gain (v : Fin n) := I (v ∈ q.val ∧ R (M.mate v) = true)
  let mate : Fin n ≃ Fin n := ⟨M.mate,M.mate,M.invol,M.invol⟩
  have each (v) :
      I (v ∈ leaves M (peel R q)) + 2*I (v ∈ border R M q) + gain v =
        I (v ∈ leaves M R) + I (v ∈ q.val.toFinset) + gain (mate v) := by
    have stay := @inside v
    have pstay := @inside (M.mate v)
    have out := @bc_exits_owner _ _ _ _ _ part M uses q qa v
    dsimp only [I,gain,mate,Equiv.coe_fn_mk]
    simp only [leaves,border,Finset.mem_filter,Finset.mem_univ,true_and,List.mem_toFinset,peel,M.invol]
    by_cases vf : v ∈ q.val <;> by_cases mf : M.mate v ∈ q.val <;>
      cases rv : R v <;> cases rm : R (M.mate v) <;> simp_all
  have eq := Finset.sum_congr (rfl (a := (Finset.univ : Finset (Fin n)))) (fun v _ => each v)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,mate.sum_comp gain] at eq
  simpa only [I,filter_sum,Nat.add_right_cancel_iff] using eq

theorem peel_smaller {R : Fin n → Bool} {q : Face G} (touch : ∃ v ∈ q.val, R v = true) :
    (vertices (peel R q)).card < (vertices R).card := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  obtain ⟨v,hv,rv⟩ := touch
  refine ⟨fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _,((show R u = true ∧ u ∉ q.val by simpa [peel] using (Finset.mem_filter.mp hu).2)).1⟩,?_⟩
  intro eq
  have mem : v ∈ vertices (peel R q) := eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _,rv⟩
  simp [vertices,peel,hv] at mem

end HeZhang.FacialMap.Sphere.Disk
#print axioms HeZhang.FacialMap.Sphere.Disk.peel_perimeter
