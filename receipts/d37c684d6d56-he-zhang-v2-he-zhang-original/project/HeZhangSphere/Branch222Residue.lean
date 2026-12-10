import HeZhangSphere.Branch222Layers
import HeZhangSphere.Branch222Splice

namespace HeZhang.FacialMap.Sphere.Branch222
variable {n : ℕ} {G : Map n} (P : Bipartition G)

/-- Summing an integral centroid potential first at the endpoints of each edge,
then over the three neighbours of each vertex, gives a multiple of three. -/
theorem total_load (q : Fin n → ℚ) :
    (∑ e : Edge G, load P q e) = 3 * ∑ x, signed P x * q x := by
  classical
  let side (d : Dart G) := (signed P d.val.1 : ℚ) * q d.val.1
  have edgeSum (e : Edge G) : load P q e = side ((orientations G) (.inl e)) +
      side ((orientations G) (.inr e)) := by
    change load P q e = signed P (src G e) * q (src G e) + signed P (dst G e) * q (dst G e)
    have cross := P.cross _ _ (adjacent G e.val)
    change P.part (dst G e) = !P.part (src G e) at cross
    cases b : P.part (src G e) <;> simp [signed,load,b,cross] <;> ring
  have pair := (orientations G).sum_comp side
  rw [Fintype.sum_sum_type] at pair
  rw [Finset.sum_congr rfl (fun e _ => edgeSum e),Finset.sum_add_distrib,pair]
  have splitSum : (∑ d, side d) =
      ∑ x : Fin n, ∑ d : Dart G, if d.val.1 = x then signed P x * q x else 0 := by
    rw [Finset.sum_comm]
    simp [side]
  rw [splitSum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  have card := Fintype.card_congr (starEquiv G x)
  rw [Fintype.card_subtype,Fintype.card_coe,List.toFinset_card_of_nodup (G.simple x).1,G.cubic] at card
  rw [←Finset.sum_filter,Finset.sum_const,card,nsmul_eq_mul]
  norm_num

theorem three_dvd_support {q : Fin n → ℕ} (unit : Binary P (fun x => (q x : ℚ))) :
    3 ∣ (support P (fun x => (q x : ℚ))).card := by
  let z : ℤ := ∑ x, (if P.part x then -(q x : ℤ) else (q x : ℤ))
  have cast : ((z : ℤ) : ℚ) = ∑ x, signed P x * (q x : ℚ) := by
    dsimp only [z]
    rw [Int.cast_sum]
    apply Finset.sum_congr rfl
    intro x _
    cases h : P.part x <;> simp [h,signed]
  let s := support P (fun x => (q x : ℚ))
  have sh : (s.card : ℚ) = ∑ e : Edge G, load P (fun x => (q x : ℚ)) e := by
    change _ = _
    symm
    have weight (e : Edge G) : load P (fun x => (q x : ℚ)) e = if e ∈ s then 1 else 0 := by
      rcases unit e with h|h <;> simp [s,support,h]
    rw [Finset.sum_congr rfl (fun e _ => weight e)]
    simp
  rw [total_load,←cast] at sh
  have intEq : (s.card : ℤ) = 3*z := by exact_mod_cast sh
  refine ⟨z.toNat,?_⟩
  change s.card = 3*z.toNat
  omega

theorem point_support_mod (r : Face G) :
    3 ∣ (Finset.univ.filter (selected P r)).card := by
  let p := fun x => (level P r x : ℚ)
  have binary : Binary P p := by
    intro e
    rw [show load P p e = _ from height_load P r e]
    split <;> simp
  have eq : support P p = Finset.univ.filter (selected P r) := by
    ext e
    simp only [support,Finset.mem_filter,Finset.mem_univ,true_and,p,height_load]
    split <;> simp_all
  rw [←eq]
  exact three_dvd_support P binary

#print axioms total_load
#print axioms point_support_mod
end HeZhang.FacialMap.Sphere.Branch222
