import HeZhangSphere.Rhombus

namespace HeZhang.FacialMap.Sphere.Branch222
variable {n : ℕ} {G : Map n} (P : Bipartition G)

private theorem star_sum (x : Fin n) :
    (∑ e : Edge G, if atVertex x e then (1 : ℚ) else 0) = 3 := by
  classical
  let term (d : Dart G) : ℚ := if d.val.1 = x then 1 else 0
  have count : (∑ d, term d) = 3 := by
    simp only [term,←Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
    have c := Fintype.card_congr (starEquiv G x)
    rw [Fintype.card_subtype,Fintype.card_coe,List.toFinset_card_of_nodup (G.simple x).1,G.cubic] at c
    rw [c]; norm_num
  rw [←(orientations G).sum_comp term,Fintype.sum_sum_type,←Finset.sum_add_distrib] at count
  refine Eq.trans (Finset.sum_congr rfl (fun e _ => ?_)) count
  change (if atVertex x e then (1 : ℚ) else 0) =
    (if src G e = x then 1 else 0) + (if dst G e = x then 1 else 0)
  have ne : src G e ≠ dst G e := unequal G e.val
  by_cases a : src G e = x <;> by_cases b : dst G e = x <;> simp_all [atVertex]

def support (q : Fin n → ℚ) := Finset.univ.filter (fun e : Edge G => 0 < load P q e)

def Binary (q : Fin n → ℚ) := ∀ e : Edge G, load P q e = 0 ∨ load P q e = 1

theorem mass_eq_card {q : Fin n → ℚ} (unit : Binary P q) :
    (∑ e, load P q e) = ((support P q).card : ℚ) := by
  classical
  have eq (e) : load P q e = if 0 < load P q e then 1 else 0 := by
    rcases unit e with h|h <;> simp [h]
  rw [Finset.sum_congr rfl (fun e _ => eq e)]
  simp [support,←Finset.sum_filter]

/-- Filling the three holes on one triangle in the two-thirds case. -/
theorem fill_triangle (q : Fin n → ℚ) (unit : Binary P q) (x : Fin n)
    (empty : ∀ e : Edge G, atVertex x e → load P q e = 0) :
    Binary P (anchorPotential P q x) ∧
    (support P (anchorPotential P q x)).card = (support P q).card + 3 := by
  have binary : Binary P (anchorPotential P q x) := by
    intro e
    by_cases h : atVertex x e
    · right; simp [anchor_load,h,empty e h]
    · simpa [anchor_load,h] using unit e
  refine ⟨binary,?_⟩
  have total := congrArg (fun w : Edge G → ℚ => ∑ e, w e) (funext (anchor_load P q x))
  dsimp only at total
  rw [Finset.sum_add_distrib,star_sum,mass_eq_card P unit,mass_eq_card P binary] at total
  exact_mod_cast total

/-- Replacing the BC base by the four sides through the missing corners
adds both outer triangle boundaries and subtracts the central triangle. -/
def splice (q : Fin n → ℚ) (z x y v : Fin n) :=
  anchorPotential P (anchorPotential P q x) y v - (if v = z then signed P v else 0)

theorem splice_load (q : Fin n → ℚ) (z x y : Fin n) (e : Edge G) :
    load P (splice P q z x y) e = load P q e +
    (if atVertex x e then 1 else 0) + (if atVertex y e then 1 else 0) -
    (if atVertex z e then 1 else 0) := by
  have recover : anchorPotential P (splice P q z x y) z = anchorPotential P (anchorPotential P q x) y := by
    funext v
    simp only [anchorPotential,splice,sub_add_cancel]
  have h := anchor_load P (splice P q z x y) z e
  rw [recover,anchor_load,anchor_load] at h
  linarith

theorem fill_path (q : Fin n → ℚ) (unit : Binary P q) {z x y : Fin n} (xy : x ≠ y)
    (xz : x ∈ G.neighbors z) (yz : y ∈ G.neighbors z)
    (empty : ∀ e : Edge G, (atVertex x e ∨ atVertex y e) → ¬atVertex z e → load P q e = 0)
    (base : ∀ e : Edge G, atVertex z e → ¬atVertex x e → ¬atVertex y e → load P q e = 1) :
    Binary P (splice P q z x y) ∧
    (support P (splice P q z x y)).card = (support P q).card + 3 := by
  have same : P.part x = P.part y := (P.cross _ _ xz).trans (P.cross _ _ yz).symm
  have disj (e : Edge G) (ex : atVertex x e) (ey : atVertex y e) : False := by
    have cross := P.cross _ _ (adjacent G e.val)
    change P.part (dst G e) = !P.part (src G e) at cross
    rcases ex with h|h <;> rcases ey with j|j <;> simp_all
  have binary : Binary P (splice P q z x y) := by
    intro e
    have old := unit e
    rw [splice_load]
    by_cases hx : atVertex x e
    · have hy : ¬atVertex y e := disj e hx
      by_cases hz : atVertex z e
      · simpa [hx,hy,hz] using old
      · simp [hx,hy,hz,empty e (.inl hx) hz]
    · by_cases hy : atVertex y e
      · by_cases hz : atVertex z e
        · simpa [hx,hy,hz] using old
        · simp [hx,hy,hz,empty e (.inr hy) hz]
      · by_cases hz : atVertex z e
        · simp [hx,hy,hz,base e hz hx hy]
        · simpa [hx,hy,hz] using old
  have total := congrArg (fun w : Edge G → ℚ => ∑ e, w e) (funext (splice_load P q z x y))
  dsimp only at total
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,star_sum,star_sum,star_sum,
    mass_eq_card P unit,mass_eq_card P binary] at total
  refine ⟨binary,?_⟩
  exact_mod_cast (show ((support P (splice P q z x y)).card : ℚ) = (support P q).card + 3 by linarith)

#print axioms fill_triangle
#print axioms fill_path
end HeZhang.FacialMap.Sphere.Branch222
