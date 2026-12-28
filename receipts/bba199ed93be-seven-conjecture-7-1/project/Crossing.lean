import Prizmic

/-!
A lower bound for arbitrary degree sets, using only edges whose two
endpoint degrees lie strictly on opposite sides of a positive threshold.
-/

noncomputable section
namespace Prizmic

theorem weight_span (x a b y : ℕ) (hx : 0 < x) (hxa : x ≤ a) (hab : a ≤ b)
    (hby : b ≤ y) : weight a b ≤ weight x y := by
  have hx' : (0:ℝ) < x := by exact_mod_cast hx
  have hxa' : (x:ℝ) ≤ a := by exact_mod_cast hxa
  have hab' : (a:ℝ) ≤ b := by exact_mod_cast hab
  have hby' : (b:ℝ) ≤ y := by exact_mod_cast hby
  have ha := hx'.trans_le hxa'
  have hb := ha.trans_le hab'
  have h₁ : (0:ℝ) ≤ (a:ℝ) * y - (b:ℝ)*x := by
    exact sub_nonneg.mpr ((mul_le_mul hby' hxa' hx'.le (hb.le.trans hby')).trans
      (le_of_eq (mul_comm _ _)))
  have h₂ : (0:ℝ) ≤ (b:ℝ) * y - (a:ℝ)*x := by
    exact sub_nonneg.mpr (mul_le_mul hab' (hxa'.trans (hab'.trans hby')) hx'.le hb.le)
  unfold weight
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  nlinarith only [mul_nonneg h₁ h₂]

theorem weight_min (x y : ℕ) (hx : 0 < x) (hy : 0 < y) :
    1 / Real.sqrt 2 ≤ weight x y := by
  rcases le_total x y with h|h
  · rw [← weight_diag x hx]
    exact weight_span x x x y hx le_rfl le_rfl h
  · have hsym : weight x y = weight y x := by
      unfold weight
      rw [add_comm ((x:ℝ)^2), add_comm (x:ℝ)]
    rw [hsym, ← weight_diag y hy]
    exact weight_span y y y x hy le_rfl le_rfl h

def straddles (R x y : ℕ) : ℕ :=
  if (x < R ∧ R < y) ∨ (y < R ∧ R < x) then 1 else 0

theorem edge_lower (R x y : ℕ) (hx : 0 < x) (hy : 0 < y) :
    1 / Real.sqrt 2 + (straddles R x y : ℝ) * g (R-1) (R+1) ≤ weight x y := by
  unfold straddles
  split
  · next h =>
      simp only [Nat.cast_one, one_mul, g]
      have hw : weight (R-1) (R+1) ≤ weight x y := by
        rcases h with h|h
        · exact weight_span _ _ _ _ hx (by omega) (by omega) (by omega)
        · have hsym : weight x y = weight y x := by
            unfold weight
            rw [add_comm ((x:ℝ)^2), add_comm (x:ℝ)]
          rw [hsym]
          exact weight_span _ _ _ _ hy (by omega) (by omega) (by omega)
      linarith only [hw]
  · simpa using weight_min x y hx hy

def spans (R : ℕ) (E : Edges) : ℕ :=
  ((ends E).map fun p => straddles R p.1 p.2).sum

theorem lower_from_spans (R : ℕ) (E : Edges) :
    (E.length:ℝ) / Real.sqrt 2 + (spans R E : ℝ) * g (R-1) (R+1) ≤ dso E := by
  have hl : (ends E).length = E.length := by simp [ends]
  have hpos : ∀ p ∈ ends E, 0 < p.1 ∧ 0 < p.2 := by
    intro p hp
    obtain ⟨⟨x,y⟩,hm,rfl⟩ := List.mem_map.mp hp
    constructor
    · exact List.length_pos_of_mem (a := (x,y)) (List.mem_filter.mpr ⟨hm,by simp⟩)
    · exact List.length_pos_of_mem (a := (x,y)) (List.mem_filter.mpr ⟨hm,by simp⟩)
  unfold dso spans
  rw [← hl]
  clear hl
  generalize ends E = es at hpos ⊢
  induction es with
  | nil => simp
  | cons p es ih =>
    obtain ⟨hx,hy⟩ := hpos p (by simp)
    specialize ih (fun e he => hpos e (by simp [he]))
    simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_one]
    rw [add_div, add_mul]
    linarith only [ih, edge_lower R p.1 p.2 hx hy]

/-- For arbitrary connected simple graphs, two or more low-to-high edges
suffice to force the conjectured lower bound. -/
theorem at_least_two_spans {R n m : ℕ} {E : Edges}
    (hR : 2 ≤ R) (hv : Valid n m E) (h : 2 ≤ spans R E) :
    predicted m R ≤ dso E := by
  have hp : 0 ≤ g (R-1) (R+1) := sub_nonneg.mpr
    (weight_min _ _ (by omega) (by omega))
  have hbase := lower_from_spans R E
  rw [hv.1] at hbase
  unfold predicted
  exact le_trans (add_le_add_right (mul_le_mul_of_nonneg_right
    (show (2:ℝ) ≤ spans R E by exact_mod_cast h) hp) _) hbase

end Prizmic
end

#print axioms Prizmic.at_least_two_spans
