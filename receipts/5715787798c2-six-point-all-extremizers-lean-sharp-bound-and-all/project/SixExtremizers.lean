import SixEquality

noncomputable section
namespace SixEquality

/-- The ten representatives for the three-subset/complement pairs. -/
def side : H → Finset V := ![{0,1,2}, {0,1,3}, {0,1,4}, {0,1,5}, {0,2,3}, {0,2,4}, {0,2,5}, {0,3,4}, {0,3,5}, {0,4,5}]

private theorem side_card : ∀ i : H, (side i).card = 3 := by decide +kernel
private theorem complement_card : ∀ i : H, (side i)ᶜ.card = 3 := by decide +kernel
private theorem all_sides :
    ∀ A : Finset V, A.card=3 → ∃ i : H, A = side i ∨ A = (side i)ᶜ := by decide +kernel

private theorem sign_by_side (i : H) (v : V) :
    sign i v = if v ∈ side i then 1 else -1 := by
  fin_cases i <;> fin_cases v <;> norm_num [sign,side] <;> decide

/-- Pick three of the six vertices. The edge weights are the displayed
positive-side, negative-side and cross-side constants. Their common scale
is immaterial in the homogeneous original inequality. -/
def standardWeight (A : Finset V) (k : Edge) : ℝ :=
  if (endpoints k).1 ∈ A then
    if (endpoints k).2 ∈ A then Real.sqrt 44/3+1 else -Real.sqrt 44/6
  else
    if (endpoints k).2 ∈ A then -Real.sqrt 44/6 else Real.sqrt 44/3-1

private theorem positive_family (i : H) (c : ℝ) :
    familyWeight i (Real.sqrt 44*c) c = fun k => c*standardWeight (side i) k := by
  funext k
  unfold familyWeight standardWeight
  rw [sign_by_side,sign_by_side]
  split_ifs <;> ring

private theorem negative_family (i : H) (c : ℝ) :
    familyWeight i (Real.sqrt 44*c) (-c) = fun k => c*standardWeight (side i)ᶜ k := by
  funext k
  unfold familyWeight standardWeight
  rw [sign_by_side,sign_by_side]
  simp only [Finset.mem_compl]
  split_ifs <;> ring

private theorem moment_pos_iff (w : Edge → ℝ) :
    0 < moment w 2 ↔ ∃ k, w k ≠ 0 := by
  constructor
  · intro hp
    by_contra! he
    have hL : ∀ i, left w i = 0 := by intro i; fin_cases i <;> simp [left,he]
    have hR : ∀ i, right w i = 0 := by intro i; fin_cases i <;> simp [right,he]
    simp [moment,hL,hR] at hp
  · rintro ⟨k,hk⟩
    by_contra! hn
    rw [moment_eq,total_two,halfDiff_eq,projected_squares _ (centered w)] at hn
    have hm := sq_nonnegative (mean w)
    have hx := sq_nonnegative (xcoord w)
    have hm0 : ∀ j, mean w j = 0 := by
      intro j
      have := single_sq_le (mean w) j
      nlinarith [sq_nonneg (mean w j)]
    have hx0 : ∀ j, xcoord w j = 0 := by
      intro j
      have := single_sq_le (xcoord w) j
      nlinarith [sq_nonneg (xcoord w j)]
    have he := congrFun (recover_original w) k
    simp [recover,hm0,hx0] at he
    exact hk he.symm

/-- All nonzero equality cases, in the original fifteen edge variables.
Exactly the nonzero multiples of permutations of one fixed 3+3 assignment
attain equality. The left and right sides use no auxiliary hypotheses. -/
theorem all_nonzero_extremizers (w : Edge → ℝ) :
    ((∃ k, w k ≠ 0) ∧ 124*moment w 4 = 71*(moment w 2)^2) ↔
    ∃ A : Finset V, A.card = 3 ∧ ∃ c : ℝ, c ≠ 0 ∧
      w = fun k => c * standardWeight A k := by
  rw [← moment_pos_iff,extremizers_iff]
  have hroot : (Real.sqrt 44)^2=(44:ℝ) := Real.sq_sqrt (by norm_num)
  constructor
  · rintro ⟨i,u,t,ht,hu,rfl⟩
    have hp : (u-Real.sqrt 44*t)*(u+Real.sqrt 44*t)=0 := by
      calc
        _ = u^2-(Real.sqrt 44)^2*t^2 := by ring
        _ = 0 := by rw [hu,hroot]; ring
    rcases mul_eq_zero.mp hp with hp | hn
    · rw [sub_eq_zero.mp hp]
      exact ⟨side i,side_card i,t,ht,positive_family i t⟩
    · have h : u = Real.sqrt 44 * (-t) := by linarith only [hn]
      rw [h]
      exact ⟨(side i)ᶜ,complement_card i,-t,neg_ne_zero.mpr ht,by simpa using negative_family i (-t)⟩
  · rintro ⟨A,hA,c,hc,rfl⟩
    obtain ⟨i,hi|hi⟩ := all_sides A hA
    · subst A
      exact ⟨i,Real.sqrt 44*c,c,hc,by rw [mul_pow,hroot],(positive_family i c).symm⟩
    · subst A
      exact ⟨i,Real.sqrt 44*c,-c,neg_ne_zero.mpr hc,by rw [mul_pow,hroot]; ring,
        (negative_family i c).symm⟩

end SixEquality

#print axioms SixEquality.all_nonzero_extremizers
