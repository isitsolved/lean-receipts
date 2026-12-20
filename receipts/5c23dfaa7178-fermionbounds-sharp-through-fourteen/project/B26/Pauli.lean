import B26.Density

/-! The complex Pauli bound and the exact two-particle Yang bound as a
check on the unrestricted parity reduction. -/
namespace B26.Fock
noncomputable section
open Finset
open scoped ComplexConjugate
variable {ι : Type*} [LinearOrder ι] [Fintype ι]

def annihilate (u : ι → ℂ) (y : State ι) := ∑ i, conj (u i) • ann i y
def create (u : ι → ℂ) (y : State ι) := ∑ i, u i • cre i y

omit [LinearOrder ι] in
lemma c_ip (a : ℂ) (x y : State ι) :
    ip (a • x) y = ip x (conj a • y) := by
  unfold ip
  refine sum_congr rfl fun t _ => ?_
  simp only [Pi.smul_apply,smul_eq_mul,map_mul]
  congr 1; ring

omit [Fintype ι] in
lemma ann_scale (i : ι) (a : ℂ) (x : State ι) : ann i (a • x) = a • ann i x := by
  funext s
  by_cases h : i ∈ s <;> simp [ann,h,mul_left_comm]

lemma adj_c (u : ι → ℂ) (x y : State ι) : ip (create u x) y = ip x (annihilate u y) := by
  rw [create,annihilate,ip_sum,ip_comm x,ip_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [c_ip,adjoint,ann_scale,ip_comm]

lemma car_c (u : ι → ℂ) (y : State ι) :
    annihilate u (create u y) + create u (annihilate u y) =
    (∑ i, ‖u i‖^2) • y := by
  have f (i : ι) : ann i (create u y) = ∑ j, u j • ann i (cre j y) := by
    funext s
    by_cases h : i ∈ s <;> simp [create,ann,h,Finset.sum_apply,mul_sum,mul_left_comm]
  have g (i : ι) : cre i (annihilate u y) = ∑ j, conj (u j) • cre i (ann j y) := by
    funext s
    by_cases h : i ∈ s <;> simp [annihilate,cre,h,Finset.sum_apply,mul_sum,mul_left_comm]
  conv_lhs => lhs; rw [annihilate]; simp only [f,smul_sum]
  conv_lhs => rhs; rw [create]; simp only [g,smul_sum]; rw [sum_comm]
  rw [← sum_add_distrib,sum_smul]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib,sum_eq_single i]
  · rw [smul_comm (u i) (conj (u i)),← smul_add,← smul_add,car_index,if_pos rfl,
        smul_smul,Complex.conj_mul']
    funext s
    simp [Complex.real_smul]
  · intro j _ hj
    rw [smul_comm (u j) (conj (u i)),← smul_add,← smul_add,car_index,if_neg (Ne.symm hj),
      smul_zero,smul_zero]
  · simp

lemma create_bound (u : ι → ℂ) (y : State ι) :
    sq (create u y) ≤ (∑ i, ‖u i‖^2) * sq y := by
  have h := congrArg (fun t => ip t y) (car_c u y)
  simp only [ip_add,ip_smul,adj_c] at h
  rw [ip_comm (annihilate u (create u y)), ← adj_c] at h
  have h' := sq_nn (annihilate u y)
  unfold sq at h' ⊢
  linarith

omit [Fintype ι] [LinearOrder ι] in
lemma singleton_sum {R : Type*} [AddCommMonoid R] (s : Finset ι) (f : Finset ι → R)
    (h : ∀ a, a.card ≠ 1 → f a = 0) :
    ∑ a ∈ s.powerset, f a = ∑ i ∈ s, f {i} := by
  have sub : s.powersetCard 1 ⊆ s.powerset :=
    fun _ ht => mem_powerset.mpr (mem_powersetCard.mp ht).1
  rw [← sum_subset sub (fun t ht hn =>
    h t fun e => hn (mem_powersetCard.mpr ⟨mem_powerset.mp ht,e⟩)), powersetCard_one,sum_map]
  rfl

lemma wedge_one {x : State ι} (hx : Degree 1 x) (y : State ι) :
    wedge x y = create (fun i => x {i}) y := by
  funext s
  rw [wedge, singleton_sum _ _ (by intro a ha; rw [hx a ha,mul_zero,zero_mul]),
      create,Finset.sum_apply]
  have sub := subset_univ s
  rw [← sum_subset sub (f := fun i => (x {i} • cre i y) s) (by
    intro i _ hi; simp [cre,hi])]
  refine sum_congr rfl fun i hi => ?_
  simp [sign,sdiff_singleton_eq_erase,phase_erase,cre,hi,mul_comm,mul_left_comm]

theorem pauli (q : ℕ) : Bound ι 1 q 1 := by
  intro x y hx _
  rw [wedge_one hx,one_mul,sq_eq x,← powerset_univ,
    singleton_sum _ _ (by intro s hs; simp [hx s hs])]
  exact create_bound _ _

theorem yang_two {m n : ℕ} (hm : Fintype.card ι = 2*m) (hn : n ≤ m) (hn1 : 1 ≤ n) :
    DensityBound ι (2*n) 2 (catalogue m n 2) := by
  apply density_step (k := 1) hm hn (le_refl _) hn1
  have e : DensityBound ι (1+(2*n-1)) 1 1 :=
    (density_iff zero_le_one).mpr (pauli _)
  rw [show 1+(2*n-1) = 2*n by omega] at e
  simpa [catalogue] using e

end
end B26.Fock
