module
public import Localisation_I_Dyson_v001
/-! Construct the time-reversal symmetric isometric group for real hopping. -/
@[expose] public section
noncomputable section
namespace Ballistic
open Filter Set MeasureTheory
open scoped Topology ComplexConjugate ComplexInnerProductSpace lp
variable {ι : Type*} {L : Op ι} {q : ι → ℝ}

structure RealHop (L : Op ι) : Prop where
  sym : ∀ u v, ⟪L u,v⟫ = ⟪u,L v⟫
  real : ∀ u, K (L u) = L (K u)

theorem hopReal (d : ℕ) : RealHop (hopping d) := by
  refine ⟨hopSymm,?_⟩
  intro x; apply lp.ext; funext i
  simp only [K_apply,hopping,FunLike.coe_sum,Finset.sum_apply,FunLike.coe_add,Pi.add_apply,
    map_sum,map_add]
  rfl

theorem R_move (q : ι → ℝ) (t : ℝ) (x y : Space ι) :
    ⟪R q (-t) x,y⟫ = ⟪x,R q t y⟫ := by
  rw [← R_ip q t (R q (-t) x) y,R_add,add_neg_cancel,R_zero]

def PathEq (L : Op ι) (q : ι → ℝ) (u : ℝ → Space ι) : Prop :=
  ∀ t, HasDerivAt u (fieldOp L q t (u t)) t

theorem paired (hl : RealHop L) {u v : ℝ → Space ι} (hu : PathEq L q u)
    (hv : PathEq L q v) (t : ℝ) : ⟪u t,v t⟫ = ⟪u 0,v 0⟫ := by
  have hd : ∀ s, HasDerivAt (fun r => ⟪u r,v r⟫) 0 s := by
    intro s
    convert (hu s).inner ℂ (hv s) using 1
    rw [field_at,field_at,inner_smul_left,inner_smul_right,R_move,hl.sym,
       ← R_ip q s (u s) (R q (-s) _),R_add,add_neg_cancel,R_zero,map_neg,Complex.conj_I]
    ring
  exact is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt)
    (fun r => (hd r).deriv) t 0

theorem uniquePath (hl : RealHop L) {u v : ℝ → Space ι} (hu : PathEq L q u)
    (hv : PathEq L q v) (eq : u 0 = v 0) (t : ℝ) : u t = v t := by
  have hw : PathEq L q (fun s => u s - v s) := by
    intro s; rw [map_sub]; exact (hu s).sub (hv s)
  have he := paired hl hw hw t
  rw [eq,sub_self,inner_zero_left] at he
  exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℂ)).mp he)

theorem wave_eq (L : Op ι) (q : ι → ℝ) (x : Space ι) : PathEq L q (wave L x q) :=
  wave_d L x q

def evolve (L : Op ι) (q : ι → ℝ) (t : ℝ) (x : Space ι) :=
  R q t (wave L x q t)

@[simp] theorem evolve_start (L : Op ι) (q : ι → ℝ) (x : Space ι) :
    evolve L q 0 x = x := by simp [evolve]

theorem evolve_ip (hl : RealHop L) (q : ι → ℝ) (t : ℝ) (x y : Space ι) :
    ⟪evolve L q t x,evolve L q t y⟫ = ⟪x,y⟫ := by
  rw [evolve,evolve,R_ip,paired hl (wave_eq L q _) (wave_eq L q _),wave_zero,wave_zero]

theorem evolve_grp (hl : RealHop L) (q : ι → ℝ) (t s : ℝ) (x : Space ι) :
    evolve L q t (evolve L q s x) = evolve L q (t+s) x := by
  have h : PathEq L q (fun r => R q s (wave L x q (r+s))) := by
    intro r
    have hd := (wave_d L x q (r+s)).scomp r ((hasDerivAt_id' r).add_const s)
    have hd' := ((R q s).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt r hd
    have eq : ∀ y, R q s (fieldOp L q (r+s) y) = fieldOp L q r (R q s y) := by
      intro y
      rw [field_at,field_at,map_smul,R_add,R_add,show s + -(r+s) = -r by ring]
    simpa only [Function.comp_def,one_smul,ContinuousLinearMap.coe_restrictScalars',eq] using! hd'
  have e : wave L (evolve L q s x) q t = R q s (wave L x q (t+s)) :=
    uniquePath hl (wave_eq L q _) h (by rw [wave_zero,zero_add]; rfl) t
  rw [evolve,e,R_add]; rfl

theorem conjIP (x y : Space ι) : ⟪K x,K y⟫ = ⟪y,x⟫ := by
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
  apply tsum_congr; intro i
  change conj (y i) * conj (conj (x i)) = x i * conj (y i)
  simp [mul_comm]

def conjMap : Space ι →L[ℝ] Space ι :=
  LinearMap.mkContinuous (𝕜 := ℝ)
    { toFun := K
      map_add' := fun x y => by apply lp.ext; funext; simp
      map_smul' := fun c x => by apply lp.ext; funext; simp [Complex.real_smul] } 1
    (by
      intro x; change ‖K x‖ ≤ 1 * ‖x‖
      rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),conjIP,← norm_eq_sqrt_re_inner,one_mul])

theorem K_rotate (q : ι → ℝ) (s : ℝ) (x : Space ι) : K (R q s x) = R q (-s) (K x) := by
  apply lp.ext; funext i
  simp only [K_apply,R_at,phase,map_mul,← Complex.exp_conj,Complex.conj_ofReal,map_neg,
    Complex.conj_I,Complex.ofReal_neg,neg_neg]
  rw [neg_mul,neg_mul, mul_neg,neg_neg]

theorem field_reverse (hl : RealHop L) (q : ι → ℝ) (s : ℝ) (x : Space ι) :
    K (fieldOp L q (-s) x) = -fieldOp L q s (K x) := by
  have k : ∀ y : Space ι, K (-Complex.I • y) = -(-Complex.I • K y) := by
    intro y; apply lp.ext; funext; simp
  rw [field_at,field_at,k,K_rotate,hl.real,K_rotate,neg_neg,neg_neg]

theorem evolve_reverse (hl : RealHop L) (q : ι → ℝ) (t : ℝ) (x : Space ι) :
    evolve L q t (K x) = K (evolve L q (-t) x) := by
  have h : PathEq L q (fun s => K (wave L x q (-s))) := by
    intro s
    have hd := (wave_d L x q (-s)).scomp s (hasDerivAt_id' s).neg
    have hh := conjMap.hasFDerivAt.comp_hasDerivAt s hd
    have kn : ∀ y : Space ι, conjMap y = K y := fun _ => rfl
    have kg : ∀ y : Space ι, K (-y) = -K y := fun y => map_neg conjMap y
    simpa only [Function.comp_def,neg_smul,one_smul,map_neg,kn,kg,field_reverse hl,
      neg_neg,Pi.neg_apply] using! hh
  have he := uniquePath hl (wave_eq L q (K x)) h (by simp) t
  rw [evolve,evolve,K_rotate,neg_neg,he]

def evolution (hl : RealHop L) (q : ι → ℝ) : Flow (Space ι) K where
  U t := LinearMap.mkContinuous (𝕜 := ℂ)
    { toFun := evolve L q t
      map_add' := fun x y => by
        have h : PathEq L q (fun s => wave L x q s + wave L y q s) := by
          intro s; rw [map_add]; exact (wave_d ..).add (wave_d ..)
        rw [evolve,uniquePath hl (wave_eq L q (x+y)) h (by simp) t,map_add]; rfl
      map_smul' := fun c x => by
        have h : PathEq L q (fun s => c • wave L x q s) := by
          intro s; rw [map_smul]; exact (wave_d ..).const_smul c
        rw [evolve,uniquePath hl (wave_eq L q (c • x)) h (by simp) t,map_smul]; rfl }
    1 (by
      intro x; change ‖evolve L q t x‖ ≤ 1*‖x‖
      rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),evolve_ip hl,← norm_eq_sqrt_re_inner,one_mul])
  init := evolve_start L q
  ip := evolve_ip hl q
  rev := by
    intro t x y
    change ⟪K x,evolve L q t (K y)⟫ = ⟪y,evolve L q t x⟫
    rw [evolve_reverse hl,conjIP,← evolve_ip hl q t (evolve L q (-t) y) x,
      evolve_grp hl,add_neg_cancel,evolve_start]

theorem evolution_group (hl : RealHop L) (q : ι → ℝ) : GroupLaw (evolution hl q) :=
  evolve_grp hl q
#print axioms evolution_group
end Ballistic
