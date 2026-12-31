import Physics.Inference.Scores

section
namespace Equilibrium.ThermalTable
noncomputable section
open Finset
set_option maxHeartbeats 850000
variable {ι : Type*} [Fintype ι]

def Prob (p : ι → ℝ) : Prop := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1
def Full (g : ι → ℝ) : Prop := (∀ i, 0 < g i) ∧ ∑ i, g i = 1
theorem Full.prob {g : ι → ℝ} (h : Full g) : Prob g := ⟨fun i => (h.1 i).le,h.2⟩

def KL (p g : ι → ℝ) := ∑ i, p i * Real.log (p i / g i)
def energy (E p : ι → ℝ) := ∑ i, p i * E i
def entropy (p : ι → ℝ) := -(∑ i, p i * Real.log (p i))
def cost (b : ℝ) (E p : ι → ℝ) := b * energy E p - entropy p

theorem tangent_strict {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (ne : x ≠ y) :
    x - y < x * Real.log (x / y) := by
  rcases hx.eq_or_lt with h|h
  · rw [←h,zero_mul]; linarith
  have lt := mul_lt_mul_of_pos_left
    (Real.log_lt_sub_one_of_pos (div_pos hy h) (fun he => ne ((div_eq_one_iff_eq h.ne').mp he).symm)) h
  rw [Real.log_div hy.ne' h.ne',mul_sub x (y/x),mul_div_cancel₀ _ h.ne'] at lt
  rw [Real.log_div h.ne' hy.ne']
  linarith

theorem tangent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) : x - y ≤ x * Real.log (x / y) := by
  by_cases e : x = y
  · rw [e,sub_self,div_self hy.ne',Real.log_one,mul_zero]
  · exact (tangent_strict hx hy e).le

variable {p g : ι → ℝ}
theorem KL_self (hg : Full g) : KL g g = 0 := by
  apply sum_eq_zero
  intro i _
  rw [div_self (hg.1 i).ne',Real.log_one,mul_zero]

theorem KL_pos (hp : Prob p) (hg : Full g) (ne : p ≠ g) : 0 < KL p g := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  have h : (∑ j, (p j - g j)) < KL p g := by
    apply sum_lt_sum (fun j _ => tangent (hp.1 j) (hg.1 j))
    exact ⟨i,mem_univ _,tangent_strict (hp.1 i) (hg.1 i) hi⟩
  rwa [sum_sub_distrib,hp.2,hg.2,sub_self] at h

theorem KL_nonneg (hp : Prob p) (hg : Full g) : 0 ≤ KL p g := by
  by_cases h : p = g
  · exact h ▸ (KL_self hg).ge
  · exact (KL_pos hp hg h).le

theorem KL_zero (hp : Prob p) (hg : Full g) : KL p g = 0 ↔ p = g :=
  ⟨fun he => by_contra fun ne => (KL_pos hp hg ne).ne' he,
    by rintro rfl; exact KL_self hg⟩

def Z (b : ℝ) (E : ι → ℝ) := ∑ i, Real.exp (-(b*E i))
def gibbs (b : ℝ) (E : ι → ℝ) (i : ι) := Real.exp (-(b*E i)) / Z b E

variable [Nonempty ι]
theorem Z_pos (b : ℝ) (E : ι → ℝ) : 0 < Z b E :=
  sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty

theorem gibbs_full (b : ℝ) (E : ι → ℝ) : Full (gibbs b E) := by
  refine ⟨fun i => div_pos (Real.exp_pos _) (Z_pos _ _),?_⟩
  unfold gibbs
  rw [←Finset.sum_div]
  exact div_self (Z_pos _ _).ne'

theorem gap_identity (hp : Prob p) (b : ℝ) (E : ι → ℝ) :
    KL p (gibbs b E) = cost b E p + Real.log (Z b E) := by
  unfold KL cost energy entropy
  calc
    _ = ∑ i, (b * (p i * E i) + p i * Real.log (p i)) + ∑ i, p i * Real.log (Z b E) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      by_cases he : p i = 0
      · simp [he]
      · rw [Real.log_div he (gibbs_full b E |>.1 i).ne',gibbs,
            Real.log_div (Real.exp_pos _).ne' (Z_pos b E).ne',Real.log_exp]
        ring
    _ = _ := by rw [sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,hp.2]; ring

theorem free_gap (hp : Prob p) (b : ℝ) (E : ι → ℝ) :
    cost b E p - cost b E (gibbs b E) = KL p (gibbs b E) := by
  have e := gap_identity (gibbs_full b E).prob b E
  rw [KL_self (gibbs_full b E)] at e
  rw [gap_identity hp]
  linarith

def Minimizes (b : ℝ) (E p : ι → ℝ) : Prop :=
  Prob p ∧ ∀ q, Prob q → cost b E p ≤ cost b E q

theorem optimum (b : ℝ) (E : ι → ℝ) :
    Minimizes b E p ↔ p = gibbs b E := by
  have hf := gibbs_full b E
  constructor
  · rintro ⟨hp,best⟩
    by_contra ne
    have pos := KL_pos hp hf ne
    rw [←free_gap hp] at pos
    exact (not_lt.mpr (best _ hf.prob)) (sub_pos.mp pos)
  · rintro rfl
    refine ⟨hf.prob, fun q h => sub_nonneg.mp ?_⟩
    rw [free_gap h]
    exact KL_nonneg h hf

end
end Equilibrium.ThermalTable
end

section
/-! Which finite transitions can reduce relative free energy for every
input? The answer ranges over every stochastic matrix, including those
with zeros. It does not designate a transition of the field. -/
namespace Equilibrium.ThermalTable
noncomputable section
open Finset
set_option maxHeartbeats 850000
variable {ι : Type*} [Fintype ι]

def Channel (K : ι → ι → ℝ) := ∀ i, Prob (K i)
def push (K : ι → ι → ℝ) (p : ι → ℝ) (j : ι) := ∑ i, p i * K i j

variable {p g : ι → ℝ} {K : ι → ι → ℝ}

theorem push_prob (hk : Channel K) (hp : Prob p) : Prob (push K p) := by
  constructor
  · intro j
    exact sum_nonneg fun i _ => mul_nonneg (hp.1 i) ((hk i).1 j)
  · unfold push
    rw [sum_comm]
    simp_rw [← Finset.mul_sum,fun i => (hk i).2,mul_one]
    exact hp.2

theorem support_line {a r z : ℝ} (ha : 0 ≤ a) (hr : 0 < r) (hz : 0 < z) :
    a * Real.log z + a - r * z ≤ a * Real.log (a / r) := by
  by_cases he : a = 0
  · rw [he,zero_mul,zero_add,zero_mul]; linarith [mul_pos hr hz]
  have h := tangent ha (mul_pos hr hz)
  rw [Real.log_div he (mul_pos hr hz).ne',Real.log_mul hr.ne' hz.ne'] at h
  rw [Real.log_div he hr.ne']
  linarith

theorem column (hp : Prob p) (hg : Full g) (hk : Channel K) (fix : push K g = g) (j : ι) :
    push K p j * Real.log (push K p j / g j) ≤
      ∑ i, p i * Real.log (p i / g i) * K i j := by
  rcases (push_prob hk hp).1 j |>.eq_or_lt with hz|hz
  · have h : ∀ i, p i * K i j = 0 :=
      fun i => (sum_eq_zero_iff_of_nonneg (s := univ)
        (fun l _ => mul_nonneg (hp.1 l) ((hk l).1 j))).mp hz.symm i (mem_univ _)
    rw [←hz,zero_mul]
    apply le_of_eq
    symm
    exact sum_eq_zero fun i _ => by rw [mul_right_comm,h i,zero_mul]
  let z := push K p j / g j
  have pz : 0 < z := div_pos hz (hg.1 j)
  have h : (∑ i, (p i * Real.log z + p i - g i * z) * K i j) ≤
      ∑ i, p i * Real.log (p i / g i) * K i j :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (support_line (hp.1 i) (hg.1 i) pz)
      ((hk i).1 j)
  have calcSum : (∑ i, (p i * Real.log z + p i - g i * z) * K i j) =
      push K p j * Real.log z + push K p j - push K g j * z := by
    unfold push
    simp only [sub_mul,add_mul,sum_sub_distrib,sum_add_distrib,Finset.sum_mul]
    simp_rw [mul_right_comm (p _) (Real.log z),mul_right_comm (g _) z]
  rw [calcSum,fix,show g j * z = push K p j from mul_div_cancel₀ _ (hg.1 j).ne',
    add_sub_cancel_right] at h
  exact h

theorem KL_channel (hg : Full g) (hk : Channel K) :
    (∀ p, Prob p → KL (push K p) g ≤ KL p g) ↔ push K g = g := by
  constructor
  · intro h
    have v := h g hg.prob
    rw [KL_self hg] at v
    exact (KL_zero (push_prob hk hg.prob) hg).mp
      (le_antisymm v (KL_nonneg (push_prob hk hg.prob) hg))
  · intro e p hp
    apply (sum_le_sum (fun j _ => column hp hg hk e j)).trans
    rw [sum_comm]
    simp_rw [← Finset.mul_sum,fun i => (hk i).2,mul_one]
    exact le_rfl

theorem dissipates [Nonempty ι] (b : ℝ) (E : ι → ℝ) (hk : Channel K) :
    (∀ p, Prob p → cost b E (push K p) ≤ cost b E p) ↔
      push K (gibbs b E) = gibbs b E := by
  rw [← KL_channel (gibbs_full b E) hk]
  apply forall_congr'
  intro p
  apply forall_congr'
  intro hp
  rw [← free_gap hp,← free_gap (push_prob hk hp),sub_le_sub_iff_right]

theorem energy_transfer (K : ι → ι → ℝ) (E p : ι → ℝ) :
    energy E (push K p) = ∑ i, p i * energy E (K i) := by
  unfold energy push
  simp_rw [Finset.sum_mul]
  rw [sum_comm]
  simp_rw [mul_assoc,Finset.mul_sum]

theorem conserves (K : ι → ι → ℝ) (E : ι → ℝ) :
    (∀ p, Prob p → energy E (push K p) = energy E p) ↔
      ∀ i, energy E (K i) = E i := by
  constructor
  · classical
    intro h i
    let p := fun j : ι => if j=i then (1:ℝ) else 0
    have hp : Prob p := ⟨fun j => by unfold p; split <;> simp, by simp [p]⟩
    have u := h p hp
    rw [energy_transfer] at u
    simpa [energy,p] using u
  · intro e p _
    rw [energy_transfer]; simp_rw [e]; rfl

end
end Equilibrium.ThermalTable
end

section
namespace Equilibrium.Heat
noncomputable section
open FieldTheory.Vacuum FieldTheory.Vacuum.WeylBasis FieldTheory.Vacuum.WeylOccupation
open scoped ComplexOrder Topology
open Filter
local notation "A" => FieldAlgebra
local notation "St" => State FieldAlgebra
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000

def plus (i : Mode) := decide (0 < omega i)
def lower : Mode → A := signedAnnihilator plus algebraMode
def number (i : Mode) : A := star (lower i) * lower i
def gap (i : Mode) := |omega i|
theorem gap_pos (i : Mode) : 0 < gap i := abs_pos.mpr (frequency_nonzero i)

theorem exchange : Exchange lower :=
  relabel_exchange _ _ algebraMode_exchange

theorem mixed (i : Mode) : lower i * star (lower i) + number i = 1 := by
  have h := exchange i (true,i)
  simp [letter,delta] at h
  rw [h,number]
  abel

theorem square (i : Mode) : lower i * lower i = 0 := by
  have h := exchange i (false,i)
  simp [letter,delta] at h
  have u : (2 : ℂ) • (lower i * lower i) = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp h
  exact (smul_eq_zero.mp u).resolve_left two_ne_zero

theorem anticomm (i j : Mode) : lower i * lower j = -(lower j * lower i) := by
  simpa [letter,delta] using exchange i (false,j)

theorem anticomm' {i j : Mode} (ne : i ≠ j) :
    lower i * star (lower j) = -(star (lower j) * lower i) := by
  simpa [letter,delta,ne] using exchange i (true,j)

/-- Generator form of thermal balance, including the limit at zero odds. -/
def Cyclic (φ : St) (i : Mode) (r : ℝ) : Prop :=
  ∀ x, φ (x * lower i) = (r:ℂ) * φ (lower i * x)

def Fits (q : Mode → ℝ) (φ : St) : Prop := φ 1 = 1 ∧ ∀ i, Cyclic φ i (q i)
variable {φ ψ : St} {i j : Mode} {r q : ℝ}

theorem Cyclic.dual (h : Cyclic φ i r) (x : A) :
    φ (star (lower i) * x) = (r:ℂ) * φ (x * star (lower i)) := by
  simpa [← map_star, mul_comm] using congrArg star (h (star x))

theorem vacuumCyclic : Fits (fun _ => 0) completedWeylState := by
  have s := (Equilibrium.complete ⟨1,zero_lt_one⟩ answer).mpr rfl
  have h : Equilibrium.reads Set.univ completedWeylState := s.2.1
  refine ⟨h.1, fun k x => ?_⟩
  have mix (l : Mode) : algebraMode l * star (algebraMode l) +
      star (algebraMode l) * algebraMode l = 1 := by
    simpa [letter] using algebraMode_exchange (false,l) (true,l)
  have rd (l : Mode) : completedWeylState (algebraMode l * star (algebraMode l)) =
      if plus l then 1 else 0 := by simpa [plus] using h.2 l (Set.mem_univ _)
  have hx := signed_null plus algebraMode _ h.1 mix rd k
  simpa [lower] using null_right _ _ hx x

def fill (φ : St) (j : Mode) (q : ℝ) (hq : 0 ≤ q) : St where
  toLinearMap :=
    { toFun := fun x => (((1+q)⁻¹ : ℝ):ℂ) * (φ x + (q:ℂ) * φ (lower j * x * star (lower j)))
      map_add' := by
        intro a b
        simp only [mul_add,add_mul,map_add]
        ring
      map_smul' := by
        intro c x
        simp only [mul_smul_comm,smul_mul_assoc,map_smul,smul_eq_mul,RingHom.id_apply]
        ring }
  monotone' := by
    intro x y h
    apply mul_le_mul_of_nonneg_left _ (Complex.zero_le_real.mpr (inv_nonneg.mpr (by positivity)))
    exact add_le_add (φ.monotone h) (mul_le_mul_of_nonneg_left
      (φ.monotone (star_right_conjugate_le_conjugate h _)) (Complex.zero_le_real.mpr hq))

theorem fill_apply (φ : St) (j : Mode) (q : ℝ) (hq : 0 ≤ q) (x : A) :
    fill φ j q hq x = (((1+q)⁻¹ : ℝ):ℂ) * (φ x + (q:ℂ) * φ (lower j * x * star (lower j))) := rfl

theorem fill_unit (h : Cyclic φ j 0) (e : φ 1 = 1) (hq : 0 ≤ q) :
    fill φ j q hq 1 = 1 := by
  have z : φ (number j) = 0 := by simpa [number] using h (star (lower j))
  have p := congrArg φ (mixed j)
  rw [map_add,z,add_zero,e] at p
  rw [fill_apply,e,mul_one,p,mul_one,Complex.ofReal_inv,Complex.ofReal_add,Complex.ofReal_one]
  exact inv_mul_cancel₀ (by exact_mod_cast (show (1:ℝ) + q ≠ 0 by positivity))

theorem fill_here (h : Cyclic φ j 0) (hq : 0 ≤ q) :
    Cyclic (fill φ j q hq) j q := by
  intro x
  have z (v : A) : φ (v * lower j) = 0 := by simpa using h v
  have p : lower j * (x * lower j) * star (lower j) =
      lower j * x - (lower j * x * star (lower j)) * lower j := by
    have t := eq_sub_of_add_eq (mixed j)
    rw [← mul_assoc, mul_assoc (lower j * x),t, mul_sub,mul_one,number,← mul_assoc]
  rw [fill_apply,fill_apply,z,p,map_sub,z,← mul_assoc (lower j) (lower j),square,
    zero_mul,zero_mul,map_zero]
  ring

theorem fill_else (h : Cyclic φ i r) (ne : i ≠ j) (hq : 0 ≤ q) :
    Cyclic (fill φ j q hq) i r := by
  intro x
  have a : lower j * (x * lower i) * star (lower j) =
      -((lower j * x * star (lower j)) * lower i) := by
    rw [← mul_assoc, mul_assoc (lower j * x),anticomm' ne,mul_neg,← mul_assoc]
  have b : lower j * (lower i * x) * star (lower j) =
      -(lower i * (lower j * x * star (lower j))) := by
    rw [← mul_assoc,anticomm j i,neg_mul,neg_mul]
    simp only [mul_assoc]
  rw [fill_apply,fill_apply,h,a,b,map_neg,map_neg,h]
  ring

def cutoff (q : Mode → ℝ) (s : Finset Mode) (i : Mode) := if i ∈ s then q i else 0
theorem finite (p : Mode → ℝ) (hp : ∀ i, 0 ≤ p i) (s : Finset Mode) :
    ∃ φ, Fits (cutoff p s) φ := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨completedWeylState,?_⟩
    rw [show cutoff p ∅ = fun _ => 0 by funext k; simp [cutoff]]
    exact vacuumCyclic
  | @insert j s hj ih =>
    obtain ⟨χ,e,hχ⟩ := ih
    have u : Cyclic χ j 0 := by simpa [cutoff,hj] using hχ j
    refine ⟨fill χ j (p j) (hp j),fill_unit u e _,fun i => ?_⟩
    by_cases hij : i = j
    · subst i
      simpa [cutoff] using fill_here u (hp j)
    · simpa [cutoff,hij] using fill_else (hχ i) hij (hp j)

end
end Equilibrium.Heat
end

section
/-! Pointwise compactness on the full algebra. Every cluster point satisfies
the limiting cyclic equations. No continuity or vector-state ansatz is
required of a candidate. -/
namespace Equilibrium.Heat
noncomputable section
open FieldTheory.Vacuum FieldTheory.Vacuum.WeylBasis FieldTheory.Vacuum.WeylOccupation
open scoped ComplexOrder Topology
open Filter
local notation "A" => FieldAlgebra
local notation "St" => State FieldAlgebra
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000

def envelope : Set (A → ℂ) := { f | ∀ x, f x ∈ Metric.closedBall (0 : ℂ) ‖x‖ }

theorem compact : IsCompact envelope :=
  isCompact_pi_infinite fun x => isCompact_closedBall (0 : ℂ) ‖x‖

theorem bounded (φ : St) (u : φ 1 = 1) : (fun x => φ x) ∈ envelope := by
  intro x
  rw [Metric.mem_closedBall, dist_zero_right]
  have cs := PositiveLinearMap.norm_map_star_mul_sq_le φ (1 : A) x
  have bd := PositiveLinearMap.norm_apply_le_of_nonneg φ _ (star_mul_self_nonneg x)
  rw [star_one,one_mul,one_mul,u,norm_one,one_mul] at cs
  rw [u,norm_one,one_mul,CStarRing.norm_star_mul_self] at bd
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by simpa [pow_two] using cs.trans bd)

theorem cluster {D : Type*} {l : Filter D} {p : D → Mode → ℝ} {q : Mode → ℝ}
    {w : D → St} (ok : ∀ d, Fits (p d) (w d))
    (lim : ∀ i, Tendsto (fun d => p d i) l (𝓝 (q i)))
    {f : A → ℂ} (hf : MapClusterPt f l (fun d x => w d x)) :
    ∃ φ : St, Fits q φ ∧ (fun x => φ x) = f := by
  let v := fun d x => w d x
  let k := comap v (𝓝 f) ⊓ l
  have : k.NeBot := neBot_inf_comap_iff_map'.mpr hf
  have h : Tendsto v k (𝓝 f) := tendsto_iff_comap.mpr inf_le_left
  have t (x : A) : Tendsto (fun d => w d x) k (𝓝 (f x)) :=
    (tendsto_pi_nhds.mp h) x
  let φ : St :=
    { toLinearMap :=
        { toFun := f
          map_add' := fun x y =>
            tendsto_nhds_unique_of_eventuallyEq (t (x+y)) ((t x).add (t y))
              (Eventually.of_forall fun d => map_add (w d) x y)
          map_smul' := fun c x =>
            tendsto_nhds_unique_of_eventuallyEq (t (c • x)) (tendsto_const_nhds.smul (t x))
              (Eventually.of_forall fun d => map_smul (w d) c x) }
      monotone' := fun x y le =>
        le_of_tendsto_of_tendsto (t x) (t y) (Eventually.of_forall fun d => (w d).monotone le) }
  refine ⟨φ,⟨?_,fun i x => ?_⟩,rfl⟩
  · exact tendsto_nhds_unique_of_eventuallyEq (t 1) tendsto_const_nhds
      (Eventually.of_forall fun d => (ok d).1)
  · have c : Tendsto (fun d => (p d i : ℂ)) k (𝓝 (q i : ℂ)) :=
      tendsto_ofReal_iff.mpr ((lim i).mono_left inf_le_right)
    exact tendsto_nhds_unique_of_eventuallyEq (t (x * lower i)) (c.mul (t (lower i * x)))
      (Eventually.of_forall fun d => (ok d).2 i x)

theorem exists_state (p : Mode → ℝ) (hp : ∀ i, 0 ≤ p i) :
    ∃ φ : St, Fits p φ := by
  choose w hw using finite p hp
  have m : ∀ᶠ s in (atTop : Filter (Finset Mode)), (fun x => w s x) ∈ envelope :=
    Eventually.of_forall fun s => bounded _ (hw s).1
  obtain ⟨f,_,hf⟩ := compact.exists_mapClusterPt
    (u := fun s x => w s x) (f := atTop) (le_principal_iff.mpr (mem_map.mpr m))
  have conv (i : Mode) : Tendsto (fun s => cutoff p s i) atTop (𝓝 (p i)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop ({i} : Finset Mode)] with s hs
    have h : i ∈ s := hs (Finset.mem_singleton_self i)
    simp [cutoff,h]
  obtain ⟨φ,hφ,_⟩ := cluster hw conv hf
  exact ⟨φ,hφ⟩

end
end Equilibrium.Heat
end

section
/-! Uniqueness on the full algebra. Exchange shortens the word, and the
remaining cyclic term has norm strictly smaller than its starting value
unless the two readings already agree. -/
namespace Equilibrium.Heat
noncomputable section
open FieldTheory.Vacuum FieldTheory.Vacuum.WeylBasis FieldTheory.Vacuum.WeylOccupation
open scoped ComplexOrder Topology
open Filter
local notation "A" => FieldAlgebra
local notation "St" => State FieldAlgebra
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000

local notation "Letters" => List (Bool × Mode)

def diff (φ ψ : St) (x : A) := ‖φ x - ψ x‖

theorem small {u v : ℂ} {q : ℝ} (lo : 0 ≤ q) (hi : q < 1)
    (h : ‖u‖ = ‖v‖) (e : u = (q:ℂ) * v) : u = 0 := by
  have eq : q * ‖v‖ = ‖v‖ := by
    rw [e,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg lo] at h
    exact h
  have z : ‖v‖ = 0 := by
    by_contra ne
    exact (mul_lt_of_lt_one_left (lt_of_le_of_ne (norm_nonneg _) (Ne.symm ne)) hi).ne eq
  exact norm_eq_zero.mp (h.trans z)

theorem cut {φ ψ : St} {i : Mode} {q : ℝ} (a : Cyclic φ i q) (b : Cyclic ψ i q)
    (lo : 0 ≤ q) (hi : q < 1) (x : A) (tag : Bool)
    (h : diff φ ψ (letter lower (tag,i) * x) = diff φ ψ (x * letter lower (tag,i))) :
    φ (letter lower (tag,i) * x) = ψ (letter lower (tag,i) * x) := by
  cases tag
  · change φ (lower i * x) = ψ (lower i * x)
    have k := small (u := φ (x * lower i) - ψ (x * lower i))
      (v := φ (lower i * x) - ψ (lower i * x)) lo hi h.symm (by rw [a,b,mul_sub])
    exact sub_eq_zero.mp (norm_eq_zero.mp (h.trans (norm_eq_zero.mpr k)))
  · change φ (star (lower i) * x) = ψ (star (lower i) * x)
    exact sub_eq_zero.mp (small lo hi h (by
      change φ (star (lower i) * x) - ψ (star (lower i) * x) =
        _ * (φ (x * star (lower i)) - ψ (x * star (lower i)))
      rw [a.dual,b.dual,mul_sub]))

theorem switch (p : Mode → Bool) (ls : Letters) :
    word (signedAnnihilator p algebraMode) ls = word algebraMode (ls.map (relabel p)) := by
  induction ls with
  | nil => rfl
  | cons l ls ih => rw [List.map_cons,word,word,ih,relabel_letter]

theorem unswitch (p : Mode → Bool) (ls : Letters) :
    word (signedAnnihilator p algebraMode) (ls.map (relabel p)) = word algebraMode ls := by
  rw [switch,List.map_map]
  have hh : relabel p ∘ relabel p = id := by
    funext l
    obtain ⟨a,i⟩ := l
    cases a <;> cases h : p i <;> simp [relabel,h]
  rw [hh,List.map_id]

theorem move_diff (φ ψ : St) (ls : Letters)
    (hyp : ∀ us : Letters, us.length < ls.length + 1 →
      φ (word algebraMode us) = ψ (word algebraMode us)) (l : Bool × Mode) :
    diff φ ψ (letter algebraMode l * word algebraMode ls) =
      diff φ ψ (word algebraMode ls * letter algebraMode l) := by
  let p : Mode → Bool := fun _ => !l.1
  let a := signedAnnihilator p algebraMode
  let rest := ls.map (relabel p)
  have hl : letter algebraMode l = a l.2 := by
    cases h : l.1 <;> simp [letter,a,signedAnnihilator,p,h]
  have eq (u : Letters) (hu : u.length < ls.length+1) :
      φ (word a u) = ψ (word a u) := by
    unfold a
    rw [switch]
    exact hyp _ (by simpa using hu)
  have hc := contract_congr a l.2 φ ψ rest [] (ls.length+1) (by simp [rest]) eq
  simp only [word,one_mul] at hc
  have mv := move_to_right a (relabel_exchange p _ algebraMode_exchange) l.2 rest
  have back : word a rest = word algebraMode ls := unswitch p ls
  rw [hl,← back,diff,diff,mv,map_add,map_add,hc,add_sub_add_left_eq_sub,
      map_smul,map_smul,← smul_sub,norm_smul,norm_pow,norm_neg,norm_one,one_pow,one_mul]

theorem unique {p : Mode → ℝ} (lo : ∀ i, 0 ≤ p i) (hi : ∀ i, p i < 1)
    {φ ψ : St} (a : Fits p φ) (b : Fits p ψ) : φ = ψ := by
  have words (ls : Letters) : φ (word algebraMode ls) = ψ (word algebraMode ls) := by
    induction hn : ls.length using Nat.strong_induction_on generalizing ls with
    | h n ih =>
      cases ls with
      | nil => rw [word,a.1,b.1]
      | cons l ls =>
        have hyp (u : Letters) (hu : u.length < ls.length+1) :
            φ (word algebraMode u) = ψ (word algebraMode u) :=
          ih u.length (by simpa [←hn] using hu) u rfl
        have m := move_diff φ ψ ls hyp l
        obtain ⟨tag,i⟩ := l
        have h : letter algebraMode (tag,i) = letter lower ((relabel plus (tag,i)).1,i) := by
          rw [lower,relabel_letter]
          cases tag <;> cases pos : plus i <;> simp [relabel,pos]
        rw [word,h]
        rw [h] at m
        exact cut (a.2 i) (b.2 i) (lo i) (hi i) _ _ m
  ext x
  apply closure_minimal (s := (↑(Submodule.span ℂ (Set.range (word algebraMode))) : Set A))
    (t := {y | φ y = ψ y}) _ (isClosed_eq (map_continuous φ) (map_continuous ψ)) (mode_words_dense x)
  intro y hy
  change φ y = ψ y
  change y ∈ Submodule.span ℂ (Set.range (word algebraMode)) at hy
  induction hy using Submodule.span_induction with
  | mem y hy => obtain ⟨ls,rfl⟩ := hy; exact words ls
  | zero => simp
  | add _ _ _ _ h k => rw [map_add,map_add,h,k]
  | smul _ _ _ h => rw [map_smul,map_smul,h]

end
end Equilibrium.Heat
end

section
/-! Every positive temperature is included. The temperature labels are
recoverable from a single occupation. The boundary point is the state in
the seven-entry report, on every observable of its completion. -/
namespace Equilibrium.Heat
noncomputable section
open FieldTheory.Vacuum FieldTheory.Vacuum.WeylBasis FieldTheory.Vacuum.WeylOccupation
open scoped ComplexOrder Topology
open Filter
local notation "A" => FieldAlgebra
local notation "St" => State FieldAlgebra
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000

def odds (b : ℝ) (i : Mode) := Real.exp (-(b * gap i))
theorem odds_pos (b : ℝ) (i : Mode) : 0 < odds b i := Real.exp_pos _
theorem odds_lt {b : ℝ} (hb : 0 < b) (i : Mode) : odds b i < 1 :=
  Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hb (gap_pos i)))

def state (b : ℝ) : St :=
  (exists_state (odds b) (fun i => (odds_pos b i).le)).choose

theorem spec (b : ℝ) : Fits (odds b) (state b) :=
  (exists_state (odds b) (fun i => (odds_pos b i).le)).choose_spec

theorem sole {b : ℝ} (hb : 0 < b) (φ : St) : Fits (odds b) φ ↔ φ = state b :=
  ⟨fun h => unique (fun i => (odds_pos b i).le) (odds_lt hb) h (spec b),
    by rintro rfl; exact spec b⟩

theorem cold (x : A) :
    Tendsto (fun b => state b x) atTop (𝓝 (completedWeylState x)) := by
  have conv (i : Mode) : Tendsto (fun b => odds b i) atTop (𝓝 (0 : ℝ)) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const (gap_pos i))
  have lim : Tendsto (fun b x => state b x) atTop (𝓝 (fun x => completedWeylState x)) := by
    apply compact.tendsto_nhds_of_unique_mapClusterPt
      (Eventually.of_forall fun b => bounded _ (spec b).1)
    intro f _ hf
    obtain ⟨φ,hφ,rfl⟩ := cluster (q := fun _ => 0) spec conv hf
    have e := unique (fun _ => le_rfl) (fun _ => zero_lt_one) hφ vacuumCyclic
    rw [e]
  exact tendsto_pi_nhds.mp lim x

def fermi (b : ℝ) (i : Mode) := 1 / (1 + Real.exp (b * gap i))
theorem fermi_pos (b : ℝ) (i : Mode) : 0 < fermi b i := by unfold fermi; positivity

theorem odds_eq (b : ℝ) (i : Mode) :
    fermi b i = odds b i / (1 + odds b i) := by
  unfold fermi odds
  rw [Real.exp_neg]
  have p := Real.exp_pos (b * gap i)
  field_simp
  ring

/-- The conditional expectation formula is valid against every other
observable commuting with this lowering operator. -/
theorem split (b : ℝ) (i : Mode) (x : A) (h : lower i * x = x * lower i) :
    state b (x * number i) = (fermi b i : ℂ) * state b x := by
  have t := (spec b).2 i (x * star (lower i))
  rw [mul_assoc x, ← mul_assoc (lower i), h,mul_assoc x,eq_sub_of_add_eq (mixed i),
      mul_sub,mul_one,map_sub] at t
  change state b (x * number i) = (odds b i : ℂ) * (state b x - state b (x * number i)) at t
  rw [odds_eq,Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_one,div_mul_eq_mul_div]
  apply (eq_div_iff (by exact_mod_cast
    (show 1 + odds b i ≠ 0 from ne_of_gt (by linarith [odds_pos b i])))).mpr
  linear_combination t

theorem occupation (b : ℝ) (i : Mode) : state b (number i) = (fermi b i : ℂ) := by
  simpa only [one_mul,(spec b).1,mul_one] using split b i 1 (by rw [mul_one,one_mul])

theorem separated (i : Mode) : Function.Injective (fun b => state b (number i)) := by
  intro a b h
  change state a (number i) = state b (number i) at h
  rw [occupation,occupation,Complex.ofReal_inj,fermi,fermi,one_div,one_div,
    inv_inj,add_right_inj,Real.exp_eq_exp] at h
  exact mul_right_cancel₀ (gap_pos i).ne' h

theorem many : Function.Injective state := by
  obtain ⟨i⟩ := Rival.has_mode
  exact fun _ _ e => separated i (congrArg (fun f : St => f (number i)) e)

end
end Equilibrium.Heat
end

section
/-! Intrinsic equilibrium of the given dynamics. The test quantifies over
all eigenoperators and all observables. It has no occupation law, preferred
basis, chemical potential, factorisation or graded matrix model in it. -/
namespace Equilibrium.Heat
noncomputable section
open FieldTheory.Vacuum FieldTheory.Vacuum.WeylBasis FieldTheory.Vacuum.WeylOccupation
open scoped ComplexOrder Topology
open Filter
local notation "A" => FieldAlgebra
local notation "St" => State FieldAlgebra
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000

open FieldTheory.Vacuum.FieldEvolution Single
def Eigen (α : Flow) (y : A) (ν : ℝ) : Prop := ∀ t, α t y = Evolution.phase ν t • y
def rate (b ν : ℝ) : ℂ := Real.exp (-(b*ν))
def Cycle (φ : St) (b : ℝ) (y : A) (ν : ℝ) : Prop :=
  ∀ x, φ (x*y) = rate b ν * φ (y*x)
def SpectralBalance (α : Flow) (b : ℝ) (φ : St) : Prop :=
  φ 1 = 1 ∧ ∀ y ν, Eigen α y ν → Cycle φ b y ν

variable {x y : A} {b e d : ℝ} {φ : St}

theorem lower_spectrum (i : Mode) : Eigen fieldEvolution (lower i) (gap i) := by
  intro t
  by_cases h : 0 < omega i
  · simp only [lower,signedAnnihilator,plus,decide_eq_true h,ite_true,gap,
      abs_of_pos h,fieldEvolution_mode]
  · have h' := lt_of_le_of_ne (le_of_not_gt h) (frequency_nonzero i)
    simp only [lower,signedAnnihilator,plus,decide_eq_false h,Bool.false_eq_true,
      ite_false,gap,abs_of_neg h',map_star,fieldEvolution_mode,star_smul,star_phase]

theorem spectral_mul (hx : Eigen fieldEvolution x e) (hy : Eigen fieldEvolution y d) :
    Eigen fieldEvolution (x*y) (e+d) := by
  intro t
  rw [map_mul,hx,hy,smul_mul_assoc,mul_smul_comm,smul_smul]
  simp only [Evolution.phase,mul_add,neg_add,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem spectral_star (hx : Eigen fieldEvolution x e) : Eigen fieldEvolution (star x) (-e) := by
  intro t
  rw [map_star,hx,star_smul,star_phase]

theorem rate_add (b e d : ℝ) : rate b (e+d) = rate b e * rate b d := by
  simp [rate,mul_add,Real.exp_add,mul_comm]

theorem rate_inverse (b e : ℝ) : rate b e * rate b (-e) = 1 := by
  rw [←rate_add]
  simp [rate]

theorem cycle_mul (hx : Cycle φ b x e) (hy : Cycle φ b y d) : Cycle φ b (x*y) (e+d) := by
  intro w
  rw [←mul_assoc w x y, hy, ←mul_assoc y w x, hx, mul_assoc x y w, rate_add]
  ring

theorem modewords (b : ℝ) (ls : List (Bool × Mode)) :
    ∃ e, Eigen fieldEvolution (word lower ls) e ∧ Cycle (state b) b (word lower ls) e := by
  induction ls with
  | nil =>
    refine ⟨0,fun t => ?_,fun x => ?_⟩
    · simp [word,Evolution.phase]
    · simp [word,rate]
  | cons l ls ih =>
    obtain ⟨e,he,hc⟩ := ih
    obtain ⟨tag,i⟩ := l
    cases tag
    · exact ⟨_,spectral_mul (lower_spectrum i) he,cycle_mul ((spec b).2 i) hc⟩
    · have cr : Cycle (state b) b (star (lower i)) (-gap i) := by
        intro x
        rw [((spec b).2 i).dual x]
        change _ = rate b (-gap i) * (rate b (gap i) * _)
        rw [← mul_assoc,mul_comm (rate b (-gap i)),rate_inverse,one_mul]
      exact ⟨_,spectral_mul (spectral_star (lower_spectrum i)) he,cycle_mul cr hc⟩

theorem all_words (b : ℝ) (ls : List (Bool × Mode)) :
    ∃ e, Eigen fieldEvolution (word algebraMode ls) e ∧
      Cycle (state b) b (word algebraMode ls) e := by
  rw [← unswitch plus ls]
  exact modewords b _

theorem fixed (hb : 0 < b) (t : ℝ) (x : A) : state b (fieldEvolution t x) = state b x := by
  let χ := Universal.pullback (fieldEvolution t).toStarAlgHom (state b)
  have h : Fits (odds b) χ := by
    constructor
    · change state b (fieldEvolution t 1) = 1
      rw [map_one,(spec b).1]
    · intro i y
      change state b (fieldEvolution t (y * lower i)) =
        (odds b i:ℂ) * state b (fieldEvolution t (lower i * y))
      rw [map_mul (fieldEvolution t),map_mul (fieldEvolution t),lower_spectrum i t,mul_smul_comm,smul_mul_assoc,map_smul,
        map_smul,((spec b).2 i),smul_eq_mul,smul_eq_mul]
      ring
  exact congrArg (fun f : St => f x) ((sole hb χ).mp h)

theorem vanishes (hb : 0 < b) (h : Eigen fieldEvolution y e) (ne : e ≠ 0) :
    state b y = 0 := by
  have ht (t : ℝ) : Evolution.phase e t * state b y = state b y := by
    simpa only [h t,map_smul,smul_eq_mul] using fixed hb t y
  have a := Evolution.mode_equation e 0 (state b y)
  rw [funext ht,deriv_const,mul_zero,Evolution.phase_zero,one_mul] at a
  exact (mul_eq_zero.mp a.symm).resolve_left (Complex.ofReal_ne_zero.mpr ne)

theorem reverse (hb : 0 < b) (hx : Eigen fieldEvolution x d)
    (cx : Cycle (state b) b x d) (hy : Eigen fieldEvolution y e) :
    state b (x*y) = rate b e * state b (y*x) := by
  by_cases h : d+e = 0
  · have he : e = -d := by linarith
    rw [cx y, ← mul_assoc, he, mul_comm (rate b (-d)), rate_inverse,one_mul]
  · rw [vanishes hb (spectral_mul hx hy) h,
      vanishes hb (spectral_mul hy hx) (by rwa [add_comm]),mul_zero]

theorem tested (hb : 0 < b) : SpectralBalance fieldEvolution b (state b) := by
  refine ⟨(spec b).1,fun y e hy x => ?_⟩
  apply closure_minimal (s := (↑(Submodule.span ℂ (Set.range (word algebraMode))) : Set A))
    (t := {z | state b (z*y) = rate b e * state b (y*z)}) _
    (isClosed_eq ((map_continuous (state b)).comp (continuous_id.mul continuous_const))
      (continuous_const.mul ((map_continuous (state b)).comp (continuous_const.mul continuous_id))))
    (mode_words_dense x)
  intro z hz
  change state b (z*y) = rate b e * state b (y*z)
  change z ∈ Submodule.span ℂ (Set.range (word algebraMode)) at hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨ls,rfl⟩ := hz
    obtain ⟨d,hd,hc⟩ := all_words b ls
    exact reverse hb hd hc hy
  | zero => simp
  | add _ _ _ _ h k => rw [add_mul,mul_add,map_add,map_add,h,k,mul_add]
  | smul _ _ _ h => rw [smul_mul_assoc,mul_smul_comm,map_smul,map_smul,h,mul_smul_comm]

theorem equilibrium_iff (hb : 0 < b) (φ : St) :
    SpectralBalance fieldEvolution b φ ↔ φ = state b :=
  ⟨fun h => (sole hb φ).mp ⟨h.1, fun i => h.2 _ _ (lower_spectrum i)⟩,
   by rintro rfl; exact tested hb⟩

end
end Equilibrium.Heat
end
