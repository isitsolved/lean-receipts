import Physics.Thermal.Boundary
import Physics.Thermal.Statistics

section
/-! Complete the positive-temperature family at both ends on every
observable. The equal-weight endpoint is the unique normalized trace. -/
namespace Equilibrium.Heat
noncomputable section
open FieldTheory.Vacuum FieldTheory.Vacuum.WeylBasis FieldTheory.Vacuum.WeylOccupation
open scoped ComplexOrder Topology
open Filter
local notation "A" => FieldAlgebra
local notation "St" => State FieldAlgebra
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000

open FieldTheory.Vacuum.FieldEvolution FieldTheory.Vacuum.ConcreteWeyl FieldTheory.Vacuum.ModeReadings
open Single hiding Report
open Dynamics.SolutionLaw
open FrameBoost FrameBoost.Slice FrameBoost.Transport

def TraceLaw (φ : St) : Prop := φ 1 = 1 ∧ ∀ x y, φ (x*y) = φ (y*x)

theorem trace_iff (φ : St) : TraceLaw φ ↔ φ = state 0 := by
  constructor
  · intro h
    refine all_odds (fun i => (odds_pos 0 i).le) ⟨h.1,fun i x => ?_⟩ (spec 0)
    simpa [odds] using h.2 x (lower i)
  · rintro rfl
    refine ⟨(spec 0).1,fun x y => ?_⟩
    apply closure_minimal (s := (↑(Submodule.span ℂ (Set.range (word algebraMode))) : Set A))
      (t := {z | state 0 (x*z) = state 0 (z*x)}) _
      (isClosed_eq ((map_continuous (state 0)).comp (continuous_const.mul continuous_id))
        ((map_continuous (state 0)).comp (continuous_id.mul continuous_const))) (mode_words_dense y)
    intro z hz
    change state 0 (x*z) = state 0 (z*x)
    change z ∈ Submodule.span ℂ (Set.range (word algebraMode)) at hz
    induction hz using Submodule.span_induction with
    | mem z h =>
      obtain ⟨l,rfl⟩ := h
      obtain ⟨_,_,h⟩ := all_words 0 l
      simpa [rate] using h x
    | zero => simp
    | add _ _ _ _ h k => rw [mul_add,add_mul,map_add,map_add,h,k]
    | smul _ _ _ h => rw [mul_smul_comm,smul_mul_assoc,map_smul,map_smul,h]

theorem continuous_state (x : A) : Continuous (fun b => state b x) := by
  rw [continuous_iff_continuousAt]
  intro b
  have conv (i : Mode) : Tendsto (fun c => odds c i) (𝓝 b) (𝓝 (odds b i)) :=
    (show Continuous (fun c => odds c i) from by unfold odds; fun_prop).continuousAt.tendsto
  have lim : Tendsto (fun c x => state c x) (𝓝 b) (𝓝 (fun x => state b x)) := by
    apply compact.tendsto_nhds_of_unique_mapClusterPt
      (Eventually.of_forall fun c => bounded _ (spec c).1)
    intro f _ hf
    obtain ⟨φ,hφ,rfl⟩ := cluster (q := odds b) spec conv hf
    rw [all_odds (fun i => (odds_pos b i).le) hφ (spec b)]
  exact tendsto_pi_nhds.mp lim x

theorem hot (x : A) : Tendsto (fun b => state b x) (𝓝[>] 0) (𝓝 (state 0 x)) :=
  (continuous_state x).continuousWithinAt

theorem endpoint (φ : St) : TraceLaw φ ↔
    ∀ x, Tendsto (fun b => state b x) (𝓝[>] 0) (𝓝 (φ x)) := by
  rw [trace_iff]
  constructor
  · rintro rfl
    exact hot
  · intro h
    exact DFunLike.ext _ _ fun x => tendsto_nhds_unique (h x) (hot x)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem uniform (e : ι ↪ Mode) (n : ι → Bool) :
    table (state 0) e n = 1 / (2:ℝ)^Fintype.card ι := by
  rw [table_eq]
  simp [ThermalTable.gibbs,ThermalTable.Z]

theorem cold_block (e : ι ↪ Mode) (n : ι → Bool) :
    completedWeylState (block e n) = if n = (fun _ => false) then 1 else 0 := by
  have vanish (m : ι → Bool) (ne : m ≠ (fun _ => false)) :
      completedWeylState (block e m) = 0 := by
    obtain ⟨i,h⟩ := Function.ne_iff.mp ne
    have k : m i = true := Bool.eq_true_of_not_eq_false h
    have z : block e m * number (e i) = block e m := by
      rw [block,spectral_event e m (Finset.nodup_toList _) (by simp),ite_eq_left k]
    have v := vacuumCyclic.2 (e i) (block e m * star (lower (e i)))
    rw [mul_assoc,Complex.ofReal_zero,zero_mul] at v
    change completedWeylState (block e m * number (e i)) = 0 at v
    rw [z] at v
    exact v
  split
  next eq =>
    subst n
    have q := congrArg completedWeylState (exhaustive e)
    rw [map_sum,vacuumCyclic.1,Finset.sum_eq_single (fun _ : ι => false)
      (fun m _ ne => vanish m ne) (by simp)] at q
    exact q
  next ne => exact vanish n ne

end
end Equilibrium.Heat
end

section
/-! The pointwise cost scale is made explicit. Additive surprise for
products and strict decrease imply logarithmic surprise on all positive
real inputs. A mean difference of point surprises therefore determines
KL up to the same positive scale. No absolute unit is selected. -/
namespace Equilibrium.ThermalTable
noncomputable section
open Finset
set_option maxHeartbeats 850000
variable {ι : Type*} [Fintype ι]

open Equilibrium.Heat

def Surprise (J : ℝ → ℝ) : Prop :=
  StrictAntiOn J (Set.Ioi 0) ∧ ∀ x y, 0 < x → 0 < y → J (x*y) = J x + J y

theorem log_iff (J : ℝ → ℝ) :
    Surprise J ↔ ∃! c : ℝ, 0 < c ∧ ∀ x, 0 < x → J x = -c * Real.log x := by
  constructor
  · intro h
    have unit : J 1 = 0 := by
      have eq := h.2 1 1 zero_lt_one zero_lt_one
      rw [one_mul] at eq
      linarith
    let f : ℝ →+ ℝ := {
      toFun := fun x => J (Real.exp (-x))
      map_zero' := by rw [neg_zero,Real.exp_zero,unit]
      map_add' := fun x y => by
        rw [neg_add,Real.exp_add,h.2 _ _ (Real.exp_pos _) (Real.exp_pos _)]
    }
    have hf : StrictMono f := fun _ _ hxy =>
      h.1 (Real.exp_pos _) (Real.exp_pos _) (Real.exp_lt_exp.mpr (neg_lt_neg hxy))
    refine ⟨f 1,⟨(map_zero f) ▸ hf zero_lt_one,fun x hx => ?_⟩,fun c hc => ?_⟩
    · have a := proportional f hf (-Real.log x)
      change J (Real.exp (- -Real.log x)) = _ at a
      rwa [neg_neg,Real.exp_log hx,mul_neg,← neg_mul] at a
    · change c = J (Real.exp (-1))
      rw [hc.2 _ (Real.exp_pos _),Real.log_exp]
      ring
  · rintro ⟨c,⟨hc,h⟩,_⟩
    constructor
    · intro x hx y hy lt
      rw [h _ hx,h _ hy]
      exact mul_lt_mul_of_neg_left (Real.log_lt_log hx lt) (neg_neg_of_pos hc)
    · intro x y hx hy
      rw [h x hx,h y hy,h _ (mul_pos hx hy),Real.log_mul hx.ne' hy.ne',mul_add]

def regret (J : ℝ → ℝ) (p g : ι → ℝ) := ∑ i, p i * (J (g i) - J (p i))

theorem regret_eq {J : ℝ → ℝ} {c : ℝ} (h : ∀ x, 0 < x → J x = -c * Real.log x)
    {p g : ι → ℝ} (hp : Prob p) (hg : Full g) : regret J p g = c * KL p g := by
  rw [regret,KL,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  rcases (hp.1 i).eq_or_lt with z|z
  · simp [← z]
  · rw [h _ z,h _ (hg.1 i),Real.log_div z.ne' (hg.1 i).ne']
    ring

def Responds (w : ℝ → ℝ) (E p : ι → ℝ) : Prop :=
  Prob p ∧ ∀ i j, p i = w (E i - E j) * p j

variable [Nonempty ι]

theorem response_iff (b : ℝ) (E p : ι → ℝ) :
    Responds (boltzmann b) E p ↔ p = gibbs b E := by
  have ex (i j : ι) : boltzmann b (E i - E j) =
      Real.exp (-(b * E i)) / Real.exp (-(b * E j)) := by
    rw [boltzmann,mul_sub,neg_sub,← Real.exp_sub]
    congr 1
    ring
  constructor
  · rintro ⟨hp,h⟩
    funext i
    have cross (j : ι) :
        p i * Real.exp (-(b*E j)) = p j * Real.exp (-(b*E i)) := by
      have t := h i j
      rw [ex,div_mul_eq_mul_div] at t
      rw [(eq_div_iff (Real.exp_pos _).ne').mp t,mul_comm]
    rw [gibbs,eq_div_iff (Z_pos b E).ne',Z,Finset.mul_sum]
    simp_rw [cross,← Finset.sum_mul,hp.2,one_mul]
  · rintro rfl
    refine ⟨(gibbs_full b E).prob,fun i j => ?_⟩
    rw [ex,gibbs,gibbs,← mul_div_assoc,div_mul_cancel₀ _ (Real.exp_pos _).ne']

omit [Nonempty ι] in
theorem product_law {κ : Type*} [Fintype κ] (b : ℝ) (E : ι → ℝ)
    (F : κ → ℝ) (i : ι) (j : κ) :
    gibbs b (fun x : ι × κ => E x.1 + F x.2) (i,j) =
      gibbs b E i * gibbs b F j := by
  have e : Z b (fun x : ι × κ => E x.1 + F x.2) = Z b E * Z b F := by
    unfold Z
    rw [Fintype.sum_prod_type,Finset.sum_mul]
    simp only [mul_add,neg_add,Real.exp_add,Finset.mul_sum]
  rw [gibbs,e,gibbs,gibbs,mul_add,neg_add,Real.exp_add,div_mul_div_comm]

end
end Equilibrium.ThermalTable
end

section
/-! Conclusions at the measured tables. No condition below is used in the
definition of a candidate, of the question, or of the set of answers. -/
namespace Equilibrium.Heat
noncomputable section
open FieldTheory.Vacuum FieldTheory.Vacuum.WeylBasis FieldTheory.Vacuum.WeylOccupation
open scoped ComplexOrder Topology
open Filter
local notation "A" => FieldAlgebra
local notation "St" => State FieldAlgebra
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000

open FieldTheory.Vacuum.FieldEvolution FieldTheory.Vacuum.ConcreteWeyl FieldTheory.Vacuum.ModeReadings
open Single hiding Report
open Dynamics.SolutionLaw
open FrameBoost FrameBoost.Slice FrameBoost.Transport

open Equilibrium.ThermalTable

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Cfg" => ι → Bool

structure TableFacts (b : ℝ) (e : ι ↪ Mode) (g : (Cfg) → ℝ) : Prop where
  positive : Full g
  gibbsLaw : g = gibbs b (levels e)
  relative : ∀ p, Responds (boltzmann b) (levels e) p ↔ p = g
  best : ∀ p, Minimizes b (levels e) p ↔ p = g
  excess : ∀ p, Prob p → cost b (levels e) p - cost b (levels e) g = KL p g
  exactBalance : ∀ K, (∀ p, Prob p → energy (levels e) (push K p) = energy (levels e) p) ↔
      ∀ i, energy (levels e) (K i) = levels e i
  criterion : ∀ K, Channel K →
    ((∀ p, Prob p → cost b (levels e) (push K p) ≤ cost b (levels e) p) ↔ push K g = g)
  contracts : ∀ s, 0 < s → s ≤ 1 → ∀ p, Prob p → KL (mix s p g) g ≤ (1-s)*KL p g
  strictly : ∀ s, 0 < s → s ≤ 1 → ∀ p, Prob p → p ≠ g →
    cost b (levels e) (mix s p g) < cost b (levels e) p
  inverse : ∀ d F, gibbs d F = g ↔ ∀ n, d * (F n - F (fun _ => false)) = b * levels e n
  pairTest : ∀ i j, i ≠ j → ∀ d r,
    gibbs d (pairCost e i j r) = g ↔ d = b ∧ r = 0
  observation : ∀ {κ : Type} [Fintype κ] [Nonempty κ] (r : κ ↪ (Cfg)) l,
    (∀ j, 0 < l j) → (∀ p, Best g r l p ↔ p = posterior g r l) ∧
      (∀ p, Prob p → loss g r l p + Real.log (evidence g r l) = KL p (posterior g r l)) ∧
      KL (posterior g r (fun _ => 1)) (g ∘ r) = -Real.log (∑ j, g (r j))
  meanCost : ∀ J, Surprise J → ∃! c : ℝ, 0 < c ∧
    (∀ x, 0 < x → J x = -c * Real.log x) ∧
    ∀ p, Prob p → regret J p g = c * KL p g

theorem table_facts (e : ι ↪ Mode) (b : Temp) :
    TableFacts b.val e (table (state b.val) e) where
  positive := by rw [table_eq]; exact gibbs_full _ _
  gibbsLaw := table_eq e _
  relative := fun p => by rw [table_eq,response_iff]
  best := unique_optimum e _
  excess := fun p hp => by rw [table_eq,free_gap hp]
  exactBalance := fun K => conserves K _
  criterion := fun K hk => by rw [table_eq,dissipates _ _ hk]
  contracts := fun _ hs hu _ hp => contraction hs hu hp (by rw [table_eq]; exact gibbs_full _ _)
  strictly := by
    rw [table_eq]
    exact fun _ hs hu _ hp ne => strict_cost _ _ hs hu hp ne
  inverse := energies e _
  pairTest := fun _ _ ne => pair_exact e ne b.property
  observation := by
    intro κ _ _ r l hl
    have hg : Full (table (state b.val) e) := by rw [table_eq]; exact gibbs_full _ _
    exact ⟨fun _ => bayes_iff r hg hl,fun _ hp => bayes_gap r hg hl hp,event_cost r hg⟩
  meanCost := by
    intro J hj
    obtain ⟨c,⟨hc,eq⟩,one⟩ := (log_iff J).mp hj
    refine ⟨c,⟨hc,eq,fun _ hp => regret_eq eq hp ?_⟩,fun d hd => one d ⟨hd.1,hd.2.1⟩⟩
    rw [table_eq]
    exact gibbs_full _ _

theorem prob_any (e : ι ↪ Mode) (φ : St) (hn : φ 1 = 1) : Prob (table φ e) := by
  constructor
  · intro n
    have k := block_proj e n
    have a : φ 0 ≤ φ (star (block e n) * block e n) := φ.monotone (star_mul_self_nonneg (block e n))
    rw [map_zero,k.isSelfAdjoint.star_eq,k.isIdempotentElem.eq] at a
    exact a.1
  · change ∑ n, (φ (block e n)).re = 1
    rw [← Complex.re_sum,← map_sum,exhaustive,hn,Complex.one_re]

end
end Equilibrium.Heat
end

section
/-! One entry point for every inference system. The equality classifies
all candidates before any consequences are stated. The second conjunct
contains classifications on that same object. Its fields are outputs.
They never occur in comparison or answers. -/
namespace Equilibrium.Heat
noncomputable section
open FieldTheory.Vacuum FieldTheory.Vacuum.WeylBasis FieldTheory.Vacuum.WeylOccupation
open scoped ComplexOrder Topology
open Filter
local notation "A" => FieldAlgebra
local notation "St" => State FieldAlgebra
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000

open FieldTheory.Vacuum.FieldEvolution FieldTheory.Vacuum.ConcreteWeyl FieldTheory.Vacuum.ModeReadings
open Single hiding Report
open Dynamics.SolutionLaw
open FrameBoost FrameBoost.Slice FrameBoost.Transport

open FieldTheory.Foundation Equilibrium.ThermalTable

variable {S : Type*} (valid : S → Prop) (entails : S → S → Prop)

structure Consequences (z : Candidate) : Prop where
  complete : ∀ w, w ∈ answers valid entails ↔ MU valid entails ∧ w = z
  retention : ∀ h n p C g r, InferenceOpening.question valid entails h n p C g r ↔
    ∃! a, comparison valid entails h n p C g r a
  original : Equilibrium.answersTo (InferenceOpening.question valid entails) = {z.1}
  flow : ∀ h α, HeatFlow (z.1 h).report.1 α ↔ α = (z.2 h).flow
  states : ∀ h (b : Temp) φ, KMS (z.2 h).flow b.val φ ↔ φ = (z.2 h).family b
  intrinsic : ∀ h w φ, Balanced (z.2 h).flow w φ ↔
    ∃! b : Temp, w = boltzmann b.val ∧ φ = (z.2 h).family b
  schedules : ∀ q : Mode → ℝ, (∀ i, 0 ≤ q i) → ∃! φ, Fits q φ
  injection : ∀ h, Function.Injective (z.2 h).family
  coldLimit : ∀ h x, Tendsto (fun b => (z.2 h).family b x) atTop
    (𝓝 ((z.1 h).report.2.1 x))
  hotLimit : ∀ h φ, TraceLaw φ ↔ ∀ x, Tendsto (fun b => (z.2 h).family b x) atBot (𝓝 (φ x))
  uniqueTrace : ∃! φ, TraceLaw φ
  fields : ∀ h (b : Temp) i, (z.2 h).family b (number i) = (fermi b.val i : ℂ)
  measurement : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (e : ι ↪ Mode),
    (∀ n, IsStarProjection (block e n) ∧ block e n ≠ 0) ∧
    (∀ m n, m ≠ n → block e m * block e n = 0) ∧ (∑ n, block e n) = 1 ∧
    (∀ φ : St, φ 1 = 1 → Prob (table φ e))
  finiteTables : ∀ h (b : Temp) {ι : Type} [Fintype ι] [DecidableEq ι] (e : ι ↪ Mode),
    TableFacts b.val e (table ((z.2 h).family b) e)
  extremes : ∀ h {ι : Type} [Fintype ι] [DecidableEq ι] (e : ι ↪ Mode) n,
    ((z.1 h).report.2.1 (block e n) = if n = (fun _ => false) then 1 else 0) ∧
    (∀ φ, TraceLaw φ → table φ e n = 1 / (2:ℝ)^Fintype.card ι)
  zeroth : ∀ i b d s, 0 < s →
    ((1-s)*fermi b i + s*fermi d i = fermi b i ↔ b = d)
  exchange : ∀ {ι : Type} [Fintype ι] s (E : ι → ℝ) J,
    (left (swapMix s J) = mix s (left J) (right J) ∧
     right (swapMix s J) = mix s (right J) (left J)) ∧
     energy E (left (swapMix s J)) + energy E (right (swapMix s J)) =
       energy E (left J) + energy E (right J)
  finiteWarm : ∀ i p, 0 ≤ p → ∀ l, l ≠ [] → 0 < after i p l
  composition : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] b (E : ι → ℝ) (F : κ → ℝ) i j,
    gibbs b (fun x : ι × κ => E x.1 + F x.2) (i,j) = gibbs b E i * gibbs b F j
  update : ∀ {ι κ δ : Type} [Fintype ι] [Fintype κ] [Nonempty κ] [Fintype δ]
    (r : κ ↪ ι) g l, Full g → (∀ j, 0 < l j) → ∀ (u : δ ↪ κ) w,
    posterior (posterior g r l) u w = posterior g (u.trans r) (fun j => l (u j)*w j)

private theorem conclusions (mu : MU valid entails) :
    Consequences valid entails fixedLaw where
  complete := exact_class valid entails
  retention := Equilibrium.Heat.unchanged valid entails
  original := InferenceOpening.determination valid entails mu
  flow := fun h => flow_iff ((Equilibrium.complete h Equilibrium.answer).mpr rfl).1
  states := fun _ b => kms_iff b.property
  intrinsic := by
    intro h w φ
    change Balanced fieldEvolution w φ ↔
      ∃! b : Temp, w = boltzmann b.val ∧ φ = state b.val
    rw [classify]
    constructor
    · rintro ⟨b,⟨hb,hb'⟩,one⟩
      exact ⟨⟨b,hb⟩,hb',fun c hc => Subtype.ext (one _ ⟨c.property,hc⟩)⟩
    · rintro ⟨b,hb,one⟩
      exact ⟨b.val,⟨b.property,hb⟩,fun c hc => congrArg Subtype.val (one ⟨c,hc.1⟩ hc.2)⟩
  schedules := schedule
  injection := fun _ _ _ e => Subtype.ext (many e)
  coldLimit := fun _ => cold_end
  hotLimit := by
    intro h φ
    rw [endpoint]
    apply forall_congr'
    intro x
    exact (tendsto_comp_coe_Ioi_atBot (a := (0:ℝ)) (f := fun b => state b x)
      (l := 𝓝 (φ x))).symm
  uniqueTrace := ⟨state 0,(trace_iff _).mpr rfl,fun φ => (trace_iff φ).mp⟩
  fields := fun _ b => occupation b.val
  measurement := fun e => ⟨fun n => ⟨block_proj e n,block_nonzero e n⟩,
    fun _ _ hn => disjoint e hn,exhaustive e,prob_any e⟩
  finiteTables := by
    intro _ b _ _ _ e
    exact table_facts e b
  extremes := by
    intro h ι _ _ e n
    refine ⟨cold_block e n,fun φ hp => ?_⟩
    rw [(trace_iff φ).mp hp,uniform]
  zeroth := same_gap
  exchange := fun s E J => ⟨ThermalTable.exchange s J,balance_joint s E J⟩
  finiteWarm := fun i _ hp l => (finite_contact i hp l).2
  composition := product_law
  update := fun r _ _ hg hl => successive r hg hl

end
end Equilibrium.Heat

namespace Equilibrium
open FieldTheory.Foundation Heat

/-- Thermal equilibrium for the fixed positive-scale law. -/
theorem thermalDetermination {S : Type*} (valid : S → Prop) (entails : S → S → Prop)
    (mu : MU valid entails) :
    Heat.answers valid entails = {Heat.fixedLaw} ∧
      Heat.Consequences valid entails Heat.fixedLaw := by
  refine ⟨?_,Heat.conclusions valid entails mu⟩
  ext z
  rw [Heat.exact_class, and_iff_right mu]
  exact Iff.rfl

end Equilibrium
end

section
/-! Differential identities of the finite tables. All directions of
variation are included. A particular driving history is never selected. -/
namespace Equilibrium.ThermalTable
noncomputable section
open Finset
set_option maxHeartbeats 850000
variable {ι : Type*} [Fintype ι]

variable [Nonempty ι]

theorem entropy_gibbs (b : ℝ) (E : ι → ℝ) :
    entropy (gibbs b E) = b * energy E (gibbs b E) + Real.log (Z b E) := by
  have h := gap_identity (gibbs_full b E).prob b E
  rw [KL_self (gibbs_full b E),cost] at h
  linarith

variable {B : ℝ → ℝ} {L : ℝ → ι → ℝ} {t r : ℝ} {v : ι → ℝ}

def speed (b r : ℝ) (E v : ι → ℝ) (i : ι) := r * E i + b * v i
def variation (b r : ℝ) (E v : ι → ℝ) (i : ι) :=
  gibbs b E i * (energy (speed b r E v) (gibbs b E) - speed b r E v i)

theorem Z_deriv (b : HasDerivAt B r t) (e : ∀ i, HasDerivAt (fun s => L s i) (v i) t) :
    HasDerivAt (fun s => Z (B s) (L s))
      (-(Z (B t) (L t) * energy (speed (B t) r (L t) v) (gibbs (B t) (L t)))) t := by
  have hz := (Z_pos (B t) (L t)).ne'
  have h := HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => (b.mul (e i)).neg.exp)
  convert h using 1
  · rfl
  unfold energy gibbs
  rw [Finset.mul_sum,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_assoc,mul_div_cancel₀ _ hz,speed]
  simp only [Pi.neg_apply,Pi.mul_apply]
  ring

theorem gibbs_deriv (b : HasDerivAt B r t) (e : ∀ i, HasDerivAt (fun s => L s i) (v i) t)
    (i : ι) : HasDerivAt (fun s => gibbs (B s) (L s) i)
      (variation (B t) r (L t) v i) t := by
  have hz := (Z_pos (B t) (L t)).ne'
  convert ((b.mul (e i)).neg.exp).div (Z_deriv b e) hz using 1
  · rfl
  unfold variation gibbs speed
  simp only [Pi.neg_apply,Pi.mul_apply]
  field_simp
  ring

theorem mean_deriv (b : HasDerivAt B r t) (e : ∀ i, HasDerivAt (fun s => L s i) (v i) t) :
    HasDerivAt (fun s => energy (L s) (gibbs (B s) (L s)))
      (energy (L t) (variation (B t) r (L t) v) + energy v (gibbs (B t) (L t))) t := by
  have h := HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => (gibbs_deriv b e i).mul (e i))
  convert h using 1
  · rfl
  rw [energy,energy,← Finset.sum_add_distrib]

theorem entropy_deriv (b : HasDerivAt B r t) (e : ∀ i, HasDerivAt (fun s => L s i) (v i) t) :
    HasDerivAt (fun s => entropy (gibbs (B s) (L s)))
      (B t * energy (L t) (variation (B t) r (L t) v)) t := by
  have hz := (Z_pos (B t) (L t)).ne'
  have h := (b.mul (mean_deriv b e)).add ((Z_deriv b e).log hz)
  simp_rw [entropy_gibbs]
  convert h using 1
  have eq : energy (speed (B t) r (L t) v) (gibbs (B t) (L t)) =
      r * energy (L t) (gibbs (B t) (L t)) + B t * energy v (gibbs (B t) (L t)) := by
    simp only [energy,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold speed
    ring
  rw [eq]
  field_simp
  ring

theorem first_law (b : HasDerivAt B r t) (e : ∀ i, HasDerivAt (fun s => L s i) (v i) t)
    (hb : 0 < B t) :
    deriv (fun s => energy (L s) (gibbs (B s) (L s))) t =
      (B t)⁻¹ * deriv (fun s => entropy (gibbs (B s) (L s))) t +
      energy v (gibbs (B t) (L t)) := by
  rw [(mean_deriv b e).deriv,(entropy_deriv b e).deriv,inv_mul_cancel_left₀ hb.ne']

def variance (E p : ι → ℝ) := ∑ i, p i * (E i - energy E p)^2

theorem beta_deriv (b : ℝ) (E : ι → ℝ) :
    HasDerivAt (fun a => energy E (gibbs a E)) (-variance E (gibbs b E)) b := by
  let g := gibbs b E
  have unit : ∑ i, g i = 1 := (gibbs_full _ _).2
  have h := mean_deriv (L := fun _ => E) (v := fun _ => 0) (hasDerivAt_id' b)
    (fun i => hasDerivAt_const b (E i))
  convert h using 1
  have eq : speed b 1 E (fun _ => 0) = E := by funext i; simp [speed]
  have e : energy (fun _ => 0) g = 0 := by simp [energy]
  change -variance E g = energy E (variation b 1 E (fun _ => 0)) + energy (fun _ => 0) g
  rw [e,add_zero]
  have zero : (∑ i, g i * (E i - energy E g) * energy E g) = 0 := by
    rw [← Finset.sum_mul]
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,unit,one_mul]
    rw [show (∑ i, g i * E i) = energy E g from rfl,sub_self,zero_mul]
  conv_lhs => rw [← sub_zero (-variance E g),← zero,variance,← Finset.sum_neg_distrib,
    ← Finset.sum_sub_distrib]
  unfold energy
  apply Finset.sum_congr rfl
  intro i _
  rw [variation,eq]
  unfold g energy
  ring

theorem heat_capacity {T : ℝ} (ht : 0 < T) (E : ι → ℝ) :
    HasDerivAt (fun s : ℝ => energy E (gibbs s⁻¹ E))
      (variance E (gibbs T⁻¹ E) / T^2) T := by
  convert (beta_deriv T⁻¹ E).comp T ((hasDerivAt_id' T).inv ht.ne') using 1
  all_goals first | rfl | ring

end
end Equilibrium.ThermalTable
end

section
/-! Equilibrium response on all finite energy lists. No dynamics, ergodicity
or thermodynamic limit is used. -/
namespace Equilibrium.ThermalTable
noncomputable section
variable {ι : Type*} [Fintype ι] [Nonempty ι]
set_option maxHeartbeats 1200000

def covariance (A B p : ι → ℝ) : ℝ :=
  ∑ i, p i * (A i - energy A p) * (B i - energy B p)

theorem log_partition (b : ℝ) (E : ι → ℝ) :
    HasDerivAt (fun u => Real.log (Z u E)) (-energy E (gibbs b E)) b := by
  have d := (Z_deriv (L := fun _ => E) (v := fun _ => 0) (hasDerivAt_id' b)
    (fun i => hasDerivAt_const b (E i))).log (Z_pos b E).ne'
  have w : speed b 1 E (fun _ => 0) = E := by funext i; simp [speed]
  convert d using 1
  rw [w]
  have z := (Z_pos b E).ne'
  field_simp

theorem partition_curvature (b : ℝ) (E : ι → ℝ) :
    HasDerivAt (fun u => deriv (fun t => Real.log (Z t E)) u) (variance E (gibbs b E)) b := by
  simp_rw [fun u => (log_partition u E).deriv]
  convert (beta_deriv b E).neg using 1
  exact (neg_neg _).symm

omit [Nonempty ι] in
private theorem uncenter (A B : ι → ℝ) {p : ι → ℝ} (hp : ∑ i, p i = 1) :
    covariance A B p = ∑ i, p i * A i * (B i - energy B p) := by
  have z : ∑ i, p i * (B i - energy B p) = 0 := by
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hp,one_mul]
    exact sub_self _
  rw [← sub_zero (∑ i, p i * A i * (B i - energy B p)),← mul_zero (energy A p),← z,
    Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

def perturbed (E B : ι → ℝ) (u : ℝ) (i : ι) := E i - u * B i

theorem static_response (b : ℝ) (E A B : ι → ℝ) :
    HasDerivAt (fun u => energy A (gibbs b (perturbed E B u)))
      (b * covariance A B (gibbs b E)) 0 := by
  have d (i : ι) : HasDerivAt (fun s => perturbed E B s i) (-B i) 0 := by
    convert
      (hasDerivAt_const (0:ℝ) (E i)).sub ((hasDerivAt_id' (0:ℝ)).mul_const (B i)) using 1 <;> first | rfl | ring
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    (gibbs_deriv (B := fun _ => b) (L := perturbed E B) (v := fun j => -B j)
      (hasDerivAt_const (0:ℝ) b) d i).mul_const (A i))
  have at0 : perturbed E B 0 = E := by funext i; simp [perturbed]
  have eq : energy (speed b 0 E (fun j => -B j)) (gibbs b E) =
      -b * energy B (gibbs b E) := by
    unfold energy
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold speed
    ring
  convert h using 1
  · rfl
  rw [at0,uncenter A B (gibbs_full b E).2,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [variation,eq,speed]
  ring

end
end Equilibrium.ThermalTable
end
