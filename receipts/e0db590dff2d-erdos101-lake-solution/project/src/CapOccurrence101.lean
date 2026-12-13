import CapEmpirical101
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

namespace CapOccurrence101
open MeasureTheory Filter Topology CapBits101 CapSquare101
open scoped ENNReal
noncomputable section


open CapEmpirical101

abbrev Window := Finset (Site × Query)
def agree (ω ν : Code) (U : Window) := ∀ u ∈ U, ν u.1 u.2=ω u.1 u.2
def pattern (ω : Code) (U : Window) : Set Code := {ν | agree ω ν U}

theorem clopen (ω : Code) (U : Window) : IsClopen (pattern ω U) := by
  let A (u : Site × Query) := {ν : Code | ν u.1 u.2 = ω u.1 u.2}
  have he : pattern ω U = ⋂ u ∈ U, A u := by
    ext ν
    simp [pattern,agree,A]
  rw [he]
  refine isClopen_biInter_finset (fun u _ => ?_)
  have h : Continuous (fun ν : Code => ν u.1 u.2) :=
    (continuous_apply u.2).comp (continuous_apply u.1)
  exact (isClopen_discrete {ω u.1 u.2}).preimage h

theorem from_cloud {n : ℕ} (hn : 0<n) (ω : Code) (A : Set Code)
    (h : 0 < law n hn ω A) :
    ∃ i < n, ∃ j < n, shift (i,j) ω ∈ A := by
  by_contra! hf
  have h₀ : 0 < (law n hn ω : Measure Code) A := by
    rw [←ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
    exact ENNReal.coe_pos.mpr h
  change 0 < cloud n ω A at h₀
  have hd (i j : ℕ) (hi : i<n) (hj : j<n) :
      Measure.dirac (shift (i,j) ω) A=0 := by
    rw [Measure.dirac_apply,Set.indicator_of_notMem (hf i hi j hj)]
  have hg (i : ℕ) (hi : i ∈ Finset.range n) :
      (∑ j ∈ Finset.range n, Measure.dirac (shift (i,j) ω) A)=0 :=
    Finset.sum_eq_zero (fun j hj => hd i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj))
  simp only [cloud,Measure.smul_apply,smul_eq_mul,Measure.finsetSum_apply] at h₀
  rw [Finset.sum_eq_zero hg,mul_zero,mul_zero] at h₀
  exact (lt_irrefl _ h₀)

def Witnessed (ω : ℕ → Code) (ν : Code) :=
  ∀ (U : Window) (N : ℕ), ∃ j ≥ N, ∃ s : Site, agree ν (shift s (ω j)) U

theorem supported {μ : ProbabilityMeasure Code} {m : ℕ → ℕ}
    (hm : ∀ j, 0 < m j) {ω : ℕ → Code} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hl : Tendsto (fun j => law (m (φ j)) (hm (φ j)) (ω (φ j))) atTop (𝓝 μ))
    {ν : Code} (hν : ν ∈ (μ : Measure Code).support) :
    Witnessed ω ν := by
  intro U N
  have ho := clopen ν U
  have hp := (Measure.mem_support_iff_forall _).mp hν (pattern ν U)
    (ho.isOpen.mem_nhds (show ν ∈ pattern ν U from fun _ _ => rfl))
  rw [←ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] at hp
  have he := ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto hl ho
  obtain ⟨j,hj,h⟩ := ((eventually_ge_atTop N).and
    (he.eventually (lt_mem_nhds (ENNReal.coe_pos.mp hp)))).exists
  obtain ⟨i,_,k,_,hg⟩ := from_cloud (hm (φ j)) _ _ h
  exact ⟨φ j,hj.trans (hφ.id_le _),(i,k),hg⟩

theorem witnessed_ae {μ : ProbabilityMeasure Code} {m : ℕ → ℕ}
    (hm : ∀ j, 0 < m j) {ω : ℕ → Code} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hl : Tendsto (fun j => law (m (φ j)) (hm (φ j)) (ω (φ j))) atTop (𝓝 μ)) :
    ∀ᵐ ν ∂(μ : Measure Code), Witnessed ω ν := by
  filter_upwards [Measure.support_mem_ae (μ:=(μ : Measure Code))] with ν hν
  exact supported hm hφ hl hν

variable {V I : Type} {B : ℕ → CapSite101.Board V I} {tests : ℕ → Tests I}
  {ω : ℕ → Code} {ν : Code}

theorem Witnessed.move (h : Witnessed ω ν) (a : Site) : Witnessed ω (shift a ν) := by
  classical
  intro U N
  let f := fun p : Site × Query => (plus a p.1,p.2)
  obtain ⟨n,hn,s,hs⟩ := h (U.image f) N
  refine ⟨n,hn,plus a s,?_⟩
  rw [←shift_add]
  exact fun u hu => hs (f u) (Finset.mem_image_of_mem f hu)

theorem Witnessed.coherent (h : Witnessed (fun j => encode (B j) (tests j)) ν) :
    Coherent ν := by
  intro t q
  obtain ⟨n,_,s,hs⟩ := h {(t,q),(zero,moveQuery t q)} 0
  have h₁ : shift s (encode (B n) (tests n)) t q = ν t q :=
    hs (t,q) (by simp)
  have h₂ : shift s (encode (B n) (tests n)) zero (moveQuery t q)=ν zero (moveQuery t q) :=
    hs (zero,moveQuery t q) (by simp)
  have he : plus t zero=t := by simp [plus,zero]
  have hm := CapBits101.coherent (B n) (tests n) s t q
  unfold yes at hm ⊢
  simp only [shift,he] at h₁ h₂ hm ⊢
  rwa [h₁,h₂] at hm

theorem Witnessed.base (h : Witnessed ω ν) (l : Finset Query) (N : ℕ) :
    ∃ n≥N, ∃ s : Site, ∀ q∈l, yes ν q ↔ yes (shift s (ω n)) q := by
  classical
  obtain ⟨n,hn,s,hx⟩ := h (l.image (fun q => (zero,q))) N
  refine ⟨n,hn,s,?_⟩
  intro q hq
  have he : shift s (ω n) zero q=ν zero q :=
    hx (zero,q) (Finset.mem_image_of_mem (fun q => (zero,q)) hq)
  unfold yes
  rw [he]

end
end CapOccurrence101


namespace CapTrunc101
open MeasureTheory Filter Topology CapBits101 CapSquare101
open scoped ENNReal
noncomputable section


open CapEmpirical101

def bit (b : Bool) : ℝ := if b then 1 else 0
def tickSum (k : ℕ) (z : Site) (N : ℕ) (ν : Code) :=
  ∑ i ∈ Finset.range N, bit (ν zero (indexed k z i))

theorem continuous_tickSum (k : ℕ) (z : Site) (N : ℕ) :
    Continuous (tickSum k z N) := by
  apply continuous_finsetSum
  intro i _
  exact (continuous_of_discreteTopology (f:=bit)).comp
    ((continuous_apply (indexed k z i)).comp (continuous_apply zero))

def countBC (k : ℕ) (z : Site) (N : ℕ) : BoundedContinuousFunction Code ℝ :=
  BoundedContinuousFunction.mkOfCompact ⟨_,continuous_tickSum k z N⟩

theorem count_nonneg (k : ℕ) (z : Site) (N : ℕ) (ν : Code) : 0 ≤ countBC k z N ν := by
  change 0≤tickSum k z N ν
  unfold tickSum
  exact Finset.sum_nonneg (fun i _ => by unfold bit;split <;> norm_num)

theorem count_mono (k : ℕ) (z : Site) (ν : Code) : Monotone (fun N => countBC k z N ν) := by
  intro i j h
  change tickSum k z i ν ≤ tickSum k z j ν
  unfold tickSum
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
    (fun i _ _ => by unfold bit;split <;>norm_num)

theorem prefix_value {k N t : ℕ} {z : Site} {ν : Code}
    (h : ∀ i < N, yes ν (indexed k z i) ↔ i<t) :
    countBC k z N ν = (min N t : ℕ) := by
  change tickSum k z N ν=_
  unfold tickSum
  have he : (Finset.range N).filter (fun i => ν zero (indexed k z i)=true) =
      Finset.range (min N t) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_range,lt_min_iff]
    constructor
    · exact fun ⟨hi,hq⟩ => ⟨hi,(h i hi).mp hq⟩
    exact fun ⟨hi,hq⟩ => ⟨hi,(h i hi).mpr hq⟩
  simp only [bit,←Finset.sum_filter,he,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]

theorem count_eqn {V I : Type} (B : CapSite101.Board V I) (h : Tests I)
    (s : Site) {k : ℕ} (hk : k<3) (z : Site) (N : ℕ) :
    countBC k z N (shift s (encode B h))=(min N (localSize B k (plus s z)) : ℕ) :=
  prefix_value (fun i _ => count_eq B h s hk z i)

def count (k : ℕ) (z : Site) (ν : Code) : ℝ≥0∞ :=
  ⨆ N, ENNReal.ofReal (countBC k z N ν)

theorem count_measurable (k : ℕ) (z : Site) : Measurable (count k z) :=
  Measurable.iSup (fun N => (countBC k z N).continuous.measurable.ennreal_ofReal)

variable {μ : ProbabilityMeasure Code} {k : ℕ} {z : Site}

theorem mean_eq (μ : ProbabilityMeasure Code) (k : ℕ) (z : Site) :
    ∫⁻ ν, count k z ν ∂(μ : Measure Code) =
      ⨆ N, ENNReal.ofReal (∫ ν, countBC k z N ν ∂(μ : Measure Code)) := by
  let F := fun N ν => ENNReal.ofReal (countBC k z N ν)
  have hm (N : ℕ) : Measurable (F N) :=
    (countBC k z N).continuous.measurable.ennreal_ofReal
  have hi : Monotone F := fun _ _ h ν => ENNReal.ofReal_le_ofReal (count_mono k z ν h)
  unfold count
  rw [lintegral_iSup hm hi]
  exact iSup_congr (fun N =>
    (ofReal_integral_eq_lintegral_ofReal ((countBC k z N).integrable _)
      (ae_of_all _ (count_nonneg k z N))).symm)

def Size (k : ℕ) (z : Site) (ν : Code) (m : ℕ) :=
  ∀ i : ℕ, yes ν (indexed k z i) ↔ i < m

theorem Size.eq {ν : Code} {m : ℕ} (h : Size k z ν m) : count k z ν=m := by
  have he (N : ℕ) : ENNReal.ofReal (countBC k z N ν) = (min N m : ℕ) := by
    rw [prefix_value (t:=m) (fun i _ => h i)]
    exact ENNReal.ofReal_natCast _
  unfold count
  apply le_antisymm
  · apply iSup_le
    intro N
    rw [he]
    exact Nat.cast_le.mpr (min_le_right _ _)
  exact le_iSup_of_le m (by rw [he,min_self])

theorem has_gap (k : ℕ) (z : Site) {ν : Code} (hc : count k z ν < ⊤) :
    ∃ m, ¬yes ν (indexed k z m) := by
  by_contra! h
  have hh (n : ℕ) : (n:ℝ≥0∞) ≤ count k z ν := by
    apply le_iSup_of_le n
    rw [prefix_value (t:=n) (fun i hi => iff_of_true (h i) hi)]
    simp
  have hs : ∀ n : ℕ, (n:ℝ) ≤ (count k z ν).toReal := by
    intro n
    simpa using ENNReal.toReal_mono hc.ne (hh n)
  obtain ⟨n,hn⟩ := exists_nat_gt (count k z ν).toReal
  exact (not_le.mpr hn) (hs n)

theorem formula {V I : Type} (B : CapSite101.Board V I) (h : Tests I)
    (hk : k<3) (n : ℕ) (hn : 0<n) (z : Site) (N : ℕ) :
    ∫ ν, countBC k z N ν ∂(law n hn (encode B h) : Measure Code) =
      ((∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, min N (localSize B k (plus (i,j) z)) : ℕ) : ℝ)
       / ((n:ℝ)*n) := by
  rw [empirical]
  simp only [count_eqn B h _ hk, Nat.cast_sum]
  rw [div_eq_mul_inv,mul_inv_rev]
  ac_rfl

theorem upper {V I : Type} {B : CapSite101.Board V I} {h : Tests I}
    (hk : k<3) {n : ℕ} (hn : 0<n) {K : ℕ}
    (hh : (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, localSize B k (plus (i,j) z)) ≤ K*(n*n))
    (N : ℕ) :
    ∫ ν, countBC k z N ν ∂(law n hn (encode B h) : Measure Code) ≤ K := by
  rw [formula B h hk]
  apply (div_le_iff₀ (by positivity : (0:ℝ)<n*(n:ℝ))).mpr
  have h₁ : (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      min N (localSize B k (plus (i,j) z))) ≤ K*(n*n) :=
    le_trans (Finset.sum_le_sum (fun _ _ => Finset.sum_le_sum (fun _ _ => min_le_right _ _))) hh
  exact_mod_cast h₁

theorem lower {V I : Type} {B : CapSite101.Board V I} {h : Tests I}
    {n : ℕ} (hn : 0<n) {K N : ℕ}
    (hh : n*n ≤ (2*K)*(∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, min N (localSize B 1 (i,j)))) :
    1 ≤ (2*(K:ℝ)) * ∫ ν, countBC 1 zero N ν ∂(law n hn (encode B h) : Measure Code) := by
  rw [formula B h (by decide : 1<3),←mul_div_assoc]
  apply (le_div_iff₀ (by positivity : (0:ℝ)<n*(n:ℝ))).mpr
  simp only [plus,zero,add_zero,one_mul]
  exact_mod_cast hh

variable {V I : Type} {B : ℕ → CapSite101.Board V I} {tests : ℕ → Tests I}

theorem size_exists {ν : Code} (h : CapOccurrence101.Witnessed (fun j => encode (B j) (tests j)) ν)
    (hk : k<3) (hc : count k z ν < ⊤) : ∃ m, Size k z ν m := by
  classical
  obtain ⟨m,hm⟩ := has_gap k z hc
  have hh : ∃ m, ¬yes ν (indexed k z m) := ⟨m,hm⟩
  let n := Nat.find hh
  have hn : ¬yes ν (indexed k z n) := Nat.find_spec hh
  refine ⟨n,?_⟩
  intro i
  constructor
  · intro hi
    obtain ⟨j,_,s,he⟩ := h.base {indexed k z n,indexed k z i} 0
    have h₀ := he (indexed k z n) (by simp)
    have h₁ := he (indexed k z i) (by simp)
    rw [count_eq _ _ _ hk] at h₀ h₁
    exact (h₁.mp hi).trans_le (le_of_not_gt (mt h₀.mpr hn))
  intro hi
  by_contra h'
  exact (not_le_of_gt hi) (Nat.find_min' hh h')

def FiniteAtAll (ν : Code) := ∀ k, k<3 → ∀ z, ∃ m, Size k z ν m

def Process (B : ℕ → CapSite101.Board V I) (tests : ℕ → Tests I) (K : ℕ)
    (μ : ProbabilityMeasure Code) : Prop :=
  (∀ s, invariant μ s) ∧
    (∀ᵐ ν ∂(μ : Measure Code),
      CapOccurrence101.Witnessed (fun j => encode (B j) (tests j)) ν ∧
      Coherent ν ∧ FiniteAtAll ν) ∧
    (∀ k, k<3 → ∀ z, ∫⁻ ν, count k z ν ∂(μ : Measure Code) ≤ K) ∧
    0 < ∫⁻ ν, count 1 zero ν ∂(μ : Measure Code)

set_option maxHeartbeats 1100000 in
theorem process {m : ℕ → ℕ} (hm : ∀ j, 0 < m j) (hg : Tendsto m atTop atTop)
    (B : ℕ → CapSite101.Board V I) (tests : ℕ → Tests I) {K N : ℕ}
    (hu : ∀ n k : ℕ, k<3 → ∀ z : Site,
      (∑ i ∈ Finset.range (m n), ∑ j ∈ Finset.range (m n), localSize (B n) k (plus (i,j) z)) ≤
        K*(m n*m n))
    (hl : ∀ n, m n*m n ≤ 2*K*(∑ i ∈ Finset.range (m n), ∑ j ∈ Finset.range (m n),
      min N (localSize (B n) 1 (i,j)))) :
    ∃ μ, Process B tests K μ := by
  obtain ⟨μ,φ,hφ,ht,hs⟩ := stationary hm hg (fun n => encode (B n) (tests n))
  have hi := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ht
  have h₀ (k : ℕ) (hk : k<3) (z : Site) :
      ∫⁻ ν, count k z ν ∂(μ : Measure Code) ≤ K := by
    rw [mean_eq]
    apply iSup_le
    intro d
    have hv : ∫ ν, countBC k z d ν ∂(μ : Measure Code) ≤ (K:ℝ) :=
      le_of_tendsto (hi (countBC k z d))
        (Eventually.of_forall (fun n => upper (h:=tests (φ n)) hk (hm (φ n)) (hu (φ n) k hk z) d))
    simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hv
  refine ⟨μ,hs,?_,h₀,?_⟩
  · have hh (k : ℕ) (z : Site) :
        ∀ᵐ ν ∂(μ : Measure Code), k < 3 → count k z ν < ⊤ := by
      by_cases hk : k<3
      · have hfin := (h₀ k hk z).trans_lt (ENNReal.natCast_lt_top K)
        exact (ae_lt_top (count_measurable k z) hfin.ne).mono (fun _ h _ => h)
      exact ae_of_all _ (fun _ h => False.elim (hk h))
    have hf : ∀ᵐ ν ∂(μ : Measure Code), ∀ k z, k < 3 → count k z ν < ⊤ :=
      ae_all_iff.mpr (fun k => ae_all_iff.mpr (hh k))
    filter_upwards [hf,CapOccurrence101.witnessed_ae (ω:=fun j => encode (B j) (tests j)) hm hφ ht] with ν hν hw
    exact ⟨hw,hw.coherent,fun k hk z => size_exists hw hk (hν k z hk)⟩
  have hl' : 1 ≤ (2*(K:ℝ))*∫ ν, countBC 1 zero N ν ∂(μ : Measure Code) :=
    ge_of_tendsto ((hi (countBC 1 zero N)).const_mul (2*(K:ℝ)))
      (Eventually.of_forall (fun n => lower (h:=tests (φ n)) (hm (φ n)) (hl (φ n))))
  have hp : 0 < ∫ ν, countBC 1 zero N ν ∂(μ : Measure Code) := by
    by_contra! hn
    exact not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0≤2*(K:ℝ)) hn)
      (lt_of_lt_of_le zero_lt_one hl')
  rw [mean_eq]
  exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hp) (le_iSup (fun n => ENNReal.ofReal (∫ ν, countBC 1 zero n ν ∂(μ : Measure Code))) N)

end
end CapTrunc101


#print axioms CapOccurrence101.supported
#print axioms CapOccurrence101.witnessed_ae
#print axioms CapOccurrence101.Witnessed.move
#print axioms CapOccurrence101.Witnessed.coherent
#print axioms CapOccurrence101.Witnessed.base
#print axioms CapTrunc101.mean_eq
#print axioms CapTrunc101.size_exists
#print axioms CapTrunc101.process
