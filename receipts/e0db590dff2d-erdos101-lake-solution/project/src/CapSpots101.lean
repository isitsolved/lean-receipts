import CapCube101
import CapPalmPrune101

namespace CapSpots101
open MeasureTheory Filter Topology CapBits101 CapSquare101
open scoped ENNReal
noncomputable section


open CapRef101 CapTrunc101 CapTransport101 CapOffset101 CapCargo101 CapCube101 CapPrune101 Classical
variable {ν : Code} {μ : ProbabilityMeasure Code} {k : ℕ} {a : Ref}
  {A : State → Prop}

def weight (k : ℕ) (A : State → Prop) (ν : Code) :=
  readCount (∑' i, valve (yes ν (indexed k zero i) ∧ A (ν,i)) 1)

def selected (k : ℕ) (A : State → Prop) (U : Finset Site) (ν : Code) :=
  (refs ν k U).filter (fun a => A (reset ν a))

theorem member {U : Finset Site} (hν : Limit ν) (hk : k<3) :
    a∈selected k A U ν ↔ a.1∈U ∧ yes ν (k,[a]) ∧ A (reset ν a) := by
  rw [selected,Finset.mem_filter,mem_refs,←hν.length_iff hk,and_assoc]
  rfl

theorem weight_meas (k : ℕ) (ha : Measurable A) : Measurable (weight k A) := by
  apply read_meas.comp
  apply Measurable.tsum
  intro i
  exact valve_meas ((meas_yes _).inter ((ha.comp (meas_include i)).setOf)) measurable_const

def slots (k : ℕ) (A : State → Prop) (ν : Code) :=
  (Finset.range (lengthAt k zero ν)).filter (fun i => A (ν,i))

theorem weight_card (hν : Limit ν) (hk : k<3) (A : State → Prop) :
    (weight k A ν:ℝ≥0∞) = ∑' i, valve (yes ν (indexed k zero i) ∧ A (ν,i)) 1 := by
  let U := slots k A ν
  have he (i : ℕ) : i∈U ↔ yes ν (indexed k zero i) ∧ A (ν,i) := by
    rw [hν.length_iff hk]
    simp [U,slots]
  have hg : (∑' i, valve (yes ν (indexed k zero i) ∧ A (ν,i)) 1)=(U.card:ℝ≥0∞) := by
    rw [tsum_eq_sum (s:=U) (f:=fun i => valve (yes ν (indexed k zero i) ∧ A (ν,i)) 1)
      (fun i hi => if_neg (mt (he i).mpr hi))]
    calc
      _ = ∑ _ ∈ U, (1:ℝ≥0∞) := Finset.sum_congr rfl
        (fun i hi => if_pos ((he i).mp hi))
      _ = _ := by simp
  rw [weight,hg,read_nat]

theorem weight_sum (hν : Limit ν) (hk : k<3) (A : State → Prop) (z : Site) :
    (weight k A (shift z ν):ℝ≥0∞) =
      ∑' i, valve (yes ν (indexed k z i) ∧ A (reset ν (z,i))) 1 := by
  rw [weight_card (hν.shifted z) hk]
  refine tsum_congr fun i => ?_
  rw [hν.coherent]
  have he : moveQuery z (indexed k zero i)=indexed k z i := by
    simp [indexed,moveQuery,moveRef,zero,plus]
  rw [he]
  rfl

theorem tally_card (hν : Limit ν) (hk : k<3) (A : State → Prop) (D : ℕ) :
    tally (square zero D) (weight k A) ν=(selected k A (square zero D).toFinset ν).card := by
  let U := (square zero D).toFinset
  let H := fun a : Ref => a.1 ∈ U ∧ yes ν (k,[a]) ∧ A (reset ν a)
  have hs : (∑' a : Ref, valve (H a) 1)=(selected k A U ν).card :=
    valve_card (fun _ => member hν hk)
  rw [ENNReal.tsum_prod'] at hs
  let f := fun z : Site => ∑' i, valve (H (z,i)) 1
  have hf : ∀ z∉U, f z=0 :=
    fun _ hz => ENNReal.tsum_eq_zero.mpr (fun _ => if_neg (fun h => hz h.1))
  change ∑' z, f z=(selected k A U ν).card at hs
  rw [tsum_eq_sum hf] at hs
  have h₁ : tally (square zero D) (weight k A) ν =
      ∑ z∈U, weight k A (shift z ν) := (List.sum_toFinset _ (square_nodup _ _)).symm
  apply Nat.cast_injective (R:=ℝ≥0∞)
  rw [h₁,Nat.cast_sum,←hs]
  refine Finset.sum_congr rfl (fun z hz => ?_)
  rw [weight_sum hν hk]
  refine tsum_congr fun i => ?_
  simp [H,hz,indexed]

theorem weight_integral (hs : Stationary μ) (hk : k<3) (hA : Measurable A) :
    E (μ:Measure Code) (weight k A)=entries μ k {x | A x} := by
  rw [←E_mass _ hA]
  refine Eq.trans ?_ (series_formula μ k (toEN (meas_mass hA))).symm
  unfold E
  apply lintegral_congr_ae
  filter_upwards [hs.limit] with ν hν
  rw [weight_card hν hk]
  apply tsum_congr
  intro i
  by_cases h : A (ν,i) <;> simp [mass,valve,h]

theorem population (hs : Stationary μ) (hk : k<3) (hf : entries μ k Set.univ < ⊤) :
    ∀ᵐ ν ∂(μ:Measure Code), ∃ C : ℕ, ∀ D : ℕ, 1≤D →
      (refs ν k (square zero D).toFinset).card ≤ C*(D*D) := by
  let A := fun _ : State => True
  have ha : Measurable A := measurable_const
  have he := weight_integral hs hk ha
  have ht : E (μ:Measure Code) (weight k A) < ⊤ := by
    rw [he]
    exact hf
  filter_upwards [hs.limit,finite_max hs (weight_meas k ha) ht] with ν hν hx
  obtain ⟨C,hC⟩ := hx
  refine ⟨C,?_⟩
  intro D hd
  have hh := hC D hd
  rw [tally_card hν hk] at hh
  simpa [selected,A] using hh

theorem tail (hs : Stationary μ) (hk : k<3) (hf : entries μ k Set.univ < ⊤)
    (P : ℕ → State → Prop) (hp : ∀ j, Measurable (P j))
    (hd : ∀ᵐ x ∂entries μ k, ∀ m n : ℕ, m≤n → P n x → P m x)
    (hz : ∀ᵐ x ∂entries μ k, ∀ᶠ m in atTop, ¬P m x) :
    ∀ᵐ ν ∂(μ:Measure Code), ∀ e : ℕ, ∃ j : ℕ, ∀ D : ℕ, 1≤D →
      e*(selected k (P j) (square zero D).toFinset ν).card ≤ D*D := by
  have ha : ∀ᵐ x ∂entries μ k, Antitone (fun j => mass (P j) x) := by
    filter_upwards [hd] with x hx
    intro m n h
    by_cases hn : P n x
    · simp [mass,hn,hx _ _ h hn]
    simp [mass,hn]
  have hb : E (entries μ k) (mass (P 0)) < ⊤ :=
    by rw [E_mass _ (hp 0)];exact (measure_mono (Set.subset_univ _)).trans_lt hf
  have he : ∀ᵐ x ∂entries μ k, ∀ᶠ j in atTop, mass (P j) x=0 :=
    hz.mono (fun _ hx => hx.mono (fun _ hj => by simp [mass,hj]))
  have ht := tail_zero (fun j => mass (P j)) (fun j => meas_mass (hp j)) ha hb he
  have hw : Tendsto (fun j => E (μ:Measure Code) (weight k (P j))) atTop (𝓝 0) :=
    ht.congr' (Eventually.of_forall (fun j =>
      (E_mass _ (hp j)).trans (weight_integral hs hk (hp j)).symm))
  filter_upwards [hs.limit,tail_max hs _ (fun j => weight_meas k (hp j)) hw] with ν hν hx
  intro e
  obtain ⟨j,hj⟩ := hx e
  exact ⟨j,fun D hd => by rw [←tally_card hν hk];exact hj D hd⟩

def Sparse (k : ℕ) (P : Code → ℕ → Ref → Prop) (ν : Code) :=
  ∀ e : ℕ, ∃ j : ℕ, ∀ D : ℕ, 1≤D →
    e * ((refs ν k (square zero D).toFinset).filter (P ν j)).card ≤ D*D

theorem sparse (hs : Stationary μ) (hk : k<3) (hf : entries μ k Set.univ < ⊤)
    (P : Code → ℕ → Ref → Prop)
    (hp : ∀ j a, Measurable (fun ν => P ν j a))
    (ht : ∀ ν, Limit ν → ∀ j s a, P (shift s ν) j a ↔ P ν j (moveRef s a))
    (hd : ∀ᵐ ν ∂(μ:Measure Code), ∀ a m n, m≤n → P ν n a → P ν m a)
    (hz : ∀ᵐ ν ∂(μ:Measure Code), ∀ a, ∀ᶠ m in atTop, ¬P ν m a) :
    ∀ᵐ ν ∂(μ:Measure Code), Sparse k P ν := by
  let Q := fun j (x : State) => P x.1 j (point x.2)
  have hm (j : ℕ) : Measurable (Q j) :=
    measurable_from_prod_countable_left (fun i => hp j (point i))
  have ho : ∀ᵐ x ∂entries μ k, ∀ m n, m≤n → Q n x → Q m x := by
    rw [entries_ae]
    exact hd.mono (fun _ h i _ => h (point i))
  have hz' : ∀ᵐ x ∂entries μ k, ∀ᶠ m in atTop, ¬Q m x := by
    rw [entries_ae]
    exact hz.mono (fun _ h i _ => h (point i))
  filter_upwards [hs.limit,tail hs hk hf Q hm ho hz'] with ν hν hx
  have he (j : ℕ) : (fun a => Q j (reset ν a))=P ν j := by
    funext a
    have he' := ht ν hν j a.1 (point a.2)
    rw [move_point] at he'
    exact propext he'
  intro e
  obtain ⟨j,hj⟩ := hx e
  refine ⟨j,?_⟩
  intro D hd'
  have hy := hj D hd'
  simp only [selected,he] at hy
  exact hy

end
end CapSpots101

#print axioms CapSpots101.weight_sum
#print axioms CapSpots101.tally_card
#print axioms CapSpots101.weight_integral
#print axioms CapSpots101.population
#print axioms CapSpots101.tail
#print axioms CapSpots101.sparse
