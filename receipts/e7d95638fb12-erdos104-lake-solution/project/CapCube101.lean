import CapOffset101

namespace CapCube101
open MeasureTheory Filter Topology CapBits101 CapSquare101
open scoped ENNReal
noncomputable section


open CapEmpirical101 CapRef101 CapTrunc101 CapTransport101 CapOffset101 Classical
variable {ν : Code} {μ : ProbabilityMeasure Code} {w : Code → ℕ}

def values (w : Code → ℕ) (ν : Code) (s : Site) := w (shift s ν)
def tally (l : List Site) (w : Code → ℕ) (ν : Code) :=
  (l.map (values w ν)).sum

theorem tally_meas (l : List Site) (hw : Measurable w) :
    Measurable (tally l w) := by
  induction l with
  | nil => exact measurable_const
  | cons a l ih =>
    have ht : tally (a::l) w=(fun ν => w (shift a ν)+tally l w ν) := by
      funext ν
      simp [tally,values]
    rw [ht]
    exact (hw.comp (measurable_shift a)).add ih

theorem E_tally (hs : Stationary μ) (l : List Site) (hw : Measurable w) :
    E (μ : Measure Code) (tally l w) = l.length * E (μ : Measure Code) w := by
  induction l with
  | nil => simp [tally,E]
  | cons a l ih =>
    have ht : tally (a::l) w=(fun ν => w (shift a ν)+tally l w ν) := by
      funext ν
      simp [tally,values]
    have ha : Measurable (fun ν => w (shift a ν)) := hw.comp (measurable_shift a)
    rw [ht,E_add ha,ih]
    have he := E_preserve (show MeasurePreserving _ _ _ from hs.invariant a) hw
    change E (μ : Measure Code) (fun ν => w (shift a ν)) + _=_
    rw [he,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]

def event (w : Code → ℕ) (p q M : ℕ) (ν : Code) :=
  ∃ r : ℕ, r≤M ∧ p*((2*r+1)*(2*r+1)) ≤ q*tally (square zero r) w ν

theorem event_meas (hw : Measurable w) (p q M : ℕ) : Measurable (event w p q M) := by
  apply Measurable.exists
  intro r
  apply Measurable.and measurable_const
  exact (measurable_of_countable (fun n : ℕ => p*((2*r+1)*(2*r+1)) ≤ q*n)).comp
    (tally_meas (square zero r) hw)

theorem translated (s : Site) (r : ℕ) :
    ((square zero r).map (plus s)).Perm (square s r) := by
  have hinj : Function.Injective (plus s) := by
    intro a b h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    simp only [plus] at h₁ h₂
    exact Prod.ext (by omega) (by omega)
  rw [List.perm_ext_iff_of_nodup (List.Nodup.map hinj (square_nodup _ _)) (square_nodup _ _)]
  intro a
  rw [List.mem_map,mem_square]
  constructor
  · rintro ⟨b,hb,rfl⟩
    rw [mem_square] at hb
    dsimp only [zero] at hb
    dsimp only [plus]
    omega
  intro ha
  exact ⟨(a.1-s.1,a.2-s.2),by rw [mem_square];dsimp only [zero];omega,
    Prod.ext (by dsimp only [plus];omega) (by dsimp only [plus];omega)⟩

theorem tally_at (w : Code → ℕ) (ν : Code) (s : Site) (r : ℕ) :
    tally (square zero r) w (shift s ν)=tally (square s r) w ν := by
  unfold tally
  have ht := ((translated s r).map (values w ν)).sum_eq
  rw [←ht,List.map_map]
  have hs : values w (shift s ν)=values w ν ∘ plus s := by
    funext z
    have he : plus z s=plus s z := by simp [plus,add_comm]
    simp only [values,Function.comp_apply,shift_add,he]
  rw [hs]

theorem hits_event (w : Code → ℕ) (ν : Code) (p q M : ℕ) (s : Site) :
    hits (values w ν) p q M s=true ↔ event w p q M (shift s ν) := by
  rw [event,hits_iff]
  simp only [tally_at]
  rfl

theorem hit_count (w : Code → ℕ) (ν : Code) (p q M : ℕ) (l : List Site) :
    (l.filter (hits (values w ν) p q M)).length=tally l (mass (event w p q M)) ν := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases hh : hits (values w ν) p q M a=true
    · have he := (hits_event _ _ _ _ _ _).mp hh
      simp only [List.filter_cons,hh,if_true,List.length_cons,ih,tally,List.map_cons,List.sum_cons]
      simp [values,mass,he,add_comm]
    have he := mt (hits_event _ _ _ _ _ _).mpr hh
    rw [List.filter_cons,if_neg hh,ih]
    unfold tally
    rw [List.map_cons,List.sum_cons]
    simp [values,mass,he]

theorem double (M : ℕ) : (square zero (M+M)).length ≤ 4*(square zero M).length := by
  rw [square_card,square_card]
  have h := Nat.mul_le_mul (show 2*(M+M)+1≤2*(2*M+1) by omega)
    (show 2*(M+M)+1≤2*(2*M+1) by omega)
  exact h.trans (le_of_eq (by ring))

theorem bounded (hs : Stationary μ) (hw : Measurable w) (p q M : ℕ) :
    p * (μ:Measure Code) {ν | event w p q M ν} ≤
      16 * (q * E (μ:Measure Code) w) := by
  have hek (ν : Code) :
      p * tally (square zero M) (mass (event w p q M)) ν ≤
      4 * (q * tally (square zero (M+M)) w ν) := by
    rw [←hit_count]
    exact centered_weak_max (values w ν) p q M M zero
  have h := E_mono (μ:=(μ:Measure Code)) hek
  have hm := event_meas hw p q M
  rw [E_scale,E_scale,E_scale,E_tally hs _ (meas_mass hm),E_mass _ hm,E_tally hs _ hw] at h
  let d : ℝ≥0∞ := (square zero M).length
  have hd : d≠0 := by simp [d,square_card]
  refine (ENNReal.mul_le_mul_iff_right hd (ENNReal.natCast_ne_top _)).mp ?_
  calc
    _ = p*(d*(μ:Measure Code) {ν | event w p q M ν}) := by ac_rfl
    _ ≤ 4*(q*((square zero (M+M)).length * E (μ:Measure Code) w)) := h
    _ ≤ 4*(q*((4*d)*E (μ:Measure Code) w)) := by
      have hg : ((square zero (M+M)).length:ℝ≥0∞) ≤ 4*d := by
        unfold d
        exact_mod_cast double M
      gcongr
    _ = _ := by ring

def high (w : Code → ℕ) (p q : ℕ) (ν : Code) :=
  ∃ r : ℕ, p*((2*r+1)*(2*r+1)) ≤ q*tally (square zero r) w ν

theorem maximal (hs : Stationary μ) (hw : Measurable w) (p q : ℕ) :
    p * (μ:Measure Code) {ν | high w p q ν} ≤
      16 * (q * E (μ:Measure Code) w) := by
  let U := fun n => {ν | event w p q n ν}
  have hh : {ν | high w p q ν}=⋃ n, U n := by
    ext ν
    rw [Set.mem_iUnion]
    exact ⟨fun ⟨r,hr⟩ => ⟨r,r,le_rfl,hr⟩,fun ⟨_,r,_,hr⟩ => ⟨r,hr⟩⟩
  have hu : Monotone U := by
    intro m n h ν
    exact fun ⟨r,hr,hp⟩ => ⟨r,hr.trans h,hp⟩
  rw [hh,hu.measure_iUnion,ENNReal.mul_iSup]
  exact iSup_le (bounded hs hw p q)

theorem size_le {D : ℕ} (h : 1≤D) : (2*D+1)*(2*D+1) ≤ 9*(D*D) := by
  have hx : 2*D+1≤3*D := by omega
  exact (Nat.mul_le_mul hx hx).trans (le_of_eq (by ring))

theorem finite_max (hs : Stationary μ) (hw : Measurable w)
    (hf : E (μ:Measure Code) w < ⊤) :
    ∀ᵐ ν ∂(μ:Measure Code), ∃ C : ℕ, ∀ D : ℕ, 1≤D →
      tally (square zero D) w ν ≤ C*(D*D) := by
  let U := {ν | ¬∃ C : ℕ, ∀ D : ℕ, 1≤D → tally (square zero D) w ν ≤ C*(D*D)}
  rw [ae_iff]
  change (μ:Measure Code) U=0
  by_contra hm
  have hf' : 16 * E (μ:Measure Code) w < ⊤ := ENNReal.mul_lt_top (by norm_num) hf
  obtain ⟨p,hp⟩ := ENNReal.exists_nat_gt (ENNReal.div_ne_top hf'.ne hm)
  have hu : U ⊆ {ν | high w p 1 ν} := by
    intro ν hν
    by_contra hn
    apply hν
    refine ⟨p*9,?_⟩
    intro D hd
    by_contra! hg
    apply hn
    refine ⟨D,?_⟩
    rw [one_mul]
    exact (Nat.mul_le_mul_left p (size_le hd)).trans (by rw [←Nat.mul_assoc];exact hg.le)
  have hb := maximal hs hw p 1
  rw [Nat.cast_one,one_mul] at hb
  have hg := (ENNReal.div_lt_iff (Or.inl hm) (Or.inr hf'.ne)).mp hp
  exact (not_le.mpr hg) ((mul_le_mul_of_nonneg_left (measure_mono hu) bot_le).trans hb)

theorem tail_max (hs : Stationary μ) (w : ℕ → Code → ℕ) (hw : ∀ j, Measurable (w j))
    (hz : Tendsto (fun j => E (μ:Measure Code) (w j)) atTop (𝓝 0)) :
    ∀ᵐ ν ∂(μ:Measure Code), ∀ e : ℕ, ∃ j : ℕ, ∀ D : ℕ, 1≤D →
      e*tally (square zero D) (w j) ν ≤ D*D := by
  apply ae_all_iff.mpr
  intro e
  let U := {ν | ¬∃ j : ℕ, ∀ D : ℕ, 1≤D → e*tally (square zero D) (w j) ν ≤ D*D}
  rw [ae_iff]
  change (μ:Measure Code) U=0
  have h (j : ℕ) : U ⊆ {ν | high (w j) 1 (9*e) ν} := by
    intro ν hν
    by_contra hn
    apply hν
    refine ⟨j,?_⟩
    intro D hd
    by_contra! hg
    apply hn
    refine ⟨D,?_⟩
    rw [one_mul,Nat.mul_assoc 9 e]
    exact (size_le hd).trans (Nat.mul_le_mul_left _ hg.le)
  have hm (j : ℕ) : (μ:Measure Code) U ≤ (16*(↑(9*e:ℕ):ℝ≥0∞))*E (μ:Measure Code) (w j) := by
    have hg := maximal hs (hw j) 1 (9*e)
    rw [Nat.cast_one,one_mul,←mul_assoc] at hg
    exact (measure_mono (h j)).trans hg
  have he := ENNReal.Tendsto.const_mul hz
    (a:=(16*(↑(9*e:ℕ):ℝ≥0∞))) (Or.inr (ENNReal.mul_ne_top (by norm_num) (ENNReal.natCast_ne_top _)))
  rw [mul_zero] at he
  exact nonpos_iff_eq_zero.mp (ge_of_tendsto he (Eventually.of_forall hm))

end
end CapCube101

#print axioms CapCube101.E_tally
#print axioms CapCube101.bounded
#print axioms CapCube101.maximal
#print axioms CapCube101.finite_max
#print axioms CapCube101.tail_max
