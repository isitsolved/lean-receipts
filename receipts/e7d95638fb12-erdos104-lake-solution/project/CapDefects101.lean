import CapSpots101
import CapEntry101
import CapRoutes101
import CapCrossLimit101
import CapProcess101

namespace CapDefects101
open MeasureTheory Filter Topology CapBits101 CapSquare101
open scoped ENNReal
noncomputable section


open CapRef101 CapTrunc101 CapTransport101 CapCargo101 CapPrune101 CapSpots101
  CapDensity101 CapEntry101 CapRoutes101 CapSignal101 CapCrossLimit101 CapCanvas101
  CapWide101 Classical
variable {ν : Code} {μ : ProbabilityMeasure Code} {q d D : ℕ}
  {V I : Type} {F : Series V I ℝ} {tests : ℕ → Tests I}

def Lines (q : ℕ) (ν : Code) := live ν (final q)
def Marks (q : ℕ) (ν : Code) := keep ν (select (final q))
def cost (q : ℕ) := 2*(2*q)

def slow (q j : ℕ) (x : State) :=
  final q x ∧ ∃ n : ℕ, j≤n ∧
    cost q * CapOffset101.window jump (amount (select (final q))) n x < n

theorem meas_window {C : State → ℕ} (h : Measurable C) (n : ℕ) :
    Measurable (CapOffset101.window jump C n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have he : CapOffset101.window jump C (n+1) =
        (fun x => C x+CapOffset101.window jump C n (jump x)) := by
      funext x
      rw [CapOffset101.window]
    rw [he]
    exact h.add (ih.comp jump_meas)

theorem meas_slow (q j : ℕ) : Measurable (slow q j) := by
  apply (meas_final q).and
  apply Measurable.exists
  intro n
  apply Measurable.and measurable_const
  exact (measurable_of_countable (fun m : ℕ => cost q*m<n)).comp
    (meas_window (amount_meas (select_meas (meas_final q))) n)

theorem slow_tail (hs : Stationary μ) (ht : entries μ 0 Set.univ < ⊤)
    (hm : entries μ 1 Set.univ < ⊤) (q : ℕ) :
    ∀ᵐ ν ∂(μ:Measure Code), ∀ e : ℕ, ∃ j : ℕ, ∀ D : ℕ, 1≤D →
      e * (low ν (Lines q ν) (Marks q ν) (cost q) j D).card ≤ D*D := by
  have hd : ∀ᵐ x ∂entries μ 0, ∀ m n : ℕ, m≤n → slow q n x → slow q m x :=
    ae_of_all _ (fun _ _ _ h ⟨hx,k,hk,hk'⟩ => ⟨hx,k,h.trans hk,hk'⟩)
  have hz : ∀ᵐ x ∂entries μ 0, ∀ᶠ m in atTop, ¬slow q m x := by
    rw [entries_ae]
    filter_upwards [final_dense hs hm q] with ω hω
    intro i hi
    by_cases hf : final q (ω,i)
    · have hx : Lines q ω (point i) := ⟨hi,by rw [reset_here];exact hf⟩
      have hh := hω _ hx
      rw [reset_here] at hh
      obtain ⟨J,hJ⟩ := eventually_atTop.mp hh
      filter_upwards [eventually_ge_atTop J] with m h
      exact fun ⟨_,n,hn,hn'⟩ => (not_lt_of_ge (hJ n (h.trans hn))) hn'
    exact Eventually.of_forall (fun _ h => hf h.1)
  filter_upwards [hs.limit,tail hs (by decide : 0<3) ht (slow q) (meas_slow q) hd hz]
    with ν hν hx
  intro e
  obtain ⟨j,hj⟩ := hx e
  refine ⟨j,?_⟩
  intro D hD
  apply le_trans (b:=e*(selected 0 (slow q j) (square zero D).toFinset ν).card) _ (hj _ hD)
  apply Nat.mul_le_mul_left
  apply Finset.card_le_card
  intro a ha
  obtain ⟨htick,hl,n,hn,hbad⟩ := Finset.mem_filter.mp ha
  obtain ⟨hs',ht'⟩ := (mem_ticks hν).mp htick
  refine (member hν (by decide)).mpr
    ⟨(Finset.mem_filter.mp (mem_sites.mpr hs')).1,ht',hl.2,n,hn,?_⟩
  by_contra! hg
  obtain ⟨H,hH,he⟩ := ledger hν (select (final q)) n ht'
  exact hbad ⟨H,hH,by rw [he];exact hg⟩

theorem mark_meas (q : ℕ) (p : Ref) : Measurable (fun ν => Marks q ν p) :=
  (query_meas (1,[p])).and ((select_meas (meas_final q)).comp (meas_reset p))

theorem mark_shift (hν : Limit ν) (q : ℕ) (s : Site) (p : Ref) :
    Marks q (shift s ν) p ↔ Marks q ν (moveRef s p) := by
  unfold Marks keep
  rw [reset_move]
  exact and_congr (hν.coherent s (1,[p])) Iff.rfl

theorem gap_sparse (hs : Stationary μ) (hc : entries μ 2 Set.univ < ⊤) (q : ℕ) :
    ∀ᵐ ν ∂(μ:Measure Code), Sparse 2 (fun ω => gap ω (Marks q ω)) ν := by
  apply sparse hs (by decide) hc _ (gap_meas (mark_meas q))
  · exact fun _ h j s => gap_move h.coherent s (mark_shift h q s) j
  · exact ae_of_all _ (fun _ _ _ _ he => gap_mono he)
  filter_upwards [hs.limit] with ν hν
  intro a
  obtain ⟨m,hm⟩ := gap_ends hν (Marks q ν) a
  filter_upwards [eventually_ge_atTop m] with n hn
  exact mt (gap_mono hn) hm

theorem busy_sparse (hs : Stationary μ) (hc : entries μ 2 Set.univ < ⊤) :
    ∀ᵐ ν ∂(μ:Measure Code), ∀ m, Sparse 2 (fun ω => busy ω m) ν := by
  apply ae_all_iff.mpr
  intro m
  apply sparse hs (by decide) hc _ (busy_meas m)
  · exact fun _ h j s => busy_move h.coherent s m j
  · exact ae_of_all _ (fun _ _ _ _ he => busy_mono he)
  filter_upwards [hs.limit] with ν hν
  intro a
  obtain ⟨k,hk⟩ := busy_ends hν m a
  filter_upwards [eventually_ge_atTop k] with n hn
  exact mt (busy_mono hn) hk

theorem div_bound (h : 0<d) (hD : d≤D) : D≤2*d*(D/d) := by
  have hu := Nat.div_add_mod D d
  have hv := Nat.mod_lt D h
  have hp := Nat.div_pos hD h
  have he : d ≤ d*(D/d) := Nat.le_mul_of_pos_right _ hp
  rw [mul_assoc,two_mul]
  omega

theorem div_charge {t x y : ℕ} (hd : 0<d) (hD : d≤D)
    (hx : D/d*x≤y) (hy : 16*d*d*t*y ≤ 2*D*(2*D)) :
    t*x ≤ D/d := by
  have hp := Nat.div_pos hD hd
  have hg := div_bound hd hD
  have hu := Nat.mul_le_mul_left 2 hg
  have hb : 0<16*d*d*(D/d) := by positivity
  apply Nat.le_of_mul_le_mul_left _ hb
  calc
    _ = 16*d*d*t*(D/d*x) := by ring
    _ ≤ 16*d*d*t*y := Nat.mul_le_mul_left _ hx
    _ ≤ 2*D*(2*D) := hy
    _ ≤ 2*(2*d*(D/d))*(2*(2*d*(D/d))) := Nat.mul_le_mul hu hu
    _ = _ := by ring

theorem div_total {C x y : ℕ} (hd : 0<d) (hD : d≤D)
    (hx : D/d*x≤y) (hy : y ≤ C*(2*D*(2*D))) :
    x ≤ (8*d*C)*D := by
  have hp := Nat.div_pos hD hd
  have hg := div_bound hd hD
  apply Nat.le_of_mul_le_mul_left _ hp
  calc
    _ ≤ y := hx
    _ ≤ C*(2*D*(2*D)) := hy
    _ ≤ C*(2*(2*d*(D/d))*(2*D)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hg))
    _ = _ := by ring

def Pop (ν : Code) (k : ℕ) :=
  ∃ C : ℕ, ∀ D : ℕ, 1≤D → (refs ν k (square zero D).toFinset).card ≤ C*(D*D)

theorem linear (hν : Limit ν) (hd : 0<d) (h : Beam d ν) (hp : Pop ν 0) (L : Ref → Prop) :
    ∃ C : ℕ, ∀ D : ℕ, d≤D → (carriers ν L D).card ≤ C*D := by
  obtain ⟨C,hC⟩ := hp
  refine ⟨8*d*C,?_⟩
  intro D hD
  apply div_total hd hD (total hν h hD)
  apply le_trans _ (hC (2*D) (by omega))
  apply Finset.card_le_card
  intro a ha
  obtain ⟨hz,hi⟩ := mem_refs.mp ha
  exact mem_refs.mpr ⟨(Finset.mem_filter.mp hz).1,hi⟩

def Rare (ν : Code) (d q : ℕ) :=
  ∀ t : ℕ, ∀ᶠ D : ℕ in atTop,
    t * (deficient ν (Lines q ν) (Marks q ν) (cost q) D (D/d)).card ≤ D/d

theorem rare (hν : Limit ν) (hd : 0<d) (h : Beam d ν)
    (hy : ∀ e : ℕ, ∃ j : ℕ, ∀ D : ℕ, 1≤D →
      e * (low ν (Lines q ν) (Marks q ν) (cost q) j D).card ≤ D*D) :
    Rare ν d q := by
  intro t
  obtain ⟨j,hj⟩ := hy (16*d*d*t)
  filter_upwards [eventually_ge_atTop d,eventually_ge_atTop (j*d)] with D hD hD'
  exact div_charge hd hD
    (aggregate hν h hD (L:=Lines q ν) (M:=Marks q ν) (q:=cost q)
      (fun hx => live_same hν hx) ((Nat.le_div_iff_mul_le hd).mpr hD'))
    (hj _ (by omega))

theorem enough (hd : 0<d) (hr : Rare ν d q) :
    ∀ᶠ D : ℕ in atTop, cost q *
      ((deficient ν (Lines q ν) (Marks q ν) (cost q) D (D/d)).card+2) ≤ D/d := by
  filter_upwards [hr (2*cost q),eventually_ge_atTop ((4*cost q)*d)] with D hD hD'
  have hx := (Nat.le_div_iff_mul_le hd).mpr hD'
  rw [mul_add]
  rw [mul_assoc] at hD
  omega

def Generated (ν : Code) (L M : Ref → Prop) :=
  ∃ seed : List Ref, seed.Nodup ∧ (∀ a∈seed, L a ∧ col a=0) ∧
    ∀ a : Ref, L a → col a=0 → ∃ n : ℕ, CapSeed101.Built (Inc ν L M) seed n a

structure Snapshot (F : Series V I ℝ) (tests : ℕ → Tests I) (ν : Code) (d q : ℕ) : Prop where
  exact_window : CapOccurrence101.Witnessed (fun j => encode (F.B j) (tests j)) ν
  limit : Limit ν
  d_large : 1024≤d
  pos : 0<q
  original : ∃ i : ℕ, Marks q ν (point i)
  beam : Beam d ν
  across : Across d ν
  regular : Regular ν q
  rare : Rare ν d q
  gap_small : Sparse 2 (fun ω => gap ω (Marks q ω)) ν
  busy_small : ∀ m, Sparse 2 (fun ω => busy ω m) ν
  tick_bound : Pop ν 0
  mark_bound : Pop ν 1
  pair_bound : Pop ν 2

namespace Snapshot
variable (S : Snapshot F tests ν d q)
include S

theorem line_bound : ∃ C : ℕ, ∀ D : ℕ, d≤D → (carriers ν (Lines q ν) D).card ≤ C*D :=
  linear S.limit (by have := S.d_large;omega) S.beam S.tick_bound _

theorem generated : Generated ν (Lines q ν) (Marks q ν) :=
  generate S.limit S.d_large (by have := S.pos;omega)
    (fun _ h => h.1) S.regular (enough (by have := S.d_large;omega) S.rare)

theorem closed {a b : Ref} (hab : same ν a b) :
    Lines q ν a → Lines q ν b := live_same S.limit hab

theorem owners {a b : Ref} (hab : owns ν a b) :
    Marks q ν b → Lines q ν a := live_owner S.limit hab

theorem rate (a : Ref) (ha : Lines q ν a) :
    ∃ J : ℕ, ∀ n : ℕ, J≤n → Counts ν (Marks q ν) (cost q) n a := S.regular a ha

end Snapshot

set_option maxHeartbeats 800000 in
theorem snapshot (ha : Accumulates ℝ) (F : Series V I ℝ) :
    ∃ d : ℕ, ∀ tests : ℕ → Tests I, ∃ q ν, Snapshot F tests ν d q := by
  obtain ⟨d,hd,hb⟩ := both_ae ha F
  refine ⟨d,?_⟩
  intro tests
  obtain ⟨μ,hμ⟩ := CapProcess101.from_series F tests
  have hv := fun j => (F.finite j).valid
  have hs := stationary_of hμ hv
  have h₀ := finite_total hμ hs (by decide : 0<3)
  have h₁ := finite_total hμ hs (by decide : 1<3)
  have h₂ := finite_total hμ hs (by decide : 2<3)
  obtain ⟨q,hq,hm,hr⟩ := prune hμ hv
  have hth : ∀ᵐ ν ∂(μ:Measure Code),
      (∃ i : ℕ, Marks q ν (point i)) → Snapshot F tests ν d q := by
    filter_upwards [hμ.2.1,hb hμ,hr,slow_tail hs h₀ h₁ q,
      gap_sparse hs h₂ q,busy_sparse hs h₂,population hs (by decide) h₀,
      population hs (by decide) h₁,population hs (by decide) h₂] with
        ν hw hx hl ht hg hu ht₀ ht₁ ht₂
    intro ho
    exact ⟨hw.1,hx.1,hd,hq,ho,hx.2.1,hx.2.2,hl,
      rare hx.1 (by omega) hx.2.1 ht,hg,hu,ht₀,ht₁,ht₂⟩
  obtain ⟨ν,h,h'⟩ := CapPrune101.witness hm hth
  exact ⟨q,ν,h h'⟩

theorem from_large (hn : CapRank101.PositiveRoots ℝ) (ha : Accumulates ℝ)
    (hc : CapOrder101.Complete ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (large : ∀ n : Nat, ∃ o : CapSupply101.Original V I ℝ, n ≤ o.s.length ∧
      δ*(cnt ℝ o.s.length*cnt ℝ o.s.length) ≤ cnt ℝ o.lines.length) :
    ∃ (F : Series V I ℝ) (d : ℕ), ∀ tests : ℕ → Tests I, ∃ (q : ℕ) (ν : Code),
      Snapshot F tests ν d q ∧ Generated ν (Lines q ν) (Marks q ν) := by
  obtain ⟨F⟩ := series hn ha hc hδ hδ' large
  obtain ⟨d,hd⟩ := snapshot ha F
  refine ⟨F,d,?_⟩
  intro tests
  obtain ⟨q,ν,h⟩ := hd tests
  exact ⟨q,ν,h,h.generated⟩

end
end CapDefects101

#print axioms CapDefects101.slow_tail
#print axioms CapDefects101.gap_sparse
#print axioms CapDefects101.busy_sparse
#print axioms CapDefects101.rare
#print axioms CapDefects101.Snapshot.generated
#print axioms CapDefects101.Snapshot.line_bound
#print axioms CapDefects101.snapshot
#print axioms CapDefects101.from_large
