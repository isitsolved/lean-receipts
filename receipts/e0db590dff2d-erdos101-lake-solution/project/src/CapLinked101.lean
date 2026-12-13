import CapTapeSupply101

namespace CapLinked101
open MeasureTheory Filter Topology CapBits101 CapSquare101
open scoped ENNReal
noncomputable section


open CapRef101 CapCanvas101 CapCluster101 CapSeedField101 CapWord101 CapChart101
  CapDefects101 CapRoutes101 CapReturn101 CapTransport101 CapCargo101 CapPrune101
  CapEntry101 CapDensity101 CapTape101 CapTapeSupply101 Classical

variable {ν : Code} {a b u : Ref} {q d D E : ℕ}
    {V I : Type} {F : Series V I ℝ} {extra : ℕ → Tests I} {P : Code → Prop} {s z : Site}

def links (q : ℕ) (a : Ref) (P : Code → Prop) (ν : Code) (D : ℕ) :=
  (centers P ν D).filter fun s => Route ν (Marks q ν) a (moveRef s a)

def Recur (q : ℕ) (a : Ref) (P : Code → Prop) (ν : Code) :=
  ∃ e:ℕ, ∃ᶠ n:ℕ in atTop, (2^n)*(2^n) ≤ e*(links q a P ν (2^n)).card

def Failure (q : ℕ) (a : Ref) (P : Code → Prop) (ν : Code) :=
  P ν ∧ Lines q ν a ∧ ¬ Recur q a P ν

theorem line_meas (q : ℕ) (a : Ref) : Measurable (fun ν => Lines q ν a) :=
  (CapRoutes101.query_meas (0,[a])).and ((meas_final q).comp (meas_reset a))

theorem line_shift (hν : Limit ν) (q : ℕ) (s : Site) (a : Ref) :
    Lines q (shift s ν) a ↔ Lines q ν (moveRef s a) := by
  unfold Lines live
  rw [reset_move]
  exact and_congr (hν.coherent s (0,[a])) Iff.rfl

theorem links_meas (hp : Measurable P) (q : ℕ) (a : Ref) (D : ℕ) :
    Measurable (fun ν => (links q a P ν D).card) := by
  simp only [links, centers, Finset.filter_filter]
  induction (square zero D).toFinset using Finset.induction_on with
  | empty => simpa only [Finset.filter_empty,Finset.card_empty] using
      (measurable_const (a:=(0:ℕ)) : Measurable (fun _ : Code => (0:ℕ)))
  | @insert z S hz ih =>
    have ht := (hp.comp (CapEmpirical101.measurable_shift z)).and
      (route_meas (mark_meas q) a (moveRef z a))
    simp only [Finset.filter_insert, apply_ite Finset.card,
      Finset.card_insert_of_notMem (fun h => hz (Finset.mem_filter.mp h).1)]
    exact Measurable.ite (measurableSet_setOfPred.mpr ht) (ih.add_const 1) ih

theorem recur_meas (hp : Measurable P) (q : ℕ) (a : Ref) :
    Measurable (Recur q a P) := by
  unfold Recur
  simp only [frequently_atTop]
  apply Measurable.exists
  intro e
  apply Measurable.forall
  intro N
  apply Measurable.exists
  intro n
  exact (measurable_of_countable (fun y : ℕ => N≤n ∧ (2^n)*(2^n)≤e*y)).comp
    (links_meas hp q a (2^n))

theorem fail_meas (hp : Measurable P) (q : ℕ) (a : Ref) :
    Measurable (Failure q a P) :=
  hp.and ((line_meas q a).and (recur_meas hp q a).not)

def bunch (q : ℕ) (a : Ref) (P : Code → Prop) (ν : Code) (D : ℕ) (u : Ref) :=
  (centers (Failure q a P) ν D).filter (fun z => Route ν (Marks q ν) u (moveRef z a))

theorem move_diff (hν : Limit ν) (hs : s∈bunch q a P ν E u)
    (he : E≤D) (hz : z∈bunch q a P ν D u) :
    z-s ∈ links q a P (shift s ν) (D+D) := by
  obtain ⟨hs₁,hs₂⟩ := Finset.mem_filter.mp hs
  obtain ⟨hz₁,hz₂⟩ := Finset.mem_filter.mp hz
  obtain ⟨hs',-⟩ := centers_mem.mp hs₁
  obtain ⟨hz',hp,-⟩ := centers_mem.mp hz₁
  refine Finset.mem_filter.mpr ⟨centers_mem.mpr ⟨?_,?_⟩,?_⟩
  · rw [mem_square] at hs' hz' ⊢
    simp only [zero,Prod.fst_sub,Prod.snd_sub] at hs' hz' ⊢
    omega
  · have hi : plus (z-s) s=z := by simp [plus]
    rwa [shift_add,hi]
  rw [route_move hν.coherent s (mark_shift hν q s)]
  have hi : moveRef s (moveRef (z-s) a)=moveRef z a := by
    simp only [moveRef,plus,Prod.fst_sub,Prod.snd_sub]
    exact Prod.ext (Prod.ext (by dsimp only;omega) (by dsimp only;omega)) rfl
  rw [hi]
  exact (hs₂.flip hν).join hz₂

theorem thin_bunch (hν : Limit ν) (q : ℕ) (P : Code → Prop) (a u : Ref) (r : ℕ) :
    ∀ᶠ n : ℕ in atTop, r*(bunch q a P ν (2^n) u).card ≤ 2^n*2^n := by
  by_cases hy : ∃ E : ℕ, ∃ s : Site, s∈bunch q a P ν E u
  · obtain ⟨E,s,hs⟩ := hy
    have hn := (centers_mem.mp (Finset.mem_filter.mp hs).1).2.2.2
    have hn' := not_frequently.mp (fun h => hn ⟨4*r,h⟩)
    obtain ⟨N,hN⟩ := eventually_atTop.mp hn'
    filter_upwards [eventually_ge_atTop (E+N)] with n hh
    have hn'' := hN (n+1) (by omega)
    have he : E≤2^n := by have h : n<2^n := Nat.lt_two_pow_self;omega
    have hc : (bunch q a P ν (2^n) u).card ≤ (links q a P (shift s ν) (2^n+2^n)).card := by
      apply Finset.card_le_card_of_injOn (fun z => z-s)
      · exact fun _ h => move_diff hν hs he h
      exact fun _ _ _ _ h => sub_left_inj.mp h
    rw [pow_succ, Nat.mul_two,show (2^n+2^n)*(2^n+2^n)=4*(2^n*2^n) by ring,
      Nat.mul_assoc] at hn''
    have h := Nat.mul_le_mul_left r hc
    omega
  filter_upwards with n
  have he : bunch q a P ν (2^n) u = ∅ :=
    Finset.eq_empty_of_forall_notMem (fun s h => hy ⟨_,s,h⟩)
  simp [he]

theorem never {tests : ℕ → Tests I} (H : Snapshot F tests ν d q)
    (a : Ref) (P : Code → Prop) : ¬Returns (Failure q a P) ν := by
  rintro ⟨r,hr⟩
  have hq : 0<cost q := by have := H.pos; unfold cost;omega
  obtain ⟨l,-,-,hl⟩ := (CapSeedField101.core H).finitely_many H.d_large hq
    (CapDefects101.enough (by have := H.d_large;omega) H.rare)
  let U := l.toFinset
  let k := (U.card+1)*r
  have hev : ∀ᶠ n : ℕ in atTop, ∀ u∈U,k*(bunch q a P ν (2^n) u).card ≤ 2^n*2^n :=
    (eventually_all_finset U).mpr (fun u _ => thin_bunch H.limit q P a u k)
  obtain ⟨n,h₁,h₂⟩ := (hr.and_eventually hev).exists
  let X := centers (Failure q a P) ν (2^n)
  let B := bunch q a P ν (2^n)
  have hs : X ⊆ U.biUnion B := by
    intro s hx
    have h := (centers_mem.mp hx).2.2.1
    obtain ⟨u,hu,hr⟩ := hl _ ((line_shift H.limit q s a).mp h)
    exact Finset.mem_biUnion.mpr ⟨u,List.mem_toFinset.mpr hu,Finset.mem_filter.mpr ⟨hx,hr⟩⟩
  have bound : (U.card+1)*(2^n*2^n) ≤ U.card*(2^n*2^n) := by
    calc
      _ ≤ (U.card+1)*(r*X.card) := Nat.mul_le_mul_left _ h₁
      _ = k*X.card := (Nat.mul_assoc _ _ _).symm
      _ ≤ k*(∑ u∈U,(B u).card) := Nat.mul_le_mul_left k
        ((Finset.card_le_card hs).trans Finset.card_biUnion_le)
      _ = ∑ u∈U,k*(B u).card := Finset.mul_sum _ _ _
      _ ≤ U.card • (2^n*2^n) := Finset.sum_le_card_nsmul _ _ _ h₂
      _ = _ := smul_eq_mul _ _
  exact (Nat.not_succ_le_self U.card) (Nat.le_of_mul_le_mul_right bound (by positivity))

theorem linked (hs : Supply F extra d q) {ι : Type} [Countable ι]
    (P : ι → Code → Prop) (hm : ∀ i,Measurable (P i)) :
    ∃ ν, Snapshot F (dual F extra) ν d q ∧ Complete ν q ∧
      ∀ i a, P i ν → Lines q ν a → Recur q a (P i) ν := by
  obtain ⟨ν,H,hc,hr⟩ := hs (fun x : ι × Ref => Failure q x.2 (P x.1))
    (fun x => fail_meas (hm x.1) q x.2)
  refine ⟨ν,H,hc,?_⟩
  intro i a h h'
  by_contra he
  exact never H a (P i) (hr (i,a) ⟨h,h',he⟩)

end
end CapLinked101

#print axioms CapLinked101.links_meas
#print axioms CapLinked101.recur_meas
#print axioms CapLinked101.fail_meas
#print axioms CapLinked101.move_diff
#print axioms CapLinked101.thin_bunch
#print axioms CapLinked101.never
#print axioms CapLinked101.linked
