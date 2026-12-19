import D2Column104

/-! A uniform budget for all integer cells reached by a trial slope at
a retained layer. No single global bound on the height of a place,
or on the slopes later used by a countable list, is needed. -/
namespace Erdos104C4.Bridge
open Erdos104.OrderDet Erdos104.A1 Erdos104.Anchor CapScaleVal101
open Link Finset UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4
open UnitCircleNetwork.T4.QE
noncomputable section
open scoped Classical

variable {α E X Y Z I : Type} [Fintype X] [Fintype Y] [Fintype Z]
    {H : X → Y → Z → Prop} {V : Finset α} {A : Finset E} {s : E → Finset α}
    {U : α → ℂ × ℂ} {O : E → ℂ × ℂ} {γ c : ℝ} {l : Seats V A s H}
    {sl : RealSlice ℂ} {τ : ℕ → ℕ} {M : Finset ℕ} {g p : ℕ}


open Erdos104 Erdos104.Sampling Erdos104.Sampling.Sweep Erdos104Valuation
open Erdos104.Anchor.Roster


namespace Dial

variable (b : Panel sl U O l γ τ M g p) {S : Finset (Spot b.base.K)}
    {lo hi : Spot b.base.K→ℤ}
    {δ ε η B : ℝ}

theorem offset_floor (right:Bool) (u:ℝ) :
    |offset (idx right ⌊u⌋)| ≤ |u|+1/2 := by
  have a := Int.floor_le u
  have z := Int.lt_floor_add_one u
  cases right <;> simp only [idx,offset,Bool.false_eq_true,if_false,if_true,
    Int.cast_sub,Int.cast_neg,Int.cast_one] <;>
    rw [abs_le] <;> constructor <;> linarith only [a,z,le_abs_self u,neg_le_abs u]

section
variable {F P : Type} [Field F] {v:P→LocalOrder F} {z:F}

theorem offset_bound {h q:ℝ} (right:Bool) (hp:0<h) (p:P) (nz:z≠0)
    (s:(v p).inside (2*(1*h)) z) :
    |offset (idx right ⌊q*h⌋)| ≤ (|q|+1)*max ((v p).ord z:ℝ) 0/2 := by
  have n : 2*(1*h) < ((v p).ord z:ℝ) := s.resolve_left nz
  have u : 0 < (v p).ord z := by
    exact_mod_cast lt_trans (by positivity : (0:ℝ)<2*(1*h)) n
  have a : (1:ℝ) ≤ ((v p).ord z:ℝ) :=
    by exact_mod_cast (show 1 ≤ (v p).ord z by omega)
  apply (offset_floor right _).trans
  rw [abs_mul,abs_of_pos hp,max_eq_left (by linarith only [a])]
  linarith only [a,mul_le_mul_of_nonneg_left n.le (abs_nonneg q)]

theorem strip_mass {S:Finset P} {q:ℝ} (right:Bool) (nz:z≠0)
    (L:Finset (Site P)) (u:Site P→ℝ)
    (ok:∀i∈L,i.1∈S ∧ 0<u i ∧ i.2=idx right ⌊q*u i⌋) :
    (∑ i∈L,slab v z 1 i.1 (u i)) ≤ 2*(|q|+1)*positive S v z := by
  let R := fun p=> (|q|+1)*max ((v p).ord z:ℝ) 0/2
  let j := fun (i:Site P) p=> if i.1=p ∧ |offset i.2|≤R p then (1:ℝ)/4 else 0
  have a (i) (hi:i∈L) : slab v z 1 i.1 (u i) ≤ 4*∑ p∈S,j i p := by
    obtain ⟨m,t,e⟩ := ok i hi
    have nn (p) : 0 ≤ j i p := by unfold j;split <;> norm_num
    have b := single_le_sum (f:=j i) (fun p _=>nn p) m
    unfold slab
    split
    · rename_i h
      have g : |offset i.2| ≤ R i.1 := by
        rw [e]
        exact offset_bound right t _ nz h
      have k : j i i.1=1/4 := if_pos ⟨rfl,g⟩
      linarith only [b,k]
    exact mul_nonneg (by norm_num) (sum_nonneg fun p _=>nn p)
  apply (sum_le_sum a).trans
  rw [←mul_sum,sum_comm]
  have e : (∑p∈S,∑i∈L,j i p) ≤ ∑ p∈S,R p := by
    apply sum_le_sum
    intro p _
    refine le_trans (le_of_eq ?_) (discrete_width L p (R p) (by unfold R; positivity))
    unfold mass
    apply sum_congr rfl
    intro i _
    unfold j
    split_ifs <;> rfl
  apply (mul_le_mul_of_nonneg_left e (by norm_num : (0:ℝ)≤4)).trans_eq
  unfold R positive
  rw [←sum_div,←mul_sum]
  ring

end

def guardWidth (γ β q:ℝ) := 8*(|q|+1)*base γ/β

theorem guard_pos {β:ℝ} (pos:0<β) (q:ℝ) : 0<guardWidth γ β q := by
  have := base_pos γ
  unfold guardWidth
  positivity

def reachable (S:Finset (Spot b.base.K)) (right:Bool) (q β:ℝ) (i:b.base.Site) :=
  i.1∈S ∧ ∃h, 0<h ∧ β≤density b i.1 h ∧ i.2=idx right ⌊q*h⌋

set_option maxHeartbeats 1200000 in
theorem guard_bound (sep:Separate l) (inc:book b ⊆ S)
    {β:ℝ} (pos:0<β) (q:ℝ) (right:Bool) (L:Finset b.base.Site)
    (ok:∀i∈L, reachable b S right q β i) :
    (L.card:ℝ) ≤ guardWidth γ β q*b.base.S := by
  have chooseH : ∀ i:b.base.Site, ∃h, i∈L → i.1∈S ∧ 0<h ∧
      β≤density b i.1 h ∧ i.2=idx right ⌊q*h⌋ := by
    intro i
    by_cases e : i∈L
    · obtain ⟨a,h,u,v,z⟩ := ok i e
      exact ⟨h,fun _=>⟨a,u,v,z⟩⟩
    exact ⟨0,fun c=>(e c).elim⟩
  choose u a using chooseH
  have individual (t) (ht:t∈actual H) :
      (∑ i∈L,slab (meters b.base.K) (discAt b t-4) 1 i.1 (u i)) ≤
        2*(|q|+1)*(4*budget b.base) := by
    obtain ⟨n,k,e,w⟩ := book_values sep inc t ht
    apply (strip_mass (q:=q) (v:=meters b.base.K) (S:=S) right k L u
      (fun i hi=>⟨(a i hi).1,(a i hi).2.1,(a i hi).2.2.2⟩)).trans
    rw [translate (Link.complete b.base.K S) n k e w]
    exact mul_le_mul_of_nonneg_left (disc_charge sep inc t ht) (by positivity)
  rw [guardWidth,div_mul_eq_mul_div,le_div_iff₀ pos]
  calc
    _ = ∑ _∈L,β := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ i∈L,density b i.1 (u i) := sum_le_sum fun i hi=>(a i hi).2.2.1
    _ ≤ 2*(|q|+1)*(4*budget b.base) := by
      simp only [density_eq,rate]
      rw [←sum_div,sum_comm]
      by_cases e : (actual H).Nonempty
      · have n : 0<((actual H).card:ℝ) := by exact_mod_cast card_pos.mpr e
        rw [div_le_iff₀ n]
        exact (sum_le_sum individual).trans_eq (by rw [sum_const,nsmul_eq_mul,mul_comm])
      have h := (Erdos104C4.Bridge.ok b.base).le
      rw [not_nonempty_iff_eq_empty.mp e,sum_empty,zero_div]
      exact mul_nonneg (by positivity) (mul_nonneg (by norm_num) h)
    _ = _ := by unfold budget;ring

theorem guard (sep:Separate l) (inc:book b ⊆ S)
    {β:ℝ} (pos:0<β) (q:ℝ) (right:Bool) :
    ∃ L:Finset b.base.Site, (L.card:ℝ) ≤ guardWidth γ β q*b.base.S ∧
      ∀ x∈S,∀ h:ℝ, 0<h → β≤density b x h → site b right x (q*h)∈L := by
  let W : Set b.base.Site := {i|reachable b S right q β i}
  have u (T:Finset b.base.Site) (a:↑T⊆W) :=
    guard_bound b sep inc pos q right T (fun i hi=>a hi)
  have f : W.Finite := by
    by_contra inf
    obtain ⟨n,v⟩:=exists_nat_gt (guardWidth γ β q*b.base.S)
    obtain ⟨T,t,k⟩:=Set.Infinite.exists_subset_card_eq inf n
    exact v.not_ge (by rw [←k]; exact u T t)
  refine ⟨f.toFinset,u _ (by simp),?_⟩
  intro x hx h ph use
  exact f.mem_toFinset.mpr ⟨hx,h,ph,use,rfl⟩

end Dial
end
end Erdos104C4.Bridge

#print axioms Erdos104C4.Bridge.Dial.guard
