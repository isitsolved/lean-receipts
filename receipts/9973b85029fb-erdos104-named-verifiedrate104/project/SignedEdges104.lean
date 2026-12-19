import SignedG1104
import SignedGram104

/-! From actual directed records to a global defect bound. The signed
axis may exchange roles at each site; the centered cost is unchanged. -/
namespace Erdos104.Anchor.G1
open Finset A0 A1 Erdos104Valuation Erdos104.Poincare
open Erdos104C4.Link (Seats)
open scoped Classical
noncomputable section
variable {α E X Y Z:Type} {V:Finset α} {A:Finset E} {s:E→Finset α}
  {H:X→Y→Z→Prop} {l:Seats V A s H} {γ:ℝ}
  {P:α→ℂ × ℂ} {C:E→ℂ × ℂ} {k h:ℕ}
  (r:Roster l) (d:Frame V A s P C k h γ)

def lane (L:Finset d.Site) (c:d.Site→Bool) (u:d.Site→Frame.Name V) (z:α×α) :=
  ∑ t∈L,omitFee c t*(d.pair t z.1 z.2+d.flag u t z.1+d.flag u t z.2)

def debt (L:Finset d.Site) (c:d.Site→Bool) (u:d.Site→Frame.Name V) :=
  ∑ z∈Frame.pairSet V,lane d L c u z

variable (L:Finset d.Site) (c:d.Site→Bool) (u:d.Site→Frame.Name V)

theorem lane_pos (z:α×α) : 0≤lane d L c u z := by
  apply sum_nonneg
  intro t _
  exact mul_nonneg (pos _) (D3.edge_floor _ _ _ _ _)

theorem lane_rev (i j:α) : lane d L c u (i,j)=lane d L c u (j,i) := by
  apply sum_congr rfl
  intro t _
  simp only [Frame.pair,D3.edge]
  rw [@eq_comm _ (d.major t (.inl i)) (d.major t (.inl j)),
    @eq_comm _ (d.minorLabel t (.inl i)) (d.minorLabel t (.inl j))]
  ring

theorem record_lane (e:A) :
    lane d L c u (r.p e,r.q e)+lane d L c u (r.p e,r.u e)+lane d L c u (r.q e,r.u e) =
      3*∑t∈L,omitFee c t*D3.J (r.primary d t) (r.secondary d t) (u t) e := by
  unfold lane
  rw [←sum_add_distrib,←sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro t _
  simp only [D3.J,D3.T,D3.I,Roster.primary,Roster.secondary,Roster.useName,
    Frame.pair,Frame.flag]
  ring

variable [DecidableEq α] (D:Design A s V γ)
include D

theorem directed_lane :
    ∑ z∈directed A s,lane d L c u z = 6*∑t∈L,omitFee c t*r.billJ d u t := by
  obtain ⟨e,he⟩:=D.links
  let idx:E→A:=fun v=>if h:v∈A then ⟨v,h⟩ else ⟨e,he⟩
  have out (a:E) (ha:a∈A) : idx a=⟨a,ha⟩ := dif_pos ha
  have vert (a:E) (ha:a∈A) :
      s a = {(r.p ∘ idx) a,(r.q ∘ idx) a,(r.u ∘ idx) a} := by
    ext v
    simp only [Function.comp_apply,out a ha,mem_insert,mem_singleton]
    exact r.support ⟨a,ha⟩ v
  rw [sum_triangle D.unique _ _ _ vert (fun a _=>r.apart (idx a) (idx a))
      _ (lane_rev d L c u),←sum_coe_sort A]
  let F:=fun (a:A) t=>omitFee c t * D3.J (r.primary d t) (r.secondary d t) (u t) a
  calc
    _ = 2*∑a:A,3*∑t∈L,F a t := by
      congr 1
      apply sum_congr rfl
      intro a _
      simp only [Function.comp_apply,out _ a.property]
      exact record_lane r d L c u a
    _ = _ := by
      rw [←mul_sum,sum_comm]
      unfold F Roster.billJ
      simp only [←mul_sum]
      ring

omit D [DecidableEq α] in
theorem total_pair {i j:α} (z:∑t∈L,d.pair t i j=0) :
    (∑t∈L,keep c t*d.pair t i j)+(∑t∈L,omitFee c t*d.pair t i j)=0 := by
  rw [←sum_add_distrib,←z]
  apply sum_congr rfl
  intro t _
  rw [←add_mul,splitFee,one_mul]

omit D [DecidableEq α] in
theorem gram_label (t:d.Site) (i j:α) :
    (if d.major t (.inl i)=d.major t (.inl j) then (1:ℝ) else 0)+
    (if d.minorLabel t (.inl i)=d.minorLabel t (.inl j) then (1:ℝ) else 0)-1 =
    d.pair t i j := by
  unfold Frame.pair D3.edge D3.bit
  split_ifs <;> rfl

variable {d} {T:Finset (Spot d.K)} {lo hi:Spot d.K→ℤ}
theorem gram (w:Frame.Window d T lo hi) (small:γ≤1)
    (cut:d.Site→Bool) (key:d.Site→Frame.Name V) (n:ℕ) :
    let L:=cells T lo hi
    let R:=2*∑t∈L,keep cut t
    let C₀:=max (1/γ) (16/γ^2)
    let δ:=(V.card:ℝ)^2*R/Real.sqrt ((n:ℝ)+1)
    debt d L cut key ≤ C₀*(6*(∑t∈L,omitFee cut t*r.billJ d key t)+
      (V.card:ℝ)*(2*(n:ℝ)+3)^n*R+2*δ)+δ := by
  let L:=cells T lo hi
  let A₁:=fun (t:L) (i:α)=>d.major t (.inl i)
  let A₂:=fun (t:L) (i:α)=>d.minorLabel t (.inl i)
  let I:=fun (t:L) (i:α)=>d.flag key t i
  let U:=fun t:L=>keep cut t
  let R:=fun t:L=>omitFee cut t
  have match_ (t:L) (i j:α) :
      matchScore A₁ A₂ t i j=d.pair t i j := gram_label d t i j
  have same (z:α×α) : omission R A₁ A₂ I z=lane d L cut key z := by
    unfold omission lane
    rw [←sum_coe_sort L]
    exact sum_congr rfl (fun t _=>by rw [match_])
  have v:1<(V.card:ℝ):=D.large.trans_le (by
    simpa using mul_le_mul_of_nonneg_right small (Nat.cast_nonneg (α:=ℝ) V.card))
  have N:2≤V.card:=by
    have h:1<V.card:=by exact_mod_cast v
    omega
  have h:=layer_gram_cut N D.pos D.ground D.cut n U R A₁ A₂ I
    (fun _=>pos _) (fun _=>pos _) (fun _ _=>pos _)
    (fun i hi j hj y=>by
      simp only [match_]
      have z:=total_pair d L cut (w.zero hi hj y)
      rw [←sum_coe_sort L,←sum_coe_sort L] at z
      exact z)
    (fun i _ j _ _=>by rw [same];exact lane_pos d L cut key _)
  have W : ∑t,U t=∑t∈L,keep cut t := sum_coe_sort L (keep cut)
  dsimp only at h
  simp only [same,W,directed_lane r d L cut key D] at h
  have hp : Frame.pairSet V = (V ×ˢ V).filter (fun x => x.1 ≠ x.2) := by
    ext a
    simp [Frame.pairSet]
  dsimp only [debt]
  rw [hp]
  exact h

end
end Erdos104.Anchor.G1
#print axioms Erdos104.Anchor.G1.gram