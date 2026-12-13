import SignedProbe104
import CenteredLayers104

/-! Add a zero-test atom instead of dividing by the number of tests.
This keeps the operator norm and tolerance fixed even for the empty set. -/
namespace Erdos104.Anchor.G2
open UnitCircleNetwork UnitCircleNetwork.Spectral UnitCircleNetwork.T4.QE
open Erdos104Valuation Erdos104Greedy Finset
open scoped Classical
noncomputable section
variable {X Y Z J:Type} [Fintype J] {q:ℝ}

private def pad (f:J→X→ℝ) : Option J→X→ℝ
  | none => fun _=>0
  | some i => f i

private def weight (J:Type) [Fintype J] (q:ℝ) : Option J→ℝ
  | none => 1-(Fintype.card J:ℝ)*q
  | some _ => q

private theorem one (J:Type) [Fintype J] (q:ℝ) :
    (Form.count (univ:Finset (Option J)).toList).v (weight J q)=1 := by
  rw [Cluster.eval_count univ.nodup_toList,toList_toFinset,Fintype.sum_option]
  simp only [weight,sum_const,card_univ,nsmul_eq_mul]
  ring

private theorem unpad (p:∀i,0≤weight J q i) (u:Option J→ℝ) (h:u none=0) :
    ((Form.count (univ:Finset (Option J)).toList).weight _ p).v u =
      ∑j:J,q*u (some j) := by
  change (Form.count (univ:Finset (Option J)).toList).v (fun i=>weight J q i*u i)=_
  rw [Cluster.eval_count univ.nodup_toList,toList_toFinset,Fintype.sum_option]
  simp only [weight,h,mul_zero,zero_add]

omit [Fintype J] in
private theorem cap {f:J→X→ℝ} (h:∀i x,(f i x)^2≤1) : ∀i x,(pad f i x)^2≤1 := by
  rintro (_|i) x
  · norm_num [pad]
  exact h _ _

def sample (V:Finset X) (P:Finset Y) (Q:Finset Z) (H:X→Y→Z→Prop)
    (f:J→X→ℝ) (g:J→Y→ℝ) (h:J→Z→ℝ) (j:J) :=
  ∑e∈Cluster.entries V P Q H,f j e.1*g j e.2.1*h j e.2.2

theorem samples {F:Type} [Lean.Grind.Field F] [Lean.Grind.IsCharP F 0]
    {S:Chords.RealSlice F} (closed:Chords.T3Fiber.Closed F) (big:Large F)
    (nonreal:∃z,¬Grid.Real S z)
    {b R τ:ℝ} (hR:0≤R) (hb:1<b) (ht:0<τ)
    (gap:1*(2*τ+τ/b)<(Cluster.threshold b)^2) :
    ∃ N:ℕ, ∀ {X Y Z I J α β:Type} [Fintype I] [Fintype J] [Fintype β] [DecidableEq β]
      {H:X→Y→Z→Prop} {T:Chords.Realization F H}
      (W:Finset α), Table T S W.card → N≤W.card →
      ∀ (L:Finset X) (P:Finset Y) (Q:Finset Z) (x:X→α), (∀i∈L,x i∈W) →
      Set.InjOn x (L:Set X) →
      ∀ (w:I→ℝ) (a c:I→α→β) (lengths:α→ℝ),
      (∀i∈W,‖feature w a c i‖^2≤R) →
      (∀i∈W,∀j∈W,i≠j→0≤defect (feature w a c) lengths i j) →
      (∑i∈W,∑j∈W,|defect (feature w a c) lengths i j|)≤τ*(W.card:ℝ)^2/b →
      ∀ (q:ℝ), 0≤q → (Fintype.card J:ℝ)*q≤1 →
      ∀ (z:J→I), Function.Injective z → (∀j,w (z j)=q) →
      ∀ (y:J→β) (g:J→Y→ℝ) (h:J→Z→ℝ),
      (∀j i,(g j i)^2≤1) → (∀j i,(h j i)^2≤1) →
      (∑j:J,q*|sample L P Q H (fun t i=>probe W (a (z t)) (y t) (x i)) g h j|) ≤
        3*(W.card:ℝ)^2/b := by
  obtain ⟨N,pay⟩:=Cluster.centered_layers closed big nonreal hR (show (0:ℝ)≤1 by norm_num) hb ht gap
  refine ⟨N,?_⟩
  intro X Y Z I J α β _ _ _ _ H T W table n L P Q x m v w a c lengths hv off fee
    q pq amount z inj ticks y g h hg hh
  let f:=fun (t:J) i=>probe W (a (z t)) (y t) (x i)
  have hf:∀j i,(f j i)^2≤1:=fun _ _=>probe_cap _ _ _ _
  have pos:∀i,0≤weight J q i:=by
    rintro (_|i)
    · exact sub_nonneg.mpr amount
    exact pq
  have res:=pay W table n L P Q x m v (feature w a c) lengths hv off fee
    (univ:Finset (Option J)).toList (weight J q) pos (one J q)
    (pad f) (pad g) (pad h) (cap hf) (cap hg) (cap hh) (by
      intro A _
      rw [unpad pos _ (by simp [pad]),one_mul]
      exact project W w a c inj y pq ticks x A)
  rw [unpad pos _ (by simp [pad])] at res
  exact res

end
end Erdos104.Anchor.G2
#print axioms Erdos104.Anchor.G2.samples