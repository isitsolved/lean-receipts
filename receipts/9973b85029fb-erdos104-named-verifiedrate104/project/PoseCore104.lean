import Anchor104

/-! Affine transport after the final choice of origin and unit jump.
The input plane tests can depend on the realization; precomposition preserves
the exact degree separately for each test. -/

namespace Erdos104.Anchor
open A0 A2 Finset UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4
open scoped Classical
noncomputable section

variable {a:ℂ} {b:Pt ℂ} {d p:ℕ} {ε:ℝ}

theorem pose_surj (ha:a≠0) (b:Pt ℂ) : Function.Surjective (pose a b) := by
  intro q
  refine ⟨((q.1-b.1)*a,(q.2-b.2)/a),?_⟩
  apply Prod.ext
  · exact (congrArg (· + b.1) (mul_div_cancel_right₀ (q.1 - b.1) ha)).trans (sub_add_cancel _ _)
  · exact (congrArg (· + b.2) (div_mul_cancel₀ (q.2 - b.2) ha)).trans (sub_add_cancel _ _)

theorem pose_dist (ha:a≠0) (b u v:Pt ℂ) :
    dist2 (pose a b u) (pose a b v) = dist2 u v := by
  simp only [pose,dist2,add_sub_add_right_eq_sub]
  rw [←sub_mul,←sub_div]
  field_simp

theorem pose_plane (a:ℂ) (b:Pt ℂ) {f:Pt ℂ→ℂ} (test:Plane d f) :
    Plane d (fun z=>f (pose a b z)) := by
  induction test with
  | const x => exact .const _
  | x =>
    change Plane 1 (fun z:Pt ℂ=> z.1/a+b.1)
    simp only [div_eq_mul_inv]
    exact (Plane.x.mul (Plane.const a⁻¹)).add (Plane.const b.1).step
  | y =>
    change Plane 1 (fun z:Pt ℂ=> z.2*a+b.2)
    exact (Plane.y.mul (Plane.const a)).add (Plane.const b.2).step
  | add _ _ f g => exact f.add g
  | mul _ _ f g => exact f.mul g
  | step _ f => exact f.step

variable {α E T : Type} {V:Finset α} {A:Finset E} {s:E→Finset α}
    {X:α→Pt ℂ} {Y:E→Pt ℂ} {k h:ℕ} {γ:ℝ}

def Scarce (V:Finset α) (X:α→Pt ℂ) (role:α→Prop) (d:ℕ) (ε:ℝ) :=
  ∀f:Pt ℂ→ℂ,Plane d f → (∃z,f z≠0) →
    ((V.filter fun i=>role i ∧ f (X i)=0).card:ℝ) ≤ ε*V.card

variable {role:α→Prop}

theorem Frame.pairs (q:Frame V A s X Y k h γ)
    {i j:α} (hi:i∈V) (hj:j∈V) :
    dist2 (mapVec q.v (q.p i)) (mapVec q.v (q.p j)) = A0.chord (X i) (X j) := by
  obtain ⟨a,b,ha,m,_⟩:=q.match_.move
  rw [m i hi,m j hj]
  exact pose_dist ha _ _ _

theorem Frame.push (q:Frame V A s X Y k h γ)
    (r:Scarce V X role d ε) :
    Scarce V (mapVec q.v ∘ q.p) role d ε := by
  intro f test nz
  obtain ⟨a,b,ha,m,_⟩:=q.match_.move
  obtain ⟨z,w⟩:=nz
  obtain ⟨u,hu⟩:=pose_surj ha b z
  have t:=r _ (pose_plane a b test) ⟨u,by rw [hu]; exact w⟩
  have e : (V.filter fun i=>role i ∧ f ((mapVec q.v ∘ q.p) i)=0) =
      V.filter (fun i=>role i ∧ f (pose a b (X i))=0) := by
    apply filter_congr
    intro i hi
    rw [Function.comp_apply,m _ hi]
  rw [e]
  exact t

theorem Scarce.pull (r:Scarce V X role d ε)
    {u:T→α} (ij:Function.Injective u) (loc:∀t,u t∈V) (here:∀t,role (u t))
    {z:T→Pt ℂ} (same:∀t,X (u t)=z t) (cost:(p:ℝ)*ε≤1)
    (U:Finset T) {f:Pt ℂ→ℂ} (test:Plane d f) (nz:∃v,f v≠0) :
    p*(U.filter fun t=>f (z t)=0).card ≤ V.card := by
  have t: (U.filter fun t=>f (z t)=0).card ≤
      (V.filter fun i=>role i ∧ f (X i)=0).card := by
    refine card_le_card_of_injOn u ?_ ij.injOn
    intro i hi
    have h : f (z i)=0 := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨loc i,here i,by rw [same];exact h⟩
  have v : ((U.filter fun i=>f (z i)=0).card:ℝ) ≤ ε*V.card :=
    (Nat.cast_le.mpr t).trans (r f test nz)
  have w : (p:ℝ)*(U.filter fun i=>f (z i)=0).card ≤ (V.card:ℝ) := by
    calc
      _ ≤ p*(ε*V.card) := mul_le_mul_of_nonneg_left v (Nat.cast_nonneg _)
      _ = p*ε*V.card := (mul_assoc _ _ _).symm
      _ ≤ _ := mul_le_of_le_one_left (Nat.cast_nonneg _) cost
  exact_mod_cast w

end
end Erdos104.Anchor
#print axioms Erdos104.Anchor.Frame.pairs
#print axioms Erdos104.Anchor.Frame.push
#print axioms Erdos104.Anchor.Scarce.pull
