import CapFrameTape101
import CapFramePlace101

namespace CapRankTape101
open MeasureTheory Filter Topology CapBits101 CapSquare101
open scoped ENNReal
noncomputable section


open CapRef101 CapCanvas101 CapCluster101 CapLift101 CapSeedField101
  CapGermAlg101 CapChart101 CapWord101 CapVal101 CapCoordinates101
  CapTape101 CapCircuit101 CapGlobalGauge101 CapGaugedRows101 CapChosen101
  CapLinearTape101 CapFieldList101 CapFrameTape101 CapLattice101 Matrix Classical

variable {V I : Type} {F : Series V I ℝ} {ν : Code} {L M : Ref → Prop}
  {q r d b : ℕ} {k : IntermediateField ℚ G}


def columns (w : Fin r → Fin r → k) : Matrix (Fin r) (Fin r) k :=
  Matrix.of fun i j => w j i

theorem column_sum (w : Fin r → Fin r → k) (x : Fin r → k) :
    columns w *ᵥ x=∑ i,x i • w i := by
  funext i
  simp only [columns,mulVec,dotProduct,Matrix.of_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

theorem align {η : G} {w : Fin r → Fin r → k} {v : Fin r → XYZ → G}
    {f : (Fin r → k) →ₗ[k] (XYZ → G)} (h : ∀ i,η • v i=f (w i)) (x : Fin r → k) :
    η • (∑ i,x i • v i)=f (columns w *ᵥ x) := by
  rw [column_sum,map_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,←h]
  exact smul_comm _ _ _

theorem invertible {η : G} {w : Fin r → Fin r → k} {v : Fin r → XYZ → G}
    {f : (Fin r → k) →ₗ[k] (XYZ → G)} (h : ∀ i,η • v i=f (w i)) (hn : η≠0)
    (hf : ∀ x : Fin r → k,(∑ i,x i • v i)=0 → x=0) :
    (columns w).det ≠ 0 := by
  intro he
  obtain ⟨x,hx,hr⟩ := exists_mulVec_eq_zero_iff.mpr he
  apply hx
  apply hf
  apply smul_right_injective _ hn
  change η • _=η • (0 : XYZ → G)
  rw [align h x,hr,map_zero,smul_zero]

theorem compare_map {α : Type} {η : G} {w : Fin r → Fin r → k} {v : Fin r → XYZ → G}
    {f : (Fin r → k) →ₗ[k] (XYZ → G)} (h : ∀ i,η • v i=f (w i)) (hn : η≠0)
    (hf : ∀ x : Fin r → k,(∑ i,x i • v i)=0 → x=0) (hi : Function.Injective f)
    {A : Finset α} {X : α → Fin r → k} {Y : Ref → Fin r → k} {e : α → Ref}
    (hc : ∀ a∈A,∃ z : k,z≠0 ∧ η • (∑ i,X a i • v i)=f (z • Y (e a))) :
    FiniteMap X Y e (columns w) A := by
  refine ⟨invertible h hn hf,?_⟩
  intro a ha
  obtain ⟨z,hz,hh⟩ := hc a ha
  rw [align h (X a)] at hh
  exact ⟨z⁻¹,inv_ne_zero hz,by rw [hi hh,inv_smul_smul₀ hz]⟩

variable {N O : Ref → Prop} {a e : Ref} {s : Site} {u : Address}

theorem goes_move (hν : Limit ν) (hm : ∀ p,O p → M (moveRef s p))
    (h : Goes (shift s ν) O a e u) :
    Goes ν M (centerMap ν s a) (centerMap ν s e) (send s u) :=
  ⟨hm _ h.1,⟨(center_spec hν (role_own (hν.shifted s) h.2.1.2.1).1).2,
      center_here hν h.2.1.2⟩,center_path hν hm h.2.2⟩

variable (T : Model F (observer F) ν L M) (H : Paths ν L M)

theorem matrix {α : Type} (S : Sample ν L M d q b) (h : Loops T)
    (B : CapFieldList101.Table T H r) (he : ID L e) {A : Finset α}
    {X : α → Fin r → coeff T} {E : α → Ref} {w : Fin r → Address}
    (hw : ∀ i,∃ a,Goes ν M a e (w i))
    (hf : @Free r ν (coeff T) (number T) w)
    (hx : ∀ a∈A,∃ u,Goes ν M (E a) e u ∧
      @Represents r (coeff T) (number T) ν (X a) w u) :
    ∃ R,FiniteMap X B.frame.X E R A := by
  let _ := number T
  choose z hz using hw
  have η : (scale T H e:G)≠0 := fun h =>
    nonzero T S.core (H.path e he) (Subtype.ext h)
  have h₁ := (free_iff T S.core (coeff T) (fun i => (hz i).valid)).mp hf
  have h₂ (i : Fin r) : ∃ y : Fin r → coeff T,
      (scale T H e:G) • over T (w i)=B.basis.lin y := by
    obtain ⟨x,_,he'⟩ := compare_address H S h B ((hz i).id S.core)
      he ((hz i).located S.core) (hz i).2.2
    exact ⟨_,he'⟩
  choose y hy using h₂
  refine ⟨columns y,compare_map hy η h₁ B.basis.faithful ?_⟩
  intro a ha
  obtain ⟨u,hu,hr⟩ := hx a ha
  have h₃ := (represents_iff T S.core _ (fun i => (hz i).valid) hu.valid).mp hr
  rw [h₃]
  exact compare_address H S h B (hu.id S.core) he (hu.located S.core) hu.2.2

theorem shifted_matrix {α : Type} (S : Sample ν L M d q b) (h : Loops T)
    (B : CapFieldList101.Table T H r) (he : ID L (centerMap ν s e))
    (hm : ∀ p,O p → M (moveRef s p))
    {A : Finset α} {X : α → Fin r → coeff T} {E : α → Ref} {w : Fin r → Address}
    (hw : ∀ i,∃ a,Goes (shift s ν) O a e (w i))
    (hf : @Free r (shift s ν) (coeff T) (number T) w)
    (hx : ∀ a∈A,∃ u,Goes (shift s ν) O (E a) e u ∧
      @Represents r (coeff T) (number T) (shift s ν) (X a) w u) :
    ∃ R,FiniteMap X B.frame.X (centerMap ν s ∘ E) R A := by
  let _ := number T
  refine matrix T H S h B he ?_ (free_move S.core.lim.coherent s hf) ?_
  · intro i
    obtain ⟨a,ha⟩ := hw i
    exact ⟨_,goes_move S.core.lim hm ha⟩
  intro a ha
  obtain ⟨u,hu,hr⟩ := hx a ha
  exact ⟨_,goes_move S.core.lim hm hu,represents_move S.core.lim.coherent s hr⟩

end
end CapRankTape101

#print axioms CapRankTape101.align
#print axioms CapRankTape101.invertible
#print axioms CapRankTape101.compare_map
#print axioms CapRankTape101.goes_move
#print axioms CapRankTape101.matrix
#print axioms CapRankTape101.shifted_matrix
