import CapTraceAtom101
import CapTriBound101
import CapResidueBridge101
namespace CapTraceField101
open Filter Classical
noncomputable section

open Cardinal CapScaleVal101 CapTraceForm101 CapTraceAtom101 CapVal101 CapBandPoly101
set_option maxHeartbeats 1200000
theorem field (K:IntermediateField RF AC) [FiniteDimensional RF K] : Nonempty (K→+*ℂ) := by
  apply CapResidueBridge101.embed
  apply (Algebra.IsAlgebraic.cardinalMk_le_max RF K).trans
  refine max_le ?_ (aleph0_le_mk ℂ)
  let f : RF → ℕ→ℂ × ℂ := fun x n=>(x.num.coeff n,x.denom.coeff n)
  have inj:Function.Injective f:= by
    intro x y eq
    have e:x.num=y.num:=Polynomial.ext (fun n=>congrArg Prod.fst (congrFun eq n))
    have h:x.denom=y.denom:=Polynomial.ext (fun n=>congrArg Prod.snd (congrFun eq n))
    exact x.num_div_denom.symm.trans (by rw [e,h,y.num_div_denom])
  apply (mk_le_of_injective inj).trans
  rw [mk_arrow,mk_prod,lift_id,lift_id,lift_id,mk_nat,mk_complex,continuum_mul_self,continuum_power_aleph0]

variable {K:Type} [Field K] {D d:ℕ} {f:Vec K→K}

open MvPolynomial in
theorem extend (h:Form d f) (φ:K→+*ℂ) (t:K) :
    ∃p:Poly,p.totalDegree≤d ∧ ∀x y:K,CapBandPoly101.ev p (φ x) (φ y)=φ (f (affine t x y)) := by
  induction h with
  | nil => exact ⟨0,by simp,by simp [CapBandPoly101.ev]⟩
  | c a => exact ⟨C (φ a),by simp,by simp [CapBandPoly101.ev]⟩
  | add _ _ i j =>
    obtain ⟨a,ha,ea⟩:=i
    obtain ⟨b,hb,eb⟩:=j
    refine ⟨a+b,(totalDegree_add _ _).trans (max_le ha hb),fun x y=>?_⟩
    simp only [CapBandPoly101.ev,map_add] at *
    rw [ea,eb]
  | mul i _ j =>
    obtain ⟨a,ha,ea⟩:=j
    let l:XYZ→Poly:=![X false-C (φ t)*X true,X true,1]
    have deg:(l i).totalDegree≤1:=by
      fin_cases i
      · exact (totalDegree_sub _ _).trans
          (max_le (by simp) ((totalDegree_mul _ _).trans (by simp)))
      · exact (totalDegree_X _).le
      exact totalDegree_one.le.trans (by decide)
    have eq (x y:K) : CapBandPoly101.ev (l i) (φ x) (φ y)=φ (affine t x y i):=by
      fin_cases i <;> simp [l,affine,CapBandPoly101.ev,atXY]
    refine ⟨l i*a,(totalDegree_mul _ _).trans ((Nat.add_le_add deg ha).trans (by omega)),fun x y=>?_⟩
    simp only [CapBandPoly101.ev,map_mul] at *
    rw [eq,ea]

theorem curve [Infinite K] (j:Eqn K XYZ plane D) (φ:K→+*ℂ) (t:K) :
    ∃p:Poly,p≠0 ∧ p.totalDegree≤D ∧
      ∀x y:K,val j (affine t x y)=0 → CapBandPoly101.ev p (φ x) (φ y)=0 := by
  obtain ⟨p,h,e⟩:=extend (form j) φ t
  refine ⟨p,?_,h.trans j.cap,fun x y he=>by rw [e,he,map_zero]⟩
  obtain ⟨x,y,hz⟩:=affine_live j t
  intro h0
  apply hz
  apply φ.injective
  rw [←e,h0,map_zero]
  exact map_zero _


end
end CapTraceField101
#print axioms CapTraceField101.field
#print axioms CapTraceField101.extend
#print axioms CapTraceField101.curve
