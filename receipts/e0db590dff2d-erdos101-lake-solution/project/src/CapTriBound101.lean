import CapTriReplace101
import CapCompleteIX101
import CapGermField101
namespace CapTriBound101
open Filter Classical
noncomputable section

open CapScaleVal101 CapVal101 CapAD101 CapAuxLink101 CapAuxScale101 CapAuxSpec101
  CapAuxWindow101 CapAuxX101 CapBits101 CapChart101 CapTriWindow101 CapTriReplace101
set_option maxHeartbeats 1800000
variable {K:IntermediateField RF AC} [FiniteDimensional RF K] {S:Finset K}
    {B C M J n:ℕ} {W:Window K} {s:List ℕ} {U:Ref→ℕ→K} {π:Bool→ℕ→K}

theorem trial (can:Canon W) (hs:s.length≤B)
    (eq:∀i∈W.ids,∀j,A W i j=projectRows s π (U i) j)
    (h₀:0∈S) (h₁:1∈S)
    (hu:∀i∈W.ids,∀k∈s,U i k∈S ∧ sizeH (ffDiv K) (U i k)≤M)
    (hr:∀e∈W.marks,W.ratio e∈S ∧ sizeH (ffDiv K) (W.ratio e)≤M)
    (T:Result K C M S (pack B s π) (B+5)) :
    ∃x y:Ref→T.L,Trial W T x y (B+1) := by
  let f (i:Ref) := projectRows s (repl B s T.w) (fun k=>IntermediateField.inclusion T.ext (U i k))
  have link (i:Ref) (hi:i∈W.ids) (j:Bool) : Linked T (B+1) (A W i j) (f i j) := by
    rw [eq i hi]
    exact proj T hs h₀ (hu _ hi) _
  refine ⟨fun i=>f i false,fun i=>f i true,can,?_,?_,le_rfl,?_,?_,?_⟩
  · simpa using (scalar T h₀ (by simp)).up (show 0≤B+1 by omega)
  · simpa using (scalar T h₁ (by simp)).up (show 0≤B+1 by omega)
  · intro i hi hn
    simpa [A,hn] using link i hi false
  · intro i hi hn
    simpa [A,hn] using link i hi true
  · exact fun e he=>(scalar T (hr _ he).1 (hr _ he).2).up (Nat.zero_le _)

theorem finite_data (can:Canon W) (hs:s.length≤B)
    (eq:∀i∈W.ids,∀j,A W i j=projectRows s π (U i) j)
    (hu:∀i∈W.ids,∀k,sizeH (ffDiv K) (U i k)≤M)
    (hr:∀e∈W.marks,sizeH (ffDiv K) (W.ratio e)≤M)
    (repl:∀S:Finset K,∀u:Params B→K,(∀x∈S,sizeH (ffDiv K) x≤M) →
      Nonempty (Result K C M S u (B+5))) :
    ∃L:IntermediateField RF AC,∃ _f:FiniteDimensional RF L,∃Z:Window L,∃H c:ℕ,
      Z.marks=W.marks ∧ Z.ids.length≤W.ids.length ∧ 0<c ∧
      fac K * total Z=c*total W ∧ Low Z H ∧ fac K*H≤c*rate C M (B+3) := by
  let S₁ := (W.ids.toFinset ×ˢ s.toFinset).image (fun p=>U p.1 p.2)
  let S₂ := W.marks.toFinset.image W.ratio
  let S := insert (0:K) (insert (1:K) (S₁∪S₂))
  have low (x:K) (hx:x∈S) : sizeH (ffDiv K) x≤M := by
    simp only [S,S₁,S₂,Finset.mem_insert,Finset.mem_union,Finset.mem_image] at hx
    rcases hx with rfl|rfl|⟨⟨i,k⟩,h,rfl⟩|⟨e,h,rfl⟩
    · simp
    · simp
    · exact hu i (List.mem_toFinset.mp (Finset.mem_product.mp h).1) k
    · exact hr e (List.mem_toFinset.mp h)
  have row (i) (hi:i∈W.ids) (k) (hk:k∈s) : U i k∈S ∧ sizeH (ffDiv K) (U i k)≤M := by
    refine ⟨?_,hu _ hi _⟩
    have h:U i k∈S₁ := Finset.mem_image.mpr ⟨(i,k),by simp [hi,hk],rfl⟩
    simp [S,h]
  have ratio (e) (he:e∈W.marks) : W.ratio e∈S ∧ sizeH (ffDiv K) (W.ratio e)≤M := by
    exact ⟨by simp [S,show W.ratio e∈S₂ from Finset.mem_image_of_mem _ (List.mem_toFinset.mpr he)],
      hr _ he⟩
  obtain ⟨T⟩ := repl S (pack B s π) low
  obtain ⟨x,y,h⟩ := trial can hs eq (by simp [S]) (by simp [S]) row ratio T
  obtain ⟨Z,H,he,hi,hm,hl,ht⟩ := h.low
  exact ⟨_,T.finite,Z,H,T.c,he,hi,T.pos,hm,hl,ht⟩

theorem gained {f t c H a m x j C b:ℕ} (fp:0<f) (eq:f*t=c*a)
    (h:f*H≤c*rate C m b) (hm:x*m≤j*a) : H*x ≤ (rate C 1 b*j)*t := by
  apply Nat.le_of_mul_le_mul_left _ fp
  calc
   f*(H*x) = (f*H)*x := by ring
   _ ≤ (c*rate C m b)*x := Nat.mul_le_mul_right _ h
   _ = (c*rate C 1 b)*(x*m) := by unfold rate;ring
   _ ≤ (c*rate C 1 b)*(j*a) := Nat.mul_le_mul_left _ hm
   _ = (rate C 1 b*j)*(f*t) := by rw [eq];ring
   _ = _ := by ring

theorem low_windows (K:IntermediateField RF AC) [FiniteDimensional RF K] (J:ℕ) (hJ:0<J) :
    ∃D N:ℕ, ∀W:Window K, W.ids.length^2 ≤ J*W.marks.length → N≤W.marks.length →
    ∃L:IntermediateField RF AC, ∃_f:FiniteDimensional RF L,∃Z:Window L,∃H:ℕ,
    W.marks.length ≤2*Z.marks.length ∧ 0<Z.marks.length ∧
    Z.ids.length^2 ≤ 2*J*Z.marks.length ∧ Low Z H ∧ H*Z.marks.length ≤ D*total Z := by
  obtain ⟨B,j,N,run⟩:=compressed K J hJ
  obtain ⟨C,repl⟩ := CapAuxSpec101.specialize K (Params B) (B+5)
  refine ⟨rate C 1 (B+3)*j,N,?_⟩
  intro W den big
  obtain ⟨Q,can,hq,keep,pos,M,s,U,π,bud,hs,eq,hu,hr⟩ := run W den big
  obtain ⟨L,fin,Z,H,c,he,hi,_,hm,hl,ht⟩:=finite_data can hs eq hu hr (repl M)
  refine ⟨L,fin,Z,H,?_⟩
  rw [he]
  exact ⟨keep,pos,(Nat.pow_le_pow_left hi _).trans hq,hl,gained (Nat.factorial_pos _) hm ht bud⟩

theorem bounded (sm:SmallMean) : BoundedWindows := by
  intro K hK J
  obtain ⟨D,N,run⟩:=low_windows K (J+1) (Nat.succ_pos _)
  obtain ⟨m,hm⟩:=sm (2*(J+1)) (D+1)
  refine ⟨N+2*m,?_⟩
  intro W den
  by_contra! big
  obtain ⟨L,fin,Z,H,keep,pos,dense,low,cost⟩:=run W (den.trans (Nat.mul_le_mul_right _ (Nat.le_succ J))) (by omega)
  have cut:=(hm L Z dense (by omega) H low).trans cost
  exact (Nat.not_succ_le_self D) (Nat.le_of_mul_le_mul_right cut (total_pos Z pos))

theorem physical {V:Type} (group:CapDiagonal101.NoDenseAdd V) (sm:SmallMean) :
    CapProtect101.PhysicalAffine ℝ V := by
  have h := CapGermField101.complete_real
  exact CapAuxWindow101.physical (CapProjectionIX101.complete_roots h)
    (CapProjectionIX101.complete_accumulates h) h group (bounded sm)


end
end CapTriBound101
#print axioms CapTriBound101.trial
#print axioms CapTriBound101.finite_data
#print axioms CapTriBound101.gained
#print axioms CapTriBound101.low_windows
#print axioms CapTriBound101.bounded
#print axioms CapTriBound101.physical
