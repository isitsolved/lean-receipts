import CapDeepChart101
namespace CapContrastLog101
open Filter Classical
noncomputable section

open CapAD101 CapVal101 CapAnchorForms101 CapProject101 CapDeepChart101
  CapSlotTransfer101 CapShortGauge101 CapAbsPlaces101 CapProtect101
variable {K A I : Type} [Field K] {s:List A} {E:List (Quad A)} {X:A→I→K}
  {Z:A→XYZ→ℝ} {e:Quad A} {a b c:A} {r t:K} {n:ℕ}

def normalize (σ:A→K) (X:A→I→K) (a:A) (i:I) := X a i/σ a

theorem rescale {σ:A→K} (hs:∀a,σ a≠0) (he:Align X a b c r t) :
    Align (normalize σ X) a b c (r*σ a/σ b) (t*σ c/σ b) := by
  intro i
  unfold normalize
  rw [he]
  field_simp [hs a,hs b,hs c]

theorem inverse (hr:r≠0) (he:Align X a b c r t) :
    Align X b a c r⁻¹ (-t/r) := by
  intro i
  rw [he]
  field_simp
  ring

theorem normalized {σ:A→K} (hs:∀a,σ a≠0) (h:Rows s E X K) :
    Rows s E (normalize σ X) K := by
  constructor
  · intro a ha he
    apply h.nz a ha
    funext i
    have hi : X a i/σ a=0 := congrFun he i
    exact (div_eq_zero_iff.mp hi).resolve_right (hs a)
  · intro a ha b hb hn z he
    apply h.apart a ha b hb hn (z*σ a/σ b)
    funext i
    have hi : X a i/σ a=z*(X b i/σ b) := congrFun he i
    rw [Pi.smul_apply,smul_eq_mul,(div_eq_iff (hs a)).mp hi]
    ring
  intro e he a b c ha hb hc ne
  obtain ⟨r,t,eq⟩ := h.line e he a b c ha hb hc ne
  exact ⟨_,_,funext (rescale hs (X:=X) (a:=a) (b:=c) (c:=b) (r:=r) (t:=t) (congrFun eq))⟩

theorem noflat {σ:A→K} (hs:∀a,σ a≠0) (h:NoFlat X E) : NoFlat (normalize σ X) E := by
  intro L sub hn a b ne all
  apply h L sub hn a b ne
  intro e he c hc
  obtain ⟨r,t,eq⟩ := all e he c hc
  refine ⟨r*σ c/σ a,t*σ c/σ b,?_⟩
  intro i
  have hi := eq i
  unfold normalize at hi
  rw [(div_eq_iff (hs c)).mp hi]
  ring

theorem choose [Fintype I] (X:A→I→K) (w:AbsoluteValue K ℝ) :
    ∃σ:A→K, (∀a,σ a≠0) ∧ (∀a i,w (normalize σ X a i)≤1) ∧
      ∀a,X a≠0 → ∃i,normalize σ X a i=1 := by
  have one (a:A) : ∃z:K,z≠0 ∧ (∀i,w (X a i/z)≤1) ∧ (X a≠0 → ∃i,X a i/z=1) := by
    by_cases h:X a=0
    · exact ⟨1,one_ne_zero,by simp [h],fun hn => (hn h).elim⟩
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    have hn : X a i≠0 := hi
    obtain ⟨j,_,hm⟩ := Finset.exists_max_image Finset.univ (fun j => w (X a j))
      ⟨i,Finset.mem_univ _⟩
    have hj := (w.pos hn).trans_le (hm i (Finset.mem_univ i))
    have hz := (w.pos_iff.mp hj)
    refine ⟨X a j,hz,?_,fun _ => ⟨j,div_self hz⟩⟩
    intro k
    rw [map_div₀,div_le_one hj]
    exact hm k (Finset.mem_univ k)
  choose σ hs hu hp using one
  exact ⟨σ,hs,hu,hp⟩

theorem logged (w:AbsoluteValue K ℝ) (hr:r≠0)
    (x:(w r)≤n) (y:w r⁻¹≤n) : |abslog w r|≤Real.log n := by
  have h := Real.log_le_log (w.pos (inv_ne_zero hr)) y
  rw [map_inv₀,Real.log_inv] at h
  exact abs_le.mpr ⟨neg_le.mp h,Real.log_le_log (w.pos hr) x⟩

theorem edge (w:AbsoluteValue K ℝ) {σ:A→K} (hs:∀a,σ a≠0)
    (h:Rows s E X K) (real:FrameGraph s E Z) (he:e∈E)
    (free:¬bad w n (normalize σ X) e) :
    EdgeBound X (abslog w) (fun a => abslog w (σ a)) (Real.log n) e := by
  intro a b c ha hb r t eq
  obtain ⟨mb,mc,ne⟩ := inner_data (real.g.properE _ he) (real.g.vertices _ he) hb
  have hr : r≠0 := by
    rintro rfl
    apply h.apart b mb c mc ne t
    funext i
    rw [eq,zero_mul,zero_add,Pi.smul_apply,smul_eq_mul]
  have hk := div_ne_zero (mul_ne_zero hr (hs a)) (hs b)
  have hi := rescale hs (X:=X) (a:=a) (b:=b) (c:=c) (r:=r) (t:=t) eq
  have hva : w (r*σ a/σ b)⁻¹ ≤ n := le_of_not_gt
    (fun hgt => free ⟨a,b,c,ha,hb,_,_,hi,hgt⟩)
  have hvb : w ((r*σ a/σ b)⁻¹)⁻¹ ≤ n := le_of_not_gt
    (fun hgt => free ⟨b,a,c,hb,ha,_,_,inverse hk hi,hgt⟩)
  rw [inv_inv] at hvb
  have bound := logged w hk hvb hva
  unfold abslog at *
  rw [map_div₀,map_mul,Real.log_div (mul_ne_zero (w.pos hr).ne' (w.pos (hs a)).ne')
    (w.pos (hs b)).ne',Real.log_mul (w.pos hr).ne' (w.pos (hs a)).ne'] at bound
  exact bound

theorem finite [CharZero K] (w:AbsoluteValue K ℝ) (I:Type) [Fintype I] {J:ℕ}
    (aff:PhysicalAffine ℝ A) (hj:0<J) :
    ∃N:ℕ,∃C:ℝ,∀ {s:List A} {E:List (Quad A)} {Z:A→XYZ→ℝ} {X:A→I→K},
      N≤s.length → FrameGraph s E Z → ThinLines s Z → CapBoundedResidue101.Graphs s E →
      Rows s E X K → NoFlat X E → ∃p:A→ℝ, J*pop E (fun e => ¬EdgeBound X (abslog w) p C e)
        < s.length^2 := by
  obtain ⟨N,n,run⟩ := CapDeepChart101.uniform w I aff hj
  refine ⟨N,Real.log n,?_⟩
  intro s E Z X size real thin gr rows nf
  obtain ⟨σ,hs,hb,hp⟩ := choose X w
  have h₁ := run size real thin gr (normalized hs rows) (noflat hs nf)
    (fun a _ => hb a) (fun a ha => hp a (rows.nz a ha))
  refine ⟨fun a => abslog w (σ a),lt_of_le_of_lt (Nat.mul_le_mul_left _ ?_) h₁⟩
  unfold pop
  apply mass_mono
  intro e he
  by_cases hit : bad w n (normalize σ X) e
  · rw [tick_true hit]
    unfold tick;split <;> omega
  rw [tick_false (not_not.mpr (edge w hs rows real he hit))]
  exact Nat.zero_le _

theorem sparse (aff : CapFieldSupply101.Affine) : Sparse := by
  intro k V I F tests ν L M d q b r H T B w n
  let _ := k.property
  have hb := H.pos
  obtain ⟨N,C,run⟩ := finite w (Fin r) aff (J:=b^2*(n+1)) (by positivity)
  refine ⟨C,?_⟩
  filter_upwards [eventually_ge_atTop d, CapActualEscape101.B_large H N] with D hd hn
  obtain ⟨Y,real,thin,gr⟩ := CapJointRows101.real_graphs H T D
  obtain ⟨p,hp⟩ := run hn real thin gr
    (CapActualEscape101.rows H B.sep B.pairs D) (CapJointRows101.noflat H B D)
  exact ⟨p,(CapActualEscape101.radius_bound H hd hp).le⟩

theorem from_large {V I : Type} (hn : CapRank101.PositiveRoots ℝ) (ha : CapWide101.Accumulates ℝ)
    (hc : CapOrder101.Complete ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (large : ∀ n : Nat, ∃ o : CapSupply101.Original V I ℝ, n ≤ o.s.length ∧
      δ*(CapWide101.cnt ℝ o.s.length*CapWide101.cnt ℝ o.s.length) ≤ CapWide101.cnt ℝ o.lines.length)
    (curves : CapFieldSupply101.Curves) (aff : CapFieldSupply101.Affine) : False :=
  CapPlacedFrontier101.from_large hn ha hc hδ hδ' large curves aff (sparse aff)


end
end CapContrastLog101
#print axioms CapContrastLog101.rescale
#print axioms CapContrastLog101.normalized
#print axioms CapContrastLog101.noflat
#print axioms CapContrastLog101.choose
#print axioms CapContrastLog101.logged
#print axioms CapContrastLog101.edge
#print axioms CapContrastLog101.finite
#print axioms CapContrastLog101.sparse
#print axioms CapContrastLog101.from_large
