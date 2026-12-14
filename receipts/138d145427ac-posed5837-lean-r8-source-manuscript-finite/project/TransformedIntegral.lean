import TraceWindow

/-! §4. The transformation y = Q β⁻ᴱ gives algebraic units on the
unit-at-one side. Every elementary symmetric function, on either the
transformed roots or their inverses, descends to a rational integer. -/
noncomputable section
open Polynomial
namespace Trinomial.FiniteApplication
variable {p N k L E H : ℕ} {σ : ℤ} {A : ℤ[X]}

def yRoots (A : ℤ[X]) (Q E : ℕ) : Multiset ℂ :=
  (cpoly A).roots.map (fun z => (Q:ℂ) * (z⁻¹)^E)

/-- Localizing at the root is unnecessary: (1-z)⁻¹ is, up to sign,
the product of the remaining factors 1-w. -/
lemma inverse_shift_integral (ha : A.Monic) (hu : (A.eval 1).natAbs = 1)
    {z : ℂ} (hz : z ∈ (cpoly A).roots) : IsIntegral ℤ (z-1)⁻¹ := by
  classical
  let Z := (cpoly A).roots.erase z
  let P := (Z.map (fun w => 1-w)).prod
  have hP : IsIntegral ℤ P := by
    apply IsIntegral.multiset_prod
    intro x hx
    obtain ⟨w,hw,rfl⟩ := Multiset.mem_map.mp hx
    exact isIntegral_one.sub (integral_root ha (Multiset.mem_of_mem_erase hw))
  have he : ((A.eval 1:ℤ):ℂ) = (1-z)*P := by
    have heval : (cpoly A).eval ((1:ℤ):ℂ) = ((A.eval 1:ℤ):ℂ) :=
      eval_map_apply (Int.castRingHom ℂ) 1
    rw [← heval,Int.cast_one,(IsAlgClosed.splits (cpoly A)).eval_eq_prod_roots_of_monic
      (ha.map (Int.castRingHom ℂ)),← Multiset.cons_erase hz,Multiset.map_cons,Multiset.prod_cons]
  have hsign : A.eval 1 = 1 ∨ A.eval 1 = -1 := by omega
  have hunit : (z-1) * (-((A.eval 1:ℤ):ℂ)*P) = 1 := by
    calc
      _ = ((A.eval 1:ℤ):ℂ)*((1-z)*P) := by ring
      _ = _ := by rw [← he]; rcases hsign with h|h <;> rw [h] <;> norm_num
  rw [inv_eq_of_mul_eq_one_right hunit]
  exact (isIntegral_intCast (A.eval 1)).neg.mul hP

lemma y_power (hr : (p,σ,N,k) ∈ remaining) (ha : Side p σ N k A)
    (hN : N = L*E) (hk : k = L*H) {z : ℂ} (hz : z ∈ (cpoly A).roots) :
    ((↑(p^H):ℂ) * (z⁻¹)^E)^L = (σ:ℂ)*(z-1) := by
  have hs : σ = 1 ∨ σ = -1 := hr.2.1
  have hs' : (σ:ℂ)*(σ:ℂ) = 1 := by rcases hs with rfl|rfl <;> norm_num
  have hz0 : z ≠ 0 := by
    have hh := (open_annulus hr (side_eq ha hz)).1
    intro h0; rw [h0,norm_zero] at hh; norm_num at hh
  rw [mul_pow,Nat.cast_pow,← pow_mul,← pow_mul,mul_comm H L,mul_comm E L,← hk,← hN,inv_pow]
  apply mul_right_cancel₀ (pow_ne_zero N hz0)
  rw [mul_assoc,inv_mul_cancel₀ (pow_ne_zero N hz0),mul_one]
  linear_combination -(σ:ℂ)*(side_eq ha hz) - (p:ℂ)^k*hs'

theorem y_algebraic_unit (hr : (p,σ,N,k) ∈ remaining) (ha : Side p σ N k A)
    (hu : (A.eval 1).natAbs = 1) (hN : N = L*E) (hk : k = L*H)
    {y : ℂ} (hy : y ∈ yRoots A (p^H) E) : IsIntegral ℤ y ∧ IsIntegral ℤ y⁻¹ := by
  have hn : 0 < N := hr.2.2.1
  have hL : 0 < L := Nat.pos_of_ne_zero (by intro h;rw [hN,h,zero_mul] at hn;omega)
  obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp hy
  constructor
  · apply IsIntegral.of_pow hL
    rw [y_power hr ha hN hk hz]
    exact (isIntegral_intCast σ).mul ((integral_root ha.monic hz).sub isIntegral_one)
  · apply IsIntegral.of_pow hL
    have hs : σ = 1 ∨ σ = -1 := hr.2.1
    have hs' : (σ:ℂ)⁻¹ = (σ:ℂ) := by rcases hs with rfl|rfl <;> norm_num
    rw [inv_pow,y_power hr ha hN hk hz,mul_inv,hs']
    exact (isIntegral_intCast σ).mul (inverse_shift_integral ha.monic hu hz)

lemma esymm_of_integral {Z : Multiset ℂ} (h : ∀ z ∈ Z, IsIntegral ℤ z) (i : ℕ) :
    IsIntegral ℤ (Z.esymm i) := by
  unfold Multiset.esymm
  apply IsIntegral.multiset_sum
  intro z hz
  obtain ⟨T,hT,rfl⟩ := Multiset.mem_map.mp hz
  exact IsIntegral.multiset_prod fun x hx =>
    h x (Multiset.mem_of_le (Multiset.mem_powersetCard.mp hT).1 hx)

lemma map_esymm {K F : Type} [Field K] [Field F] (f : K →+* F) (Z : Multiset K) (i : ℕ) :
    f (Z.esymm i) = (Z.map f).esymm i := by
  unfold Multiset.esymm
  rw [map_multiset_sum,Multiset.powersetCard_map,Multiset.map_map,Multiset.map_map]
  simp only [Function.comp_def,map_multiset_prod]

def ySymm (K : Type) [Field K] (A : ℤ[X]) (Q E : ℕ) (r : ℤ) (i : ℕ) :=
  ((A.map (Int.castRingHom K)).roots.map (fun z => ((Q:K)*(z⁻¹)^E)^r)).esymm i

lemma ySymm_map {K F : Type} [Field K] [Field F] [IsAlgClosed K]
    (f : K →+* F) (A : ℤ[X]) (Q E : ℕ) (r : ℤ) (i : ℕ) :
    f (ySymm K A Q E r i) = ySymm F A Q E r i := by
  have he : (A.map (Int.castRingHom K)).map f = A.map (Int.castRingHom F) := by
    rw [Polynomial.map_map,RingHom.ext_int (f.comp _) (Int.castRingHom F)]
  unfold ySymm
  rw [map_esymm,← he,(IsAlgClosed.splits _).roots_map,Multiset.map_map,Multiset.map_map]
  simp only [Function.comp_def,map_zpow₀,map_mul,map_natCast,map_pow,map_inv₀]

theorem ySymm_rational (A : ℤ[X]) (Q E : ℕ) (r : ℤ) (i : ℕ) :
    ∃ a : ℚ, ySymm ℂ A Q E r i = (a:ℂ) := by
  let K := algebraicClosure ℚ ℂ
  have : IsAlgClosure ℚ K := algebraicClosure.isAlgClosure ℚ ℂ
  have : IsGalois ℚ K := IsAlgClosure.isGalois ℚ K
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed ℚ
  have h : ySymm K A Q E r i ∈ Set.range (algebraMap ℚ K) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro f
    exact ySymm_map f.toAlgHom.toRingHom A Q E r i
  obtain ⟨a,ha⟩ := h
  refine ⟨a,?_⟩
  rw [← ySymm_map K.val.toRingHom A Q E r i,← ha]
  change K.val (a:K) = (a:ℂ)
  rw [map_ratCast]

lemma ySymm_integer {Q i : ℕ} {r : ℤ} (h : IsIntegral ℤ (ySymm ℂ A Q E r i)) :
    ∃ a : ℤ, ySymm ℂ A Q E r i = (a:ℂ) := by
  obtain ⟨a,ha⟩ := ySymm_rational A Q E r i
  rw [ha] at h
  obtain ⟨b,hb⟩ := integral_rat h
  exact ⟨b,by rw [ha,← hb,Rat.cast_intCast]⟩

theorem yRoots_integral (hr : (p,σ,N,k) ∈ remaining) (ha : Side p σ N k A)
    (hu : (A.eval 1).natAbs = 1) (hN : N = L*E) (hk : k = L*H) :
    let X := yRoots A (p^H) E
    (∀ i, i ≤ X.card → ∃ a : ℤ, X.esymm i = (a:ℂ)) ∧
    (∀ i, i ≤ (X.map Inv.inv).card → ∃ a : ℤ, (X.map Inv.inv).esymm i = (a:ℂ)) := by
  intro X
  constructor
  · intro i _
    have h : X.esymm i = ySymm ℂ A (p^H) E 1 i := by
      simp only [X,yRoots,cpoly,ySymm,zpow_one]
    have hi := esymm_of_integral (Z:=X)
      (fun _ hy => (y_algebraic_unit hr ha hu hN hk hy).1) i
    rw [h] at hi ⊢
    exact ySymm_integer hi
  · intro i _
    have h : (X.map Inv.inv).esymm i = ySymm ℂ A (p^H) E (-1) i := by
      simp only [X,yRoots,cpoly,ySymm,Multiset.map_map,Function.comp_def,zpow_neg,zpow_one]
    have hi : IsIntegral ℤ ((X.map Inv.inv).esymm i) := by
      apply esymm_of_integral
      intro x hx
      obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp hx
      exact (y_algebraic_unit hr ha hu hN hk hy).2
    rw [h] at hi ⊢
    exact ySymm_integer hi

#print axioms y_algebraic_unit
#print axioms yRoots_integral
end Trinomial.FiniteApplication
