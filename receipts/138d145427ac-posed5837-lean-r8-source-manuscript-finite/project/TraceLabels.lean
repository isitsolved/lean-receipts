import WildBlock
import SmallRatio

/-! §3. Deductions from the two convergent trace expansions (3), (4).
The valued field can be any p-adic extension with closed valuation balls.
The two series identities are inputs. The coefficient bounds follow from the rising-factorial formula. -/
noncomputable section
open Polynomial Trinomial.WildBlock
namespace Trinomial.FiniteApplication
variable {p N k H L u n : ℕ} {s : ℤ} {A : ℤ[X]}
variable {F : Type*} [Field F] (v : AddValuation F (WithTop ℚ))

lemma valuation_factor {m : ℕ} (hp : p.Prime) (hv : v p = 1) (hm : 0 < m) :
    ∃ b : ℕ, b < m ∧ p^b ∣ m ∧ v m = ↑(b:ℚ) := by
  obtain ⟨b,r,hr,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' p hp.ne_one
  have hd : p^b ∣ m := ⟨r,he⟩
  refine ⟨b,lt_of_lt_of_le (Nat.lt_pow_self hp.one_lt) (Nat.le_of_dvd hm hd),hd,?_⟩
  rw [he,Nat.cast_mul,Nat.cast_pow,v.map_mul,v.map_pow,hv,
    unit_nat v hv (hp.coprime_iff_not_dvd.mpr hr),add_zero,← WithTop.coe_one,
    ← WithTop.coe_nsmul,nsmul_eq_mul,mul_one]

lemma valuation_divides {z : ℤ} (hp : p.Prime) (hv : v p = 1)
    (hz : ↑(H:ℚ) ≤ v z) : (p:ℤ)^H ∣ z := by
  by_cases he : z = 0
  · rw [he]; exact dvd_zero _
  have ha : v (z.natAbs:F) = v z := by
    cases z with
    | ofNat n => simp
    | negSucc n => rw [Int.cast_negSucc,v.map_neg]; rfl
  obtain ⟨b,_,hd,hb⟩ := valuation_factor v hp hv (Int.natAbs_pos.mpr he)
  rw [← ha,hb,WithTop.coe_le_coe] at hz
  have hle : H ≤ b := by exact_mod_cast hz
  rw [← Nat.cast_pow,Int.natCast_dvd]
  exact (pow_dvd_pow p hle).trans hd
variable [CharZero F]

/-- The j-th coefficient in Q^j/j has valuation at least H for every j≥1. -/
lemma trace_coefficient (hp : p.Prime) (hv : v p = 1)
    (hh : 0 < H) (i : ℕ) :
    ↑(H:ℚ) ≤ v (((p:F)^H)^(i+1) / ↑(i+1:ℕ)) := by
  obtain ⟨b,hb,_,he⟩ := valuation_factor v hp hv (Nat.succ_pos i)
  have hi : H+b ≤ H*(i+1) := by
    rw [mul_add,mul_one,add_comm]
    exact Nat.add_le_add_right (le_trans (by omega : b ≤ i)
      (Nat.le_mul_of_pos_left i hh)) H
  have hcast : (H:ℚ)+b ≤ H*↑(i+1:ℕ) := by exact_mod_cast hi
  have hn : (↑(i+1:ℕ):F) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
  apply (WithTop.add_le_add_iff_right (show v (↑(i+1:ℕ):F) ≠ ⊤ from
    (v.ne_top_iff).mpr hn)).mp
  rw [← v.map_mul,div_mul_cancel₀ _ hn,he,← pow_mul,v.map_pow,hv,
    ← WithTop.coe_one,← WithTop.coe_nsmul,nsmul_eq_mul,mul_one,
    ← WithTop.coe_add,WithTop.coe_le_coe,Nat.cast_mul]
  exact hcast

def seriesTerm (p H n : ℕ) (coeff : ℕ → F) (i : ℕ) :=
  (n:F)*(((p:F)^H)^(i+1) / ↑(i+1:ℕ))*coeff (i+1)

variable [TopologicalSpace F]

lemma trace_sum_high (hp : p.Prime) (hv : v p = 1) (hh : 0 < H)
    (hc : IsClosed {x : F | ↑(H:ℚ) ≤ v x}) {c : ℕ → F} {z : F}
    (hi : ∀ j, 0 < j → 0 ≤ v (c j)) (hs : HasSum (seriesTerm p H n c) z) :
    ↑(H:ℚ) ≤ v z := by
  apply hc.mem_of_tendsto hs.tendsto_sum_nat
  apply Filter.Eventually.of_forall
  intro m
  apply v.map_le_sum
  intro i _
  unfold seriesTerm
  rw [v.map_mul,v.map_mul]
  exact (trace_coefficient v hp hv hh i).trans
    ((le_add_of_nonneg_left (nat_integral v n)).trans
      (le_add_of_nonneg_right (hi (i+1) (Nat.succ_pos _))))

/-- The only possible rational denominators of a reciprocal moment divide
p^(kn), obtained directly from the root equation. -/
lemma reciprocal_cleared (hr : (p,s,N,k) ∈ remaining) (ha : Side p s N k A)
    {x : ℚ} (hx : inverseTrace (cpoly A).roots n = (x:ℂ)) :
    ∃ z : ℤ, (z:ℚ) = (p:ℚ)^(k*n)*x := by
  apply integral_rat
  push_cast
  rw [← hx,inverseTrace,← Multiset.sum_map_mul_left]
  apply IsIntegral.multiset_sum
  intro u hu
  obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp hu
  rw [pow_mul,← mul_pow]
  apply IsIntegral.pow
  have hi := integral_root ha.monic hz
  have hn : z ≠ 0 := by
    have hh := (open_annulus hr (side_eq ha hz)).1
    intro h0; rw [h0,norm_zero] at hh; norm_num at hh
  have hN : 0 < N := hr.2.2.1
  have sh : s = 1 ∨ s = -1 := hr.2.1
  have hs2 : (s:ℂ)*(s:ℂ) = 1 := by rcases sh with rfl|rfl <;> norm_num
  have eq : (p:ℂ)^k*z⁻¹ = (s:ℂ)*z^(N-1)*(z-1) := by
    have hh := side_eq ha hz
    rw [← Nat.sub_add_cancel hN,pow_succ] at hh
    apply mul_right_cancel₀ hn
    rw [mul_assoc,inv_mul_cancel₀ hn]
    linear_combination -(s:ℂ)*hh - (p:ℂ)^k*hs2
  rw [eq]
  exact ((isIntegral_intCast s).mul (hi.pow _)).mul (hi.sub isIntegral_one)

omit [TopologicalSpace F] in
lemma reciprocal_from_local (hr : (p,s,N,k) ∈ remaining) (ha : Side p s N k A)
    (hv : v p = 1) {x : ℚ} (hx : inverseTrace (cpoly A).roots n = (x:ℂ))
    (hi : 0 ≤ v x) : ∃ a : ℤ, (a:ℚ) = x := by
  have hp : p.Prime := hr.1
  obtain ⟨z,hz⟩ := reciprocal_cleared hr ha hx
  have he : (z:F) = (p:F)^(k*n)*(x:F) := by exact_mod_cast hz
  have hz' : ↑((k*n:ℕ):ℚ) ≤ v z := by
    rw [he,v.map_mul,v.map_pow,hv,← WithTop.coe_one,← WithTop.coe_nsmul,nsmul_eq_mul,mul_one]
    exact le_add_of_nonneg_right hi
  obtain ⟨a,ha'⟩ := valuation_divides v hp hv hz'
  refine ⟨a,?_⟩
  rw [ha',Int.cast_mul,Int.cast_pow,Int.cast_natCast] at hz
  exact mul_left_cancel₀ (pow_ne_zero (k*n) (by exact_mod_cast hp.ne_zero : (p:ℚ) ≠ 0)) hz

/-- Deduce the congruences from the two series, allowing any integral
sequences of coefficients and starting with a rational, not integral, T_n. -/
theorem series_congruences (hr : (p,s,N,k) ∈ remaining) (ha : Side p s N k A)
    (hv : v p = 1) (hh : 0 < H) (hl : ¬p ∣ L) (hlpos : 0 < L)
    (hc : IsClosed {x : F | ↑(H:ℚ) ≤ v x})
    {cm cp : ℕ → F} (hm : ∀ j, 0 < j → 0 ≤ v (cm j)) (hp' : ∀ j, 0 < j → 0 ≤ v (cp j))
    {x : ℚ} (hx : inverseTrace (cpoly A).roots n = (x:ℂ))
    (h3 : HasSum (seriesTerm p H n cm) (sint A n:F))
    (h4 : HasSum (seriesTerm p H n cp) (-(x:F) - (u:F)/L)) :
    inverseTrace (cpoly A).roots n = (tint A n:ℂ) ∧
    (p:ℤ)^H ∣ sint A n ∧ (p:ℤ)^H ∣ (L:ℤ)*dint A n-u := by
  have hp : p.Prime := hr.1
  have hvL := unit_nat v hv (hp.coprime_iff_not_dvd.mpr hl)
  have hL0 : (L:F) ≠ 0 := by exact_mod_cast hlpos.ne'
  have hs := trace_sum_high v hp hv hh hc hm h3
  have ht := trace_sum_high v hp hv hh hc hp' h4
  have ht' : 0 ≤ v (x:F) := by
    have hvu : 0 ≤ v ((u:F)/L) := by
      rw [v.map_div,hvL,sub_zero]; exact nat_integral v _
    have hz : (0:WithTop ℚ) ≤ ↑(H:ℚ) := WithTop.coe_nonneg.mpr (by positivity)
    have hi := v.map_le_add (hz.trans ht) hvu
    rwa [sub_add_cancel,v.map_neg] at hi
  obtain ⟨a,he⟩ := reciprocal_from_local v hr ha hv hx ht'
  have hxi : inverseTrace (cpoly A).roots n = (a:ℂ) := by rw [hx,← he,Rat.cast_intCast]
  have hti : inverseTrace (cpoly A).roots n = (tint A n:ℂ) := by
    have h : ∃ c : ℤ, inverseTrace (cpoly A).roots n = (c:ℂ) := ⟨a,hxi⟩
    rw [tint,dif_pos h]; exact h.choose_spec
  have he' : (tint A n:F) = x := by
    have hei : tint A n = a := Int.cast_injective (α:=ℂ) (hti.symm.trans hxi)
    rw [hei,← he,Rat.cast_intCast]
  refine ⟨hti,valuation_divides v hp hv hs,valuation_divides v hp hv ?_⟩
  have hident : ((↑L*dint A n-↑u:ℤ):F) =
      (L:F)*((sint A n:F)+(-(x:F)-(u:F)/L)) := by
    unfold dint
    push_cast
    rw [he']
    field_simp
    ring
  rw [hident,v.map_mul,hvL,zero_add]
  exact v.map_le_add hs ht

/-- This coefficient is the label sum times C_j(jE+offset). -/
def labelTerm (I : Finset F) (C : ℕ → ℤ → F) (E : ℕ) (offset : ℤ) (j : ℕ) :=
  (∑ ζ ∈ I, ζ^j) * C j (↑(j*E:ℕ)+offset)

omit [TopologicalSpace F] [CharZero F] in
lemma label_integral {I : Finset F} {C : ℕ → ℤ → F} {E : ℕ}
    (hs : s = 1 ∨ s = -1) (hl : 0 < L) (hz : ∀ ζ ∈ I, ζ^L = -(s:F))
    (hC : ∀ j, 0 < j → ∀ m, 0 ≤ v (C j m)) (offset : ℤ) :
    ∀ j, 0 < j → 0 ≤ v (labelTerm I C E offset j) := by
  intro j hj
  rw [labelTerm,v.map_mul]
  refine add_nonneg (v.map_le_sum ?_) (hC j hj _)
  intro ζ hζ
  have h : v (ζ^L) = ↑(0:ℚ) := by
    rw [hz _ hζ,v.map_neg,WithTop.coe_zero]
    rcases hs with rfl|rfl
    · rw [Int.cast_one,v.map_one]
    · rw [Int.cast_neg,Int.cast_one,v.map_neg,v.map_one]
  rw [v.map_pow,divide_value v hl h,zero_div,WithTop.coe_zero,smul_zero]

variable {I : Finset F} {C : ℕ → ℤ → F} {E : ℕ}

/-- Formulas (3) and (4), with a bridge to the actual complex traces. -/
def TraceExpansion (A : ℤ[X]) (p H E L n : ℕ) (I : Finset F) (C : ℕ → ℤ → F) :=
  HasSum (seriesTerm p H n (labelTerm I C E (-(n:ℤ)))) (sint A n:F) ∧
  ∃ x : ℚ, inverseTrace (cpoly A).roots n = (x:ℂ) ∧
    HasSum (seriesTerm p H n (labelTerm I C E n)) (-(x:F) - (I.card:F)/L)

theorem label_congruences (hr : (p,s,N,k) ∈ remaining) (ha : Side p s N k A)
    (hv : v p = 1) (hh : 0 < H) (hl : ¬p ∣ L) (hlpos : 0 < L)
    (hc : IsClosed {x : F | ↑(H:ℚ) ≤ v x}) (hz : ∀ ζ ∈ I, ζ^L = -(s:F))
    (hC : ∀ j, 0 < j → ∀ m, 0 ≤ v (C j m))
    (he : TraceExpansion A p H E L n I C) :
    inverseTrace (cpoly A).roots n = (tint A n:ℂ) ∧
    (p:ℤ)^H ∣ sint A n ∧ (p:ℤ)^H ∣ (L:ℤ)*dint A n-I.card := by
  obtain ⟨h3,x,hx,h4⟩ := he
  exact series_congruences v hr ha hv hh hl hlpos hc
    (label_integral v hr.2.1 hlpos hz hC _) (label_integral v hr.2.1 hlpos hz hC _)
    hx h3 h4

lemma first_difference_size (hr : (p,s,N,k) ∈ remaining) (ha : Side p s N k A) :
    (dint A 1).natAbs ≤ 3*N := by
  have hs : ‖powerTrace (cpoly A).roots 1‖ ≤ N*(2:ℝ) := by
    apply moment_bound ha _ (by norm_num)
    intro z hz
    simpa using (open_annulus hr (side_eq ha hz)).2.le
  have ht : ‖inverseTrace (cpoly A).roots 1‖ ≤ N*(1:ℝ) := by
    apply moment_bound ha _ (by norm_num)
    intro z hz
    simpa using inv_le_one_of_one_le₀ (open_annulus hr (side_eq ha hz)).1.le
  rw [sint_eq ha.monic,Complex.norm_intCast] at hs
  rw [tint_eq hr ha (by simpa using (box hr).1),Complex.norm_intCast] at ht
  have hs' : |sint A 1| ≤ (N:ℤ)*2 := by exact_mod_cast hs
  have ht' : |tint A 1| ≤ (N:ℤ)*1 := by exact_mod_cast ht
  have := abs_le.mp hs'
  have := abs_le.mp ht'
  unfold dint
  omega

theorem trace_height (hr : (p,s,N,k) ∈ remaining) (ha : Side p s N k A)
    (hu : 0 < u) (hul : u < L) (hl : L ≤ N)
    (hd : (p:ℤ)^H ∣ (L:ℤ)*dint A 1-u) :
    p^H ≤ ((L:ℤ)*dint A 1-u).natAbs ∧
    ((L:ℤ)*dint A 1-u).natAbs ≤ 4*L*N ∧
    Real.log ((p:ℝ)^H) ≤ 3*Real.log (2*N) := by
  have hN : 0 < N := hr.2.2.1
  have hp : p.Prime := hr.1
  have hn : (L:ℤ)*dint A 1-u ≠ 0 := by
    intro h
    apply Nat.not_dvd_of_pos_of_lt hu hul
    exact Int.natCast_dvd_natCast.mp ⟨_,(sub_eq_zero.mp h).symm⟩
  have hlo : p^H ≤ ((L:ℤ)*dint A 1-u).natAbs := by
    rw [← Nat.cast_pow,Int.natCast_dvd] at hd
    exact Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hd
  have hhi : ((L:ℤ)*dint A 1-u).natAbs ≤ 4*L*N := by
    refine (Int.natAbs_sub_le _ _).trans ?_
    rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast]
    refine (Nat.add_le_add (Nat.mul_le_mul_left L (first_difference_size hr ha))
      (hul.le.trans (Nat.le_mul_of_pos_right L hN))).trans ?_
    exact le_of_eq (by ring)
  refine ⟨hlo,hhi,?_⟩
  have hsize : p^H ≤ (2*N)^3 := calc
    _ ≤ 4*L*N := hlo.trans hhi
    _ ≤ 4*N*N := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hl)
    _ ≤ 4*N*N*N := Nat.le_mul_of_pos_right _ hN
    _ ≤ (2*N)^3 := by nlinarith [Nat.zero_le (N^3)]
  have hpos := hp.pos
  have hlog := Real.log_le_log (by positivity : (0:ℝ) < (p:ℝ)^H)
    (by exact_mod_cast hsize : (p:ℝ)^H ≤ (2*(N:ℝ))^3)
  rw [Real.log_pow _ 3] at hlog
  norm_num at hlog
  rw [Real.log_pow]
  exact hlog

theorem label_height (hr : (p,s,N,k) ∈ remaining) (ha : Side p s N k A)
    (hv : v p = 1) (hh : 0 < H) (hl : ¬p ∣ L) (hN : N = L*E) (he : 1 < E)
    (hc : IsClosed {x : F | ↑(H:ℚ) ≤ v x}) (hz : ∀ ζ ∈ I, ζ^L = -(s:F))
    (hu : 0 < I.card) (hul : I.card < L) (hC : ∀ j, 0 < j → ∀ m, 0 ≤ v (C j m))
    (hf : ∀ n, 1 ≤ n → n < E → TraceExpansion A p H E L n I C) :
    p^H ≤ ((L:ℤ)*dint A 1-I.card).natAbs ∧
    ((L:ℤ)*dint A 1-I.card).natAbs ≤ 4*L*N ∧
    Real.log ((p:ℝ)^H) ≤ 3*Real.log (2*N) :=
  trace_height hr ha hu hul (by rw [hN]; exact Nat.le_mul_of_pos_right _ (by omega))
    (label_congruences v hr ha hv hh hl (hu.trans hul) hc hz hC (hf 1 le_rfl he)).2.2

#print axioms series_congruences
#print axioms label_congruences
#print axioms trace_height
#print axioms label_height

/-- The p-part of m! divides the product j(j+L)...(j+(m-1)L).
Work modulo d, any divisor of m! relatively prime to L. -/
lemma rising_divisible {d m : ℕ} (hd : 0 < d) (hcop : L.Coprime d)
    (hf : d ∣ m.factorial) (j : ℕ) : d ∣ ∏ i ∈ Finset.range m, (j+i*L) := by
  let : NeZero d := ⟨hd.ne'⟩
  let r := ((j:ZMod d)*(L:ZMod d)⁻¹).val
  have he : (r:ZMod d)*L = j := by
    unfold r
    rw [ZMod.natCast_zmod_val,mul_assoc,mul_comm (L:ZMod d)⁻¹,
      ZMod.coe_mul_inv_eq_one _ hcop,mul_one]
  have hz : (↑(r.ascFactorial m) : ZMod d) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (hf.trans (Nat.factorial_dvd_ascFactorial r m))
  rw [← ZMod.natCast_eq_zero_iff,Nat.cast_prod]
  calc
    _ = ∏ i ∈ Finset.range m, (↑(r+i:ℕ):ZMod d)*L := by
      apply Finset.prod_congr rfl
      intro i _
      rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul,add_mul,he]
    _ = (↑(r.ascFactorial m) : ZMod d)*∏ _i ∈ Finset.range m, (L:ZMod d) := by
      rw [Finset.prod_mul_distrib,Nat.ascFactorial_eq_prod_range,Nat.cast_prod]
    _ = 0 := by rw [hz,zero_mul]

/-- C_j(m) = (-1)^m binom(-j/L,m) in rising-factorial form, zero if m<0. -/
def blockCoefficient (F : Type*) [Field F] (L j : ℕ) (m : ℤ) : F :=
  if m < 0 then 0 else
    (↑(∏ i ∈ Finset.range m.toNat, (j+i*L) : ℕ) : F) /
      ((L:F)^m.toNat * ↑(m.toNat.factorial))

omit [TopologicalSpace F] in
theorem blockCoefficient_integral (hp : p.Prime) (hv : v p = 1) (hl : ¬p ∣ L)
    (j : ℕ) (m : ℤ) : 0 ≤ v (blockCoefficient F L j m) := by
  unfold blockCoefficient
  split
  · rw [v.map_zero]; exact le_top
  · let t := m.toNat
    have hc := hp.coprime_iff_not_dvd.mpr hl
    have hL0 : L ≠ 0 := by rintro rfl; exact hl (dvd_zero _)
    obtain ⟨b,_,hd,hb⟩ := valuation_factor v hp hv (Nat.factorial_pos t)
    obtain ⟨r,hr⟩ := rising_divisible (pow_pos hp.pos b) (hc.symm.pow_right b) hd j
    have hn : (L:F)^t * ↑(t.factorial) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hL0))
        (by exact_mod_cast (Nat.factorial_pos t).ne')
    apply (WithTop.add_le_add_iff_right ((v.ne_top_iff).mpr hn)).mp
    change 0 + v ((L:F)^t * ↑(t.factorial)) ≤
      v ((↑(∏ i ∈ Finset.range t, (j+i*L) : ℕ):F) / ((L:F)^t * ↑(t.factorial))) +
       v ((L:F)^t * ↑(t.factorial))
    rw [zero_add,← v.map_mul,div_mul_cancel₀ _ hn,v.map_mul,v.map_pow,unit_nat v hv hc,
      smul_zero,zero_add,hb,hr,Nat.cast_mul,Nat.cast_pow,v.map_mul,v.map_pow,hv,
      ← WithTop.coe_one,← WithTop.coe_nsmul,nsmul_eq_mul,mul_one]
    exact le_add_of_nonneg_right (nat_integral v r)

/-- With the actual C_j(m), the two identities imply all §3 congruences and
both height bounds. No local integrality, congruence or height hypothesis. -/
theorem expansions_to_height (hr : (p,s,N,k) ∈ remaining) (ha : Side p s N k A)
    (hv : v p = 1) (hh : 0 < H) (hl : ¬p ∣ L) (hN : N = L*E) (he : 1 < E)
    (hc : IsClosed {x : F | ↑(H:ℚ) ≤ v x}) (hz : ∀ ζ ∈ I, ζ^L = -(s:F))
    (hu : 0 < I.card) (hul : I.card < L)
    (hf : ∀ n, 1 ≤ n → n < E → TraceExpansion A p H E L n I (blockCoefficient F L)) :
    (∀ n, 1 ≤ n → n < E →
      inverseTrace (cpoly A).roots n = (tint A n:ℂ) ∧
      (p:ℤ)^H ∣ sint A n ∧ (p:ℤ)^H ∣ (L:ℤ)*dint A n-I.card) ∧
    p^H ≤ ((L:ℤ)*dint A 1-I.card).natAbs ∧
    ((L:ℤ)*dint A 1-I.card).natAbs ≤ 4*L*N ∧
    Real.log ((p:ℝ)^H) ≤ 3*Real.log (2*N) := by
  have hC := fun j (_ : 0 < j) => blockCoefficient_integral v hr.1 hv hl j
  exact ⟨fun n hn hn' => label_congruences v hr ha hv hh hl (hu.trans hul) hc hz hC
    (hf n hn hn'),label_height v hr ha hv hh hl hN he hc hz hu hul hC hf⟩

#print axioms blockCoefficient_integral
#print axioms expansions_to_height

omit [TopologicalSpace F] in
/-- For i at least twice r, the coefficient of the i-th term has valuation
at least r. This bound also holds for p=2, H=1. -/
lemma trace_coefficient_tail (hp : p.Prime) (hv : v p = 1)
    (hh : 0 < H) {i r : ℕ} (hi : 2*r ≤ i) :
    ↑(r:ℚ) ≤ v (((p:F)^H)^(i+1) / ↑(i+1:ℕ)) := by
  obtain ⟨b,_,hd,he⟩ := valuation_factor v hp hv (Nat.succ_pos i)
  have hb : 2*b ≤ i+1 := (Nat.mul_le_mul_right b hp.two_le).trans
    ((Nat.mul_le_pow hp.ne_one b).trans (Nat.le_of_dvd (Nat.succ_pos i) hd))
  have hsize : r+b ≤ H*(i+1) :=
    le_trans (by omega : r+b ≤ i+1) (Nat.le_mul_of_pos_left _ hh)
  have hn : (↑(i+1:ℕ):F) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
  apply (WithTop.add_le_add_iff_right (show v (↑(i+1:ℕ):F) ≠ ⊤ from
    (v.ne_top_iff).mpr hn)).mp
  rw [← v.map_mul,div_mul_cancel₀ _ hn,he,← pow_mul,v.map_pow,hv,
    ← WithTop.coe_one,← WithTop.coe_nsmul,nsmul_eq_mul,mul_one,
    ← WithTop.coe_add,WithTop.coe_le_coe]
  exact_mod_cast hsize

section
variable {K : Type*} [Field K] [CharZero K] [UniformSpace K] [IsUniformAddGroup K]
  [CompleteSpace K] (w : AddValuation K (WithTop ℚ))

/-- Convergence of each of the two series before identifying its sum.
The condition on neighborhoods is the usual compatibility with the valuation. -/
theorem expansion_summable (hp : p.Prime) (hv : w p = 1) (hh : 0 < H)
    (hl : ¬p ∣ L) (hlpos : 0 < L) (hs : s = 1 ∨ s = -1)
    (hbase : ∀ U ∈ nhds (0:K), ∃ r : ℕ, {x : K | ↑(r:ℚ) ≤ w x} ⊆ U)
    {J : Finset K} (hz : ∀ ζ ∈ J, ζ^L = -(s:K)) (E n : ℕ) (offset : ℤ) :
    Summable (seriesTerm p H n (labelTerm J (blockCoefficient K L) E offset)) := by
  rw [summable_iff_vanishing]
  intro U hU
  obtain ⟨r,hr⟩ := hbase U hU
  refine ⟨Finset.range (2*r),?_⟩
  intro t ht
  apply hr
  apply w.map_le_sum
  intro i hi
  have hn : 2*r ≤ i := Nat.le_of_not_lt (fun h =>
    Finset.disjoint_left.mp ht hi (Finset.mem_range.mpr h))
  have hC := fun j (_ : 0 < j) => blockCoefficient_integral w hp hv hl j
  have hI := label_integral (E:=E) w hs hlpos hz hC offset (i+1) (Nat.succ_pos i)
  rw [seriesTerm,w.map_mul,w.map_mul]
  exact (trace_coefficient_tail w hp hv hh hn).trans
    ((le_add_of_nonneg_left (nat_integral w n)).trans (le_add_of_nonneg_right hI))

/-- When (3) and (4) are given as identities of infinite sums, the
convergence needed for using them follows separately. -/
theorem expansion_of_tsum (hp : p.Prime) (hv : w p = 1) (hh : 0 < H)
    (hl : ¬p ∣ L) (hlpos : 0 < L) (hs : s = 1 ∨ s = -1)
    (hbase : ∀ U ∈ nhds (0:K), ∃ r : ℕ, {x : K | ↑(r:ℚ) ≤ w x} ⊆ U)
    {J : Finset K} (hz : ∀ ζ ∈ J, ζ^L = -(s:K))
    {x : ℚ} (hx : inverseTrace (cpoly A).roots n = (x:ℂ))
    (h3 : (sint A n:K) = ∑' i, seriesTerm p H n
      (labelTerm J (blockCoefficient K L) E (-(n:ℤ))) i)
    (h4 : -(x:K) = (J.card:K)/L + ∑' i, seriesTerm p H n
      (labelTerm J (blockCoefficient K L) E n) i) :
    TraceExpansion A p H E L n J (blockCoefficient K L) := by
  have ht := expansion_summable w hp hv hh hl hlpos hs hbase hz E n
  refine ⟨?_,x,hx,?_⟩
  · rw [h3]
    exact (ht _).hasSum
  · rw [h4,add_sub_cancel_left]
    exact (ht _).hasSum


omit [CompleteSpace K] [CharZero K] in
lemma closed_label_ball (hball : {x : K | ↑(H:ℚ) ≤ w x} ∈ nhds (0:K)) :
    IsClosed {x : K | ↑(H:ℚ) ≤ w x} := by
  apply IsClosed.mk
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have hcont : ContinuousAt (fun y : K => y-x) x :=
    continuousAt_id.sub continuousAt_const
  have hsmall : {y : K | ↑(H:ℚ) ≤ w (y-x)} ∈ nhds x :=
    hcont.preimage_mem_nhds (t:={x : K | ↑(H:ℚ) ≤ w x}) (by simpa using hball)
  apply Filter.mem_of_superset hsmall
  intro y hy handy
  exact hx (by simpa using w.map_le_sub handy hy)

/-- Combined form with only the series identities, compatible topology,
and label data as local inputs. -/
theorem local_trace_bounds (hr : (p,s,N,k) ∈ remaining) (ha : Side p s N k A)
    (hv : w p = 1) (hh : 0 < H) (hl : ¬p ∣ L) (hN : N = L*E) (he : 1 < E)
    (hbase : ∀ U ∈ nhds (0:K), ∃ r : ℕ, {x : K | ↑(r:ℚ) ≤ w x} ⊆ U)
    (hball : ∀ r : ℕ, {x : K | ↑(r:ℚ) ≤ w x} ∈ nhds (0:K))
    {J : Finset K} (hz : ∀ ζ ∈ J, ζ^L = -(s:K))
    (hu : 0 < J.card) (hul : J.card < L)
    (h3 : ∀ n, 1 ≤ n → n < E → (sint A n:K) = ∑' i, seriesTerm p H n
      (labelTerm J (blockCoefficient K L) E (-(n:ℤ))) i)
    (h4 : ∀ n, 1 ≤ n → n < E → ∃ x : ℚ, inverseTrace (cpoly A).roots n = (x:ℂ) ∧
      -(x:K) = (J.card:K)/L + ∑' i, seriesTerm p H n
        (labelTerm J (blockCoefficient K L) E n) i) :
    (∀ n, 1 ≤ n → n < E →
      inverseTrace (cpoly A).roots n = (tint A n:ℂ) ∧
      (p:ℤ)^H ∣ sint A n ∧ (p:ℤ)^H ∣ (L:ℤ)*dint A n-J.card) ∧
    p^H ≤ ((L:ℤ)*dint A 1-J.card).natAbs ∧
    ((L:ℤ)*dint A 1-J.card).natAbs ≤ 4*L*N ∧
    Real.log ((p:ℝ)^H) ≤ 3*Real.log (2*N) := by
  apply expansions_to_height w hr ha hv hh hl hN he (closed_label_ball w (hball H)) hz hu hul
  intro n hn hn'
  obtain ⟨x,hx,ht⟩ := h4 n hn hn'
  exact expansion_of_tsum w hr.1 hv hh hl (hu.trans hul) hr.2.1 hbase hz hx (h3 n hn hn') ht

end
#print axioms expansion_summable
#print axioms expansion_of_tsum
#print axioms local_trace_bounds
end Trinomial.FiniteApplication
