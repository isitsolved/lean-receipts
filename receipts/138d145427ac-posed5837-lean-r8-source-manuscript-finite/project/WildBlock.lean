import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Nat.Multiplicity
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! §3. Wild blocks. The iteration is over any field with a rational-valued
additive valuation. Its inputs are the approximation to the root equation,
and approximations to the radicial lifts in the base extension. -/

namespace Trinomial.WildBlock
variable {p a e h j b P : ℕ}

/-- Shift the p-part of h to an exact multiple of a. -/
theorem choose_shift (hp : p.Prime) (ha : 0 < a) (hh : 0 < h) :
    ∃ b j h₀ : ℕ, b < a ∧ p^b*h = (p^a)^j*h₀ ∧ ¬p ∣ h₀ := by
  obtain ⟨n,h₀,hnd,hn⟩ := Nat.exists_eq_pow_mul_and_not_dvd hh.ne' p hp.ne_one
  suffices ∃ b j : ℕ, b < a ∧ b+n = a*j by
    obtain ⟨b,j,hb,he⟩ := this
    exact ⟨b,j,h₀,hb,by rw [hn,← mul_assoc,← pow_add,he,pow_mul],hnd⟩
  have hdiv := Nat.mod_add_div n a
  have hmod := Nat.mod_lt n ha
  by_cases hz : n % a = 0
  · exact ⟨0,n/a,ha,by omega⟩
  · exact ⟨a-n%a,n/a+1,by omega,by rw [mul_add,mul_one]; omega⟩

def numerator (P : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => numerator P i + P^i

def frac (P i : ℕ) : ℚ := (numerator P i : ℚ) / (P:ℚ)^i

lemma frac_zero : frac P 0 = 0 := by simp [frac,numerator]

lemma frac_step (hP : 1 < P) (i : ℕ) : frac P (i+1) = (1+frac P i) / P := by
  have hp : (0:ℚ) < P := by exact_mod_cast (show 0 < P by omega)
  simp only [frac,numerator,Nat.cast_add,Nat.cast_pow,pow_succ]
  field_simp
  ring

lemma frac_range (hP : 1 < P) (i : ℕ) : 0 ≤ frac P i ∧ frac P i < 1 := by
  induction i with
  | zero => rw [frac_zero]; norm_num
  | succ i ih =>
    rw [frac_step hP]
    have h2 : (2:ℚ) ≤ P := by exact_mod_cast hP
    have hp : (0:ℚ) < P := by linarith
    exact ⟨div_nonneg (by linarith) hp.le,(div_lt_iff₀ hp).mpr (by linarith)⟩

lemma coprime_numerator (P j : ℕ) : P.Coprime (numerator P (j+1)) := by
  induction j with
  | zero => simp [numerator]
  | succ j ih =>
    rw [numerator,pow_succ,Nat.coprime_add_mul_right_right]
    exact ih

lemma denominator {m n : ℕ} (hn : 0 < n) (hc : n.Coprime m) :
    ((m:ℚ)/n).den = n := by
  have hh := Rat.den_div_eq_of_coprime (a:=(m:ℤ)) (b:=(n:ℤ))
    (by exact_mod_cast hn) (by simpa using hc.symm)
  simp only [Int.cast_natCast] at hh
  exact Int.ofNat_injective hh

/-- The denominator in units of the uniformizer is exactly P, including p=2. -/
theorem shifted_denominator {h₀ : ℕ} (hp : p.Prime) (he : 0 < e)
    (heq : p^b*h = (p^a)^j*h₀) (hnd : ¬p ∣ h₀) :
    (((e*p^b : ℕ):ℚ) * (h/e:ℚ) * frac (p^a) (j+1)).den = p^a := by
  have hP := pow_pos hp.pos a
  have eq : ((e*p^b : ℕ):ℚ) * (h/e:ℚ) * frac (p^a) (j+1) =
      ((h₀ * numerator (p^a) (j+1) : ℕ):ℚ) / ((p^a:ℕ):ℚ) := by
    have he' : (e:ℚ) ≠ 0 := by positivity
    have hh : ((e*p^b : ℕ):ℚ) * (h/e:ℚ) = (((p^a)^j*h₀ : ℕ):ℚ) := by
      rw [← heq,Nat.cast_mul,Nat.cast_mul]; field_simp
    rw [hh,frac,pow_succ,Nat.cast_mul,Nat.cast_pow,Nat.cast_mul]
    field_simp
  rw [eq]
  exact denominator hP (((hp.coprime_iff_not_dvd.mpr hnd).pow_left a).mul_right
    (coprime_numerator _ _))

section
variable {F : Type*} [Field F] (v : AddValuation F (WithTop ℚ))

lemma nat_integral (n : ℕ) : 0 ≤ v n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact v.map_le_add ih v.map_one.ge

/-- Freshman's dream modulo p on integral inputs, in mixed characteristic. -/
lemma freshman (hp : p.Prime) (hv : v p = 1) (a : ℕ) {x y : F}
    (hx : 0 ≤ v x) (hy : 0 ≤ v y) :
    1 ≤ v ((x+y)^(p^a) - (x^(p^a) + y^(p^a))) := by
  rw [(Commute.all x y).add_pow_prime_pow_eq' hp,add_sub_cancel_left,v.map_mul,hv]
  apply le_add_of_nonneg_right
  apply v.map_le_sum
  intro i _
  rw [v.map_mul,v.map_mul,v.map_pow,v.map_pow]
  exact add_nonneg (add_nonneg (nsmul_nonneg hx _) (nsmul_nonneg hy _)) (nat_integral v _)

lemma divide_value {x : F} {r : ℚ} (hP : 0 < P) (hh : v (x^P) = ↑r) :
    v x = ↑(r/P : ℚ) := by
  rw [v.map_pow] at hh
  have h : v x ≠ ⊤ := by
    intro he
    rw [he] at hh
    cases P with
    | zero => omega
    | succ n => rw [succ_nsmul,WithTop.add_top] at hh; exact WithTop.coe_ne_top hh.symm
  obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp h
  rw [← ht,← WithTop.coe_nsmul,nsmul_eq_mul,WithTop.coe_eq_coe] at hh
  rw [← ht,WithTop.coe_eq_coe,eq_div_iff (by positivity),mul_comm,hh]

/-- Tame numerator branch. The valuation of the error is smaller than one,
so no intermediate binomial coefficient contributes. -/
theorem unshifted {w : F} (hp : p.Prime) (hv : v p = 1) (hw : 0 ≤ v w)
    {r : ℚ} (hr : r < 1) (hx : v ((1+w)^(p^a)-1) = ↑r) :
    v w = ↑(r/(p^a:ℕ) : ℚ) := by
  apply divide_value v (pow_pos hp.pos _)
  rw [← hx]
  apply v.map_eq_of_lt_sub
  rw [hx]
  refine lt_of_lt_of_le (show (r:WithTop ℚ) < 1 by exact_mod_cast hr) ?_
  rw [v.map_sub_swap,sub_sub]
  have hf := freshman v hp hv a v.map_one.ge hw
  rw [one_pow] at hf
  exact hf

/-- One radicial lift. The previous error has valuation r. -/
lemma lift_step {w c x y : F} {r ω : ℚ}
    (hp : p.Prime) (hv : v p = 1) (hc : v c = ↑ω)
    (hω : ω+ω ≤ 1) (hr : r < ω) (hw : 0 ≤ v w) (hy : 0 ≤ v y)
    (he : ↑(ω+ω) ≤ v (w^(p^a)-c*(1+w)))
    (hd : 1 ≤ v (y^(p^a)-c*(1+x))) (hx : v (w-x) = ↑r) :
    v (w-y) = ↑((ω+r)/(p^a:ℕ) : ℚ) := by
  apply divide_value v (pow_pos hp.pos _)
  have hvx : v (c*(w-x)) = ↑(ω+r) := by rw [v.map_mul,hc,hx,WithTop.coe_add]
  rw [← hvx]
  apply v.map_eq_of_lt_sub
  rw [hvx]
  have ht : (↑(ω+ω) : WithTop ℚ) ≤ 1 := by exact_mod_cast hω
  have hf := freshman v hp hv a (v.map_le_sub hw hy) hy
  rw [sub_add_cancel] at hf
  have eq : (w-y)^(p^a)-c*(w-x) =
      (w^(p^a)-c*(1+w)) - (y^(p^a)-c*(1+x)) - (w^(p^a)-((w-y)^(p^a)+y^(p^a))) := by
    ring
  rw [eq]
  exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (add_lt_add_right hr ω))
    (v.map_le_sub (v.map_le_sub he (ht.trans hd)) (ht.trans hf))

/-- Exact distances to all approximants d_i up to and including the last one.
The lower bound for the discarded terms is non-strict, including P=2. -/
theorem distance {w c : F} {ω : ℚ} {d : ℕ → F}
    (hp : p.Prime) (ha : 0 < a) (hv : v p = 1)
    (hω : 0 < ω) (hsmall : ω+ω ≤ 1) (hc : v c = ↑ω) (hw : 0 < v w)
    (he : ↑(ω+ω) ≤ v (w^(p^a)-c*(1+w)))
    (h0 : d 0 = 0) (hi : ∀ i ≤ j, 0 ≤ v (d i))
    (hd : ∀ i < j, 1 ≤ v ((d (i+1))^(p^a)-c*(1+d i))) :
    ∀ i ≤ j, v (w-d i) = ↑(ω*frac (p^a) (i+1)) := by
  have hP : 1 < p^a := Nat.one_lt_pow ha.ne' hp.one_lt
  intro i
  induction i with
  | zero =>
    intro _
    have hm : v (c*(1+w)) = ↑ω := by
      rw [v.map_mul,hc,v.map_add_eq_of_lt_left (by rwa [v.map_one]),v.map_one,add_zero]
    have hb : v (w^(p^a)) = ↑ω := by
      rw [← hm]
      apply v.map_eq_of_lt_sub
      rw [hm]
      exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (lt_add_of_pos_right ω hω)) he
    rw [h0,sub_zero,frac_step hP,frac_zero,add_zero,← mul_div_assoc,mul_one]
    exact divide_value v (pow_pos hp.pos _) hb
  | succ i ih =>
    intro him
    have hlt : ω*frac (p^a) (i+1) < ω :=
      mul_lt_of_lt_one_right hω (frac_range hP _).2
    rw [frac_step hP (i+1),← mul_div_assoc,mul_add,mul_one]
    exact lift_step v hp hv hc hsmall hlt hw.le (hi _ him) he (hd i him)
      (ih (by omega))

/-- Exponents of π for T^(b_i), written solely with natural powers. -/
def expo (P j h₀ i : ℕ) : ℕ := P^(j-i)*h₀*numerator P i

lemma expo_step {i : ℕ} (hi : i < j) (P h₀ : ℕ) :
    expo P j h₀ (i+1)*P = P^j*h₀ + expo P j h₀ i := by
  unfold expo
  have h₁ : P^(j-(i+1))*P = P^(j-i) := by rw [← pow_succ,show j-(i+1)+1=j-i by omega]
  have h₂ : P^(j-i)*P^i = P^j := by rw [← pow_add,Nat.sub_add_cancel hi.le]
  rw [numerator]
  calc
    _ = (P^(j-(i+1))*P)*P^i*h₀ + (P^(j-(i+1))*P)*h₀*numerator P i := by ring
    _ = _ := by rw [h₁,h₂]

def piece (P j h₀ : ℕ) (π : F) (u : ℕ → F) (i : ℕ) :=
  u i * π^expo P j h₀ i

def approx (P j h₀ : ℕ) (π : F) (u : ℕ → F) (i : ℕ) :=
  ∑ n ∈ Finset.range i, piece P j h₀ π u (n+1)

variable {π U : F} {u : ℕ → F} {h₀ : ℕ}

lemma approx_integral (hπ : 0 ≤ v π) (hu : ∀ i ≤ j, 0 ≤ v (u i))
    {i : ℕ} (hi : i ≤ j) :
    0 ≤ v (approx P j h₀ π u i) := by
  apply v.map_le_sum
  intro n hn
  unfold piece
  rw [v.map_mul,v.map_pow]
  exact add_nonneg (hu _ ((Finset.mem_range.mp hn).trans_le hi)) (nsmul_nonneg hπ _)

lemma approx_lift (hp : p.Prime) (hv : v p = 1)
    (hπ : 0 ≤ v π) (hu : ∀ i ≤ j, 0 ≤ v (u i)) (hu0 : u 0 = 1)
    (hlift : ∀ i < j, 1 ≤ v ((u (i+1))^(p^a) - U*u i)) :
    ∀ i < j, 1 ≤ v ((approx (p^a) j h₀ π u (i+1))^(p^a) -
      U*π^((p^a)^j*h₀)*(1+approx (p^a) j h₀ π u i)) := by
  let P := p^a
  let t := piece P j h₀ π u
  let d := approx P j h₀ π u
  let c := U*π^(P^j*h₀)
  have hstep (i : ℕ) (hi : i < j) : 1 ≤ v ((t (i+1))^P - c*t i) := by
    have heq : (t (i+1))^P - c*t i =
        ((u (i+1))^P - U*u i)*π^(P^j*h₀ + expo P j h₀ i) := by
      dsimp only [t,c,piece]
      rw [mul_pow,← pow_mul,expo_step hi,pow_add]; ring
    rw [heq,v.map_mul,v.map_pow]
    exact (hlift _ hi).trans (le_add_of_nonneg_right (nsmul_nonneg hπ _))
  have hd (i : ℕ) : d (i+1) = d i + t (i+1) :=
    Finset.sum_range_succ _ i
  have hd0 : d 0 = 0 := by simp [d,approx]
  have ht0 : t 0 = 1 := by simp [t,piece,hu0,expo,numerator]
  intro i hi
  change 1 ≤ v ((d (i+1))^P - c*(1+d i))
  induction i with
  | zero =>
    have ht := hstep 0 hi
    rw [ht0,mul_one] at ht
    rw [hd,hd0,zero_add,add_zero,mul_one]
    exact ht
  | succ i ih =>
    have hdi : 0 ≤ v (d (i+1)) := approx_integral v hπ hu hi.le
    have hti : 0 ≤ v (t (i+1+1)) := by
      unfold t piece
      rw [v.map_mul,v.map_pow]
      exact add_nonneg (hu _ hi) (nsmul_nonneg hπ _)
    have hsum := freshman v hp hv a hdi hti
    have hb := v.map_le_add hsum (v.map_le_add (ih (by omega)) (hstep (i+1) hi))
    change 1 ≤ v (((d (i+1)+t (i+1+1))^P-((d (i+1))^P+(t (i+1+1))^P))+
      ((d (i+1))^P-c*(1+d i)+((t (i+1+1))^P-c*t (i+1)))) at hb
    rw [hd (i+1)]
    refine hb.trans_eq (congrArg v ?_)
    rw [hd i]
    ring

/-- In units of v(π), the value multiplied by the extension degree is integral.
Here s denotes the ramification index of the base over the unramified field. -/
def Grid (s D : ℕ) (x : F) : Prop := ∃ n : ℤ, D • (s • v x) = ↑(n:ℚ)

/-- The grid condition follows from equal valuations of the conjugates and
integrality of the valuation of the norm in the base units. -/
lemma grid_of_conjugates {s D : ℕ} {x : F} (z : Fin D → F)
    (hz : ∀ i, v (z i) = v x) (hn : ∃ n : ℤ, s • v (∏ i, z i) = ↑(n:ℚ)) :
    Grid v s D x := by
  have hp (t : Finset (Fin D)) : v (∏ i ∈ t, z i) = t.card • v x := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.prod_insert ha,v.map_mul,hz,ih,Finset.card_insert_of_notMem ha,
        succ_nsmul,add_comm]
  rw [hp,Finset.card_univ,Fintype.card_fin,smul_comm] at hn
  exact hn

lemma grid_denom {s D : ℕ} {x : F} {r : ℚ}
    (hD : 0 < D) (hg : Grid v s D x) (hx : v x = ↑r) :
    ((s:ℚ)*r).den ∣ D := by
  obtain ⟨n,hn⟩ := hg
  rw [hx,← WithTop.coe_nsmul,← WithTop.coe_nsmul,WithTop.coe_eq_coe,nsmul_eq_mul,
    nsmul_eq_mul] at hn
  have he : (s:ℚ)*r = Rat.divInt n D := by
    rw [Rat.divInt_eq_div,Int.cast_natCast,eq_div_iff (by positivity),mul_comm _ (D:ℚ)]
    exact hn
  rw [he]
  exact Int.natCast_dvd_natCast.mp (Rat.den_dvd n D)

/-- Degree test before the base change, using the valuation of β. -/
lemma reduced_degree {D : ℕ} {β : F} (he : 0 < e) (hcop : e.Coprime h)
    (hD : 0 < D) (hg : Grid v 1 D β) (hv : v β = ↑(h/e:ℚ)) : e ∣ D := by
  have hd := grid_denom v hD hg hv
  rwa [Nat.cast_one,one_mul,denominator he hcop] at hd

/-- The unshifted root itself gives the full denominator when p does not divide h. -/
theorem unshifted_degree {D : ℕ} {w : F} (hp : p.Prime) (he : 0 < e)
    (hcop : e.Coprime h) (hnd : ¬p ∣ h) (hlt : (h/e:ℚ) < 1)
    (hv : v p = 1) (hw : 0 ≤ v w) (hx : v ((1+w)^(p^a)-1) = ↑(h/e:ℚ))
    (hD : 0 < D) (hg : Grid v 1 D w) : p^a*e ∣ D := by
  have hd := grid_denom v hD hg (unshifted v hp hv hw hlt hx)
  have hc := ((hp.coprime_iff_not_dvd.mpr hnd).pow_left a).mul_left hcop
  rwa [Nat.cast_one,one_mul,div_div,mul_comm (e:ℚ),← Nat.cast_mul,denominator (Nat.mul_pos (pow_pos hp.pos _) he) hc] at hd

/-- Divisibility of the degree of an individual factor after the Eisenstein
base change. π has value 1/(e p^b) and U is the unit ξ/(eL). -/
theorem lifted_degree {D : ℕ} {w : F}
    (hp : p.Prime) (ha : 0 < a) (he : 0 < e) (hh : 0 < h)
    (heq : p^b*h = (p^a)^j*h₀) (hnd : ¬p ∣ h₀)
    (hsmall : (h/e:ℚ)+(h/e:ℚ) ≤ 1)
    (hv : v p = 1) (hπ : v π = ↑(1/((e*p^b:ℕ):ℚ) : ℚ))
    (hU : v U = 0) (hw : 0 < v w)
    (herr : ↑((h/e:ℚ)+(h/e:ℚ)) ≤ v (w^(p^a)-U*π^((p^a)^j*h₀)*(1+w)))
    (hu : ∀ i ≤ j, 0 ≤ v (u i)) (hu0 : u 0 = 1)
    (hlift : ∀ i < j, 1 ≤ v ((u (i+1))^(p^a) - U*u i))
    (hD : 0 < D) (hg : Grid v (e*p^b) D (w-approx (p^a) j h₀ π u j)) :
    p^a ∣ D := by
  have hpos := hp.pos
  have hπ' : 0 ≤ v π := by rw [hπ]; exact WithTop.coe_nonneg.mpr (by positivity)
  have hc : v (U*π^((p^a)^j*h₀)) = ↑(h/e:ℚ) := by
    rw [v.map_mul,hU,zero_add,v.map_pow,hπ,← WithTop.coe_nsmul,nsmul_eq_mul,
      WithTop.coe_eq_coe,← heq,Nat.cast_mul,Nat.cast_mul]
    field_simp
  have hd := distance v hp ha hv (by positivity) hsmall hc hw herr
    (by simp [approx]) (fun _ hi => approx_integral v hπ' hu hi)
    (approx_lift (h₀:=h₀) v hp hv hπ' hu hu0 hlift) j le_rfl
  have hg' := grid_denom v hD hg hd
  rwa [← mul_assoc,shifted_denominator hp he heq hnd] at hg'
end

/-- Recombine factor degrees after the base change. The original degree is
a multiple of e, while all summands are multiples of P. -/
theorem recombine {D : ℕ} {ι : Type*} (I : Finset ι) (f : ι → ℕ)
    (hp : p.Prime) (hcop : e.Coprime h) (hdiv : p ∣ h)
    (he : e ∣ D) (hsum : D = ∑ i ∈ I, f i)
    (hm : ∀ i ∈ I, p^a ∣ f i) (hD : 0 < D) (hb : D ≤ p^a*e) :
    D = p^a*e := by
  have hpe : p.Coprime e := hp.coprime_iff_not_dvd.mpr (fun hpe =>
    hp.ne_one (Nat.eq_one_of_dvd_coprimes hcop hpe hdiv))
  have hP : p^a ∣ D := by rw [hsum]; exact Finset.dvd_sum hm
  exact hb.antisymm (Nat.le_of_dvd hD ((hpe.pow_left a).mul_dvd_of_dvd_of_dvd hP he))

#print axioms choose_shift
#print axioms unshifted_degree
#print axioms lifted_degree
#print axioms recombine


section
variable {F : Type*} [Field F] (v : AddValuation F (WithTop ℚ))

lemma binomial_rest {y : F} (hy : 0 ≤ v y) (m : ℕ) :
    ∃ E : F, 0 ≤ v E ∧ (1+y)^m-1 = y*(m+y*E) := by
  induction m with
  | zero => exact ⟨0,by simp,by simp⟩
  | succ m ih =>
    obtain ⟨E,hE,he⟩ := ih
    refine ⟨(m:F)+E*(1+y),v.map_le_add (nat_integral v m) ?_,?_⟩
    · rw [v.map_mul]
      exact add_nonneg hE (v.map_le_add v.map_one.ge hy)
    · rw [pow_succ,Nat.cast_succ]
      linear_combination (1+y)*he

lemma binomial_positive {w : F} (hw : 0 < v w) (P : ℕ) :
    0 < v ((1+w)^P-1) := by
  obtain ⟨E,hE,he⟩ := binomial_rest v hw.le P
  rw [he,v.map_mul]
  apply add_pos_of_pos_of_nonneg hw
  apply v.map_le_add (nat_integral v P)
  rw [v.map_mul]
  exact add_nonneg hw.le hE

/-- Linearization at the unit 1 for m prime to the residue characteristic.
No unproven analytic expansion or extraction of a formal root is required. -/
theorem root_linear {m : ℕ} {y β : F} {ω : ℚ}
    (hy : 0 < v y) (hm : v m = 0) (hb : v β = ↑ω) (he : (1+y)^m*(1-β)=1) :
    v y = ↑ω ∧ ↑(ω+ω) ≤ v ((m:F)*y-β) := by
  obtain ⟨E,hE,heq⟩ := binomial_rest v hy.le m
  have hz : (1+y)^m-1 = β*(1+y)^m := by linear_combination he
  have hu : v (1+y) = 0 := by
    rw [v.map_add_eq_of_lt_left (by rwa [v.map_one]),v.map_one]
  have hvz : v ((1+y)^m-1) = ↑ω := by rw [hz,v.map_mul,hb,v.map_pow,hu,smul_zero,add_zero]
  have hrest : v (m:F) < v (y*E) := by
    rw [v.map_mul,hm]
    exact add_pos_of_pos_of_nonneg hy hE
  have hvy : v y = ↑ω := by
    rw [heq,v.map_mul,v.map_add_eq_of_lt_left hrest,hm,add_zero] at hvz
    exact hvz
  refine ⟨hvy,?_⟩
  have hident : (m:F)*y-β = β*((1+y)^m-1) - y*y*E := by
    linear_combination hz - heq
  rw [hident,WithTop.coe_add]
  apply v.map_le_sub
  · rw [v.map_mul,hb,hvz]
  · rw [v.map_mul,v.map_mul,hvy]
    exact le_add_of_nonneg_right hE

/-- Apply the exact polynomial equation with m=eL to obtain the error
estimate used in the wild case. U=ξ/m and T=π^(p^b h). -/
theorem root_error {m : ℕ} {w U T : F} {ω : ℚ} (hp : p.Prime)
    (hv : v p = 1) (hw : 0 < v w) (hm : v m = 0)
    (hU : v U = 0) (ht : v T = ↑ω) (hsmall : ω+ω ≤ 1)
    (he : ((1+w)^(p^a))^m*(1-(m:F)*U*T*(1+w)) = 1) :
    ↑(ω+ω) ≤ v (w^(p^a)-U*T*(1+w)) := by
  have hu : v (1+w) = 0 := by
    rw [v.map_add_eq_of_lt_left (by rwa [v.map_one]),v.map_one]
  have hb : v ((m:F)*U*T*(1+w)) = ↑ω := by
    rw [v.map_mul,v.map_mul,v.map_mul,hm,hU,ht,hu,zero_add,zero_add,add_zero]
  have h := (root_linear v (binomial_positive v hw (p^a)) hm hb
    (by rw [add_sub_cancel,he])).2
  have hf := freshman v hp hv a v.map_one.ge hw.le
  rw [one_pow] at hf
  have hl : (↑(ω+ω) : WithTop ℚ) ≤ 1 := by exact_mod_cast hsmall
  have ht' := v.map_le_sub h (show ↑(ω+ω) ≤ v ((m:F)*((1+w)^(p^a)-(1+w^(p^a)))) by
    rw [v.map_mul,hm,zero_add]; exact hl.trans hf)
  have hi : (m:F)*((1+w)^(p^a)-1)-(m:F)*U*T*(1+w) -
      (m:F)*((1+w)^(p^a)-(1+w^(p^a))) = (m:F)*(w^(p^a)-U*T*(1+w)) := by ring
  rwa [hi,v.map_mul,hm,zero_add] at ht'

lemma int_integral (n : ℤ) : 0 ≤ v n := by
  cases n with
  | ofNat n => simpa using nat_integral v n
  | negSucc n =>
    rw [Int.cast_negSucc,v.map_neg]
    exact nat_integral v (n+1)

lemma unit_nat {m : ℕ} (hv : v p = 1) (hc : p.Coprime m) : v m = 0 := by
  refine le_antisymm ?_ (nat_integral v m)
  by_contra! hh
  obtain ⟨x,y,hxy⟩ := hc.isCoprime
  have h : (x:F)*p+(y:F)*m = 1 := by
    simpa only [Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_one] using
      congrArg (Int.cast : ℤ → F) hxy
  have hlt : 0 < v ((x:F)*p+(y:F)*m) := by
    apply v.map_lt_add
    · rw [v.map_mul,hv]
      rw [add_comm]
      exact add_pos_of_pos_of_nonneg zero_lt_one (int_integral v x)
    · rw [v.map_mul]
      rw [add_comm]
      exact add_pos_of_pos_of_nonneg hh (int_integral v y)
  rw [h,v.map_one] at hlt
  exact lt_irrefl _ hlt

/-- With p not dividing h, the normalized lift has equation
(1+w)^(PL) (1-β) = 1. Its value alone gives the full degree. -/
theorem unshifted_from_equation {L D : ℕ} {w β : F}
    (hp : p.Prime) (he : 0 < e) (hcop : e.Coprime h)
    (hnd : ¬p ∣ h) (hl : ¬p ∣ L) (hlt : (h/e:ℚ) < 1)
    (hv : v p = 1) (hw : 0 < v w) (hb : v β = ↑(h/e:ℚ))
    (heq : (1+w)^(p^a*L)*(1-β) = 1)
    (hD : 0 < D) (hg : Grid v 1 D w) (hmax : D ≤ p^a*e) :
    D = p^a*e := by
  have hm := unit_nat v hv (hp.coprime_iff_not_dvd.mpr hl)
  rw [pow_mul] at heq
  have hx := (root_linear v (binomial_positive v hw (p^a)) hm hb
    (by rw [add_sub_cancel,heq])).1
  exact hmax.antisymm (Nat.le_of_dvd hD
    (unshifted_degree v hp he hcop hnd hlt hv hw.le hx hD hg))

/-- With p dividing h, the normalized lift has equation
(1+w)^(ePL) (1-ξT(1+w)) = 1. The input grid concerns a single factor
over the enlarged base, not the degree of the initial block. -/
theorem wild_from_equation {L D h₀ : ℕ} {w π ξ : F} {u : ℕ → F}
    (hp : p.Prime) (ha : 0 < a) (he : 0 < e) (hh : 0 < h)
    (hcop : e.Coprime h) (hd : p ∣ h) (hl : ¬p ∣ L)
    (heq : p^b*h = (p^a)^j*h₀) (hnd : ¬p ∣ h₀)
    (hsmall : (h/e:ℚ)+(h/e:ℚ) ≤ 1)
    (hv : v p = 1) (hπ : π^(e*p^b) = p)
    (hξ : v ξ = 0) (hw : 0 < v w)
    (hroot : (1+w)^(e*p^a*L)*(1-ξ*π^(p^b*h)*(1+w)) = 1)
    (hu : ∀ i ≤ j, 0 ≤ v (u i)) (hu0 : u 0 = 1)
    (hlift : ∀ i < j, 1 ≤ v ((u (i+1))^(p^a) - ξ/(↑(e*L:ℕ):F)*u i))
    (hD : 0 < D) (hg : Grid v (e*p^b) D (w-approx (p^a) j h₀ π u j)) :
    p^a ∣ D := by
  have hpos := hp.pos
  have hpe : p.Coprime e := hp.coprime_iff_not_dvd.mpr (fun hpe =>
    hp.ne_one (Nat.eq_one_of_dvd_coprimes hcop hpe hd))
  have hm := unit_nat v hv (hpe.mul_right (hp.coprime_iff_not_dvd.mpr hl))
  have hm0 : (↑(e*L:ℕ):F) ≠ 0 := by
    intro hz
    rw [hz,v.map_zero] at hm
    exact WithTop.coe_ne_top (α:=ℚ) (a:=0) hm.symm
  have hU : v (ξ/(↑(e*L:ℕ):F)) = 0 := by
    rw [v.map_div,hξ,hm,sub_zero]
  have hπ' : v π = ↑(1/((e*p^b:ℕ):ℚ) : ℚ) :=
    divide_value v (by positivity) (by rw [hπ,hv,WithTop.coe_one])
  have ht : v (π^((p^a)^j*h₀)) = ↑(h/e:ℚ) := by
    rw [v.map_pow,hπ',← WithTop.coe_nsmul,nsmul_eq_mul,WithTop.coe_eq_coe,← heq,
      Nat.cast_mul,Nat.cast_mul]
    field_simp
  apply lifted_degree v hp ha he hh heq hnd hsmall hv hπ' hU hw _ hu hu0 hlift hD hg
  apply root_error v hp hv hw hm hU ht hsmall
  rw [mul_div_cancel₀ _ hm0,← pow_mul,← heq]
  rw [mul_comm e (p^a),mul_assoc (p^a) e L] at hroot
  exact hroot

end

#print axioms grid_of_conjugates
#print axioms root_error
#print axioms unshifted_from_equation
#print axioms wild_from_equation

section
variable {F : Type*} [Field F] {β ξ σ π : F} {L : ℕ}

/-- Cancel the common power from the original trinomial equation. -/
lemma normalize {m n : ℕ} {c x : F} (hc : c ≠ 0) (hβ : β^m = c*x)
    (hf : β^(m*n)*(β-1) = -(c^n)) : x^n*(1-β) = 1 := by
  rw [pow_mul,hβ,mul_pow] at hf
  apply mul_left_cancel₀ (pow_ne_zero n hc)
  linear_combination -hf

/-- Normalize the original equation using β^e = ξ p^h (1+w). -/
theorem normalize_unshifted {w : F} (hp : (p:F) ≠ 0) (hξ : ξ ≠ 0)
    (hs : ξ^(p^a*L) = -σ) (hβ : β^e = ξ*(p:F)^h*(1+w))
    (hf : β^(e*p^a*L)*(β-1) = σ*(p:F)^(h*p^a*L)) :
    (1+w)^(p^a*L)*(1-β) = 1 := by
  apply normalize (mul_ne_zero hξ (pow_ne_zero h hp)) hβ
  rw [mul_pow,hs,neg_mul,neg_neg,← pow_mul,← mul_assoc,← mul_assoc]
  exact hf

/-- Normalize after adjoining π, using β = ξ π^(p^b h) (1+w). -/
theorem normalize_wild {w : F} (hp : (p:F) ≠ 0) (hξ : ξ ≠ 0)
    (hs : ξ^(e*p^a*L) = -σ) (hπ : π^(e*p^b) = p) (he : 0 < e)
    (hpp : 0 < p) (hβ : β = ξ*π^(p^b*h)*(1+w))
    (hf : β^(e*p^a*L)*(β-1) = σ*(p:F)^(h*p^a*L)) :
    (1+w)^(e*p^a*L)*(1-ξ*π^(p^b*h)*(1+w)) = 1 := by
  have hπ0 : π ≠ 0 := by
    intro hz
    rw [hz,zero_pow (by positivity : e*p^b ≠ 0)] at hπ
    exact hp hπ.symm
  rw [← hβ]
  apply normalize (m:=1) (c:=ξ*π^(p^b*h)) (mul_ne_zero hξ (pow_ne_zero _ hπ0))
    (by rwa [pow_one])
  have heq : p^b*h*(e*p^a*L) = e*p^b*(h*p^a*L) := by ring
  rw [one_mul,mul_pow,hs,neg_mul,neg_neg,← pow_mul,heq,pow_mul π,hπ]
  exact hf

end
#print axioms normalize_unshifted
#print axioms normalize_wild

/-- Produce the coefficients of the approximants by finite residue Frobenius.
For the unramified coefficient ring O, the kernel of reduction has value ≥1. -/
theorem residue_lifts {F O R : Type*} [Field F] [CommRing O] [Field R]
    [Finite R] [ExpChar R p] (v : AddValuation F (WithTop ℚ))
    (ι : O →+* F) (ρ : O →+* R) (hs : Function.Surjective ρ)
    (hi : ∀ x, 0 ≤ v (ι x)) (hk : ∀ x, ρ x = 0 → 1 ≤ v (ι x))
    (c : O) (a : ℕ) :
    ∃ u : ℕ → F, u 0 = 1 ∧ (∀ i, 0 ≤ v (u i)) ∧
      ∀ i, 1 ≤ v ((u (i+1))^(p^a)-ι c*u i) := by
  classical
  have hf : Function.Surjective (iterateFrobenius R p a) := by
    apply Finite.surjective_of_injective
    intro x y hxy
    have h : iterateFrobenius R p a (x-y) = 0 := by rw [map_sub,hxy,sub_self]
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero (show (x-y)^(p^a) = 0 from h))
  have hstep (x : O) : ∃ y : O, ρ (y^(p^a)-c*x) = 0 := by
    obtain ⟨z,hz⟩ := hf (ρ (c*x))
    obtain ⟨y,hy⟩ := hs z
    refine ⟨y,?_⟩
    rw [map_sub,map_pow,hy]
    exact sub_eq_zero.mpr hz
  let t : ℕ → O := Nat.rec 1 (fun _ x => (hstep x).choose)
  refine ⟨fun i => ι (t i),map_one ι,fun i => hi _,fun i => ?_⟩
  have h := hk ((t (i+1))^(p^a)-c*t i) (hstep (t i)).choose_spec
  rwa [map_sub,map_mul,map_pow] at h

#print axioms residue_lifts
end Trinomial.WildBlock
