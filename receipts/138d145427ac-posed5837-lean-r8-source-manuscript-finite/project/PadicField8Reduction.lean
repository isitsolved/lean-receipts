import PadicField8

/-! §7. Integral reduction, injectivity on signed roots, and compatible
rotations in the p-adic algebraic closure and its residue field extension. -/
noncomputable section
namespace Trinomial.PadicField
open Trinomial.FiniteApplication
variable (p : ℕ) [hp : Fact p.Prime]

abbrev R := (PadicAlgCl.valued p).v.valuationSubring
abbrev K := AlgebraicClosure (IsLocalRing.ResidueField (R p))
def ι : R p →+* F p := (R p).subtype
def π : R p →+* K p :=
  (algebraMap (IsLocalRing.ResidueField (R p)) (K p)).comp (IsLocalRing.residue (R p))

lemma hι : Function.Injective (ι p) := fun _ _ h => Subtype.ext h

lemma pi_unit (a : R p) : π p a ≠ 0 ↔ IsUnit a := by
  rw [π,RingHom.comp_apply,← IsLocalRing.residue_ne_zero_iff_isUnit]
  constructor
  · intro h he
    exact h (by rw [he,map_zero])
  · intro h he
    exact h ((algebraMap (IsLocalRing.ResidueField (R p)) (K p)).injective
      (he.trans (map_zero _).symm))

lemma mem_iff (x : F p) : x ∈ R p ↔ 0 ≤ v p x := by
  rw [R,Valuation.mem_valuationSubring_iff,v,AddValuation.of_apply,
    ← WithTop.coe_zero,val_le,Rat.cast_zero,neg_zero,Real.rpow_zero]
  change ‖x‖₊ ≤ 1 ↔ ‖x‖ ≤ 1
  exact_mod_cast Iff.rfl

lemma integral (a : R p) : 0 ≤ v p (ι p a) := (mem_iff p _).mp a.property

lemma hπ (a : R p) (ha : π p a ≠ 0) : v p (ι p a) = 0 := by
  obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp ((pi_unit p a).mp ha)
  have h := add_le_add_right (integral p b) (v p (ι p a))
  rw [add_zero,← (v p).map_mul,← map_mul,hb,map_one,(v p).map_one] at h
  exact le_antisymm h (integral p a)

instance charP : CharP (K p) p := by
  apply (CharP.charP_iff_prime_eq_zero hp.out).mpr
  by_contra hne
  have he := hπ p (p:R p) (by rwa [map_natCast])
  rw [map_natCast,hv p] at he
  exact one_ne_zero he

def φ (H : ℕ) (hH : 0 < H) : ZMod (p^H) →+* K p :=
  ZMod.castHom (dvd_pow_self p hH.ne') (K p)

open Classical in
def ρ (t : F p) := if h : t ∈ R p then π p ⟨t,h⟩ else 0

lemma rho_iota (a : R p) : ρ p (ι p a) = π p a := by
  rw [ρ,dif_pos (show ι p a ∈ R p from a.property)]
  rfl


variable {L r : ℕ} {s : ℤ}

lemma lift (hs : s=1 ∨ s= -1) (hL : 0 < L) (t : F p) (ht : t^L = -(s:F p)) :
    ∃ a, ι p a=t ∧ π p a=ρ p t := by
  have he : ‖t‖ ≤ 1 := by
    apply le_of_pow_le_pow_left₀ (n:=L) hL.ne' (by norm_num)
    rw [← norm_pow,ht,norm_neg,one_pow]
    rcases hs with rfl|rfl <;> simp
  have hi : t ∈ R p := by
    rw [R,Valuation.mem_valuationSubring_iff]
    change ‖t‖₊ ≤ 1
    exact_mod_cast he
  exact ⟨⟨t,hi⟩,rfl,(rho_iota p ⟨t,hi⟩).symm⟩

theorem hρ (hs : s=1 ∨ s= -1) (hL : 0 < L) : RootReduction (v p) L s (ρ p) :=
  root_reduction_of_lifts (v p) (ι p) (π p) (hι p) (hπ p) hs hL (lift p hs hL)

theorem hinj (hs : s=1 ∨ s= -1) (hL : 0 < L) (hl : ¬ p ∣ L) :
    Set.InjOn (ρ p) {t | t^L = -(s:F p)} := by
  intro x hx y hy hxy
  change x^L = -(s:F p) at hx
  change y^L = -(s:F p) at hy
  obtain ⟨a,ha,ha'⟩ := lift p hs hL x hx
  obtain ⟨b,hb,hb'⟩ := lift p hs hL y hy
  by_contra hne
  have hab : a^L=b^L := hι p (by rw [map_pow,map_pow,ha,hb,hx,hy])
  have he : a-b ≠ 0 := sub_ne_zero.mpr (fun h => hne (ha.symm.trans ((congrArg (ι p) h).trans hb)))
  have hz := geom_sum₂_mul a b L
  rw [hab,sub_self] at hz
  have h0 := congrArg (π p) ((mul_eq_zero.mp hz).resolve_right he)
  simp only [map_sum,map_mul,map_pow,map_zero,ha',hb',hxy,geom_sum₂_self] at h0
  have hn : (L:K p) ≠ 0 := by rwa [Ne,CharP.cast_eq_zero_iff (K p) p]
  have hρy : ρ p y ≠ 0 := by
    have h := (hρ p hs hL y hy).1
    intro hy'
    rw [hy',zero_pow hL.ne'] at h
    rcases hs with rfl|rfl <;> simp at h
  exact (mul_ne_zero hn (pow_ne_zero _ hρy)) h0


theorem rotation (hs : s=1 ∨ s= -1) (hL : 0 < L) (hl : ¬p ∣ L)
    (hr : 0 < r) (hrd : r ∣ L) :
    ∃ ω : F p, ∃ w : K p, IsPrimitiveRoot ω r ∧ IsPrimitiveRoot w r ∧
      ∀ t, t^L = -(s:F p) → ρ p (ω*t) = w*ρ p t := by
  let _ : NeZero r := ⟨hr.ne'⟩
  obtain ⟨ω,hω⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (F p) r
  obtain ⟨a,ha,_⟩ := lift p (s:= -1) (Or.inr rfl) hr ω (by simp [hω.pow_eq_one])
  have he : a^r = 1 := hι p (by rw [map_pow,ha,hω.pow_eq_one,map_one])
  refine ⟨ω,π p a,hω,⟨by rw [← map_pow,he,map_one],?_⟩,?_⟩
  · intro j hj
    apply hω.dvd_of_pow_eq_one
    have hin := hinj p (s:= -1) (Or.inr rfl) hr (fun h => hl (h.trans hrd))
    apply hin
    · change (ω^j)^r = _
      rw [← pow_mul,mul_comm,pow_mul,hω.pow_eq_one]
      simp
    · change (1:F p)^r = _
      simp
    · rw [← ha,← map_pow,rho_iota,map_pow,hj,← map_one (ι p),rho_iota,map_one]
  · intro t ht
    obtain ⟨b,hb,_⟩ := lift p hs hL t ht
    rw [← ha,← hb,← map_mul,rho_iota,map_mul,rho_iota]

#print axioms charP
#print axioms hρ
#print axioms hinj
#print axioms rotation
end Trinomial.PadicField

