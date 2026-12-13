import CapResiduePlane101

/- A nearly saturated four-way line packing tests the product law
on every pair of role pools, with explicit linear discrepancies. -/
namespace CapPacking101
open Lean.Grind Classical CapRank101 CapCart101 CapLedger101
open CapWide101 (cnt cnt_zero cnt_succ cnt_mul cnt_add cnt_mono cnt_pos
  uniform_exists mass_const)
open Lean.Grind.OrderedRing (mul_nonneg mul_pos mul_le_mul_of_nonneg_left
  mul_le_mul_of_nonneg_right mul_lt_mul_of_pos_left mul_lt_mul_of_pos_right)
noncomputable section
set_option maxHeartbeats 1300000
variable {F V H I R : Type} [Field F] [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
  {L : List H} {A B C D : Slice H V} {w u : H → R} {t p κ : R}
  {a b : List V} {f g : V → R}


def fracPair (R : Type) [Field R] (A B : Slice H V) (z : H) :=
  A.frac R z*B.frac R z

structure Regular (L : List H) (w : H → R) (t : R) (A B : Slice H V) : Prop where
  nd : L.Nodup
  left : Sound L A
  right : Sound L B
  packs : Packs L A B
  full : Full L w t
  positive : ∀ z∈L, 0<w z
  link : ∃ u, Link L w (fracPair R A B) u

theorem regular (nd : L.Nodup) (a : Sound L A) (b : Sound L B)
    (c : Sound L C) (d : Sound L D) (ab : Packs L A B) (cd : Packs L C D)
    (full : Full L w t) (pos : ∀ z∈L, 0<w z)
    (he : ∀ z∈L, w z*w z=fracPair R A B z*fracPair R C D z) :
    Regular L w t A B :=
  ⟨nd,a,b,ab,full,pos,_,he,fun _ hz => mul_pos (a.frac hz).1 (b.frac hz).1,
    pack_sum nd a b ab,pack_sum nd c d cd⟩

theorem Regular.weights (h : Regular L w t A B) {χ : H → R}
    (rng : ∀ z∈L, 0≤χ z ∧ χ z≤1) :
    mass L (fun z => w z*χ z) ≤ mass L (fun z => fracPair R A B z*χ z)+t ∧
    mass L (fun z => fracPair R A B z*χ z) ≤ mass L (fun z => w z*χ z)+t := by
  obtain ⟨_,l⟩ := h.link
  exact l.transport h.full rng

theorem Regular.test (h : Regular L w t A B) {f : V × V → R}
    (rng : ∀ q, 0≤f q ∧ f q≤1) :
    mass L (fun z => w z*pair (A.cell z) (B.cell z) f) ≤ pair A.pool B.pool f+t ∧
    pair A.pool B.pool f ≤ mass L (fun z => w z*pair (A.cell z) (B.cell z) f)+2*t := by
  have ha := h.left
  have hb := h.right
  have tr := h.weights (χ:=fun z => pair (A.cell z) (B.cell z) f) (fun z hz =>
    pair_range (ha.live z hz) (hb.live z hz) rng)
  have upper := packed h.nd ha hb h.packs (f:=f) (fun q => (rng q).1)
  have lower := packed h.nd ha hb h.packs (f:=fun q => 1-f q)
    (fun q => by have := (rng q).2; grind)
  rw [pair_sub,pair_const ha.positive hb.positive] at lower
  have he (z : H) (hz : z∈L) :
      A.frac R z*B.frac R z*pair (A.cell z) (B.cell z) (fun q => 1-f q)=
      fracPair R A B z-fracPair R A B z*pair (A.cell z) (B.cell z) f := by
    rw [pair_sub,pair_const (ha.live z hz) (hb.live z hz)]
    unfold fracPair; grind
  rw [mass_congr L he,mass_sub] at lower
  obtain ⟨_,l⟩ := h.link
  have cover := l.cover h.full
  change mass L (fun z => fracPair R A B z*pair (A.cell z) (B.cell z) f)≤_ at upper
  grind

theorem unit_product {a b : R} (ha : 0≤a ∧ a≤1) (hb : 0≤b ∧ b≤1) :
    0≤a*b ∧ a*b≤1 := by
  have := mul_le_mul_of_nonneg_left hb.2 ha.1
  exact ⟨mul_nonneg ha.1 hb.1,by grind⟩

theorem Regular.product (h : Regular L w t A B)
    (hf : ∀ q, 0≤f q ∧ f q≤1) (hg : ∀ q, 0≤g q ∧ g q≤1) :
    mass L (fun z => w z*(avg (A.cell z) f*avg (B.cell z) g)) ≤
       avg A.pool f*avg B.pool g+t ∧
    avg A.pool f*avg B.pool g ≤
       mass L (fun z => w z*(avg (A.cell z) f*avg (B.cell z) g))+2*t := by
  have ht := h.test (f:=fun q => f q.1*g q.2) (fun q => unit_product (hf _) (hg _))
  simp only [pair_product] at ht
  exact ht

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem avg_equiv (s : List V) {f g : V → R} (h : ∀ x∈s, f x=g x) : avg s f=avg s g :=
  by unfold avg; rw [mass_congr s h]

theorem avg_const_on (hs : 0<a.length) {x : R} (h : ∀ z∈a, f z=x) :
    avg a f=x := by rw [avg_equiv _ (g:=fun _ => x) h,avg_const hs]

theorem Regular.indicator (h : Regular L w t A D) {χ : H → R}
    (hf : ∀ q, 0≤f q ∧ f q≤1) (hg : ∀ q, 0≤g q ∧ g q≤1)
    (match' : ∀ z∈L, ∀ q∈D.cell z, g q=χ z) :
    mass L (fun z => w z*(avg (A.cell z) f*χ z)) ≤ avg A.pool f*avg D.pool g+t ∧
    avg A.pool f*avg D.pool g ≤ mass L (fun z => w z*(avg (A.cell z) f*χ z))+2*t := by
  have ht := h.product hf hg
  have he := mass_congr L (f:=fun z => w z*(avg (A.cell z) f*avg (D.cell z) g))
    (g:=fun z => w z*(avg (A.cell z) f*χ z)) (fun z hz => by
      rw [avg_const_on (h.right.live z hz) (match' z hz)])
  rwa [he] at ht

theorem Regular.read (h : Regular L w t A D) {χ : H → R}
    (hg : ∀ q, 0≤g q ∧ g q≤1) (match' : ∀ z∈L, ∀ q∈D.cell z, g q=χ z) :
    mass L (fun z => w z*χ z) ≤ avg D.pool g+t ∧
    avg D.pool g ≤ mass L (fun z => w z*χ z)+2*t := by
  have ht := h.indicator (f:=fun _ => 1) (fun _ => by grind) hg match'
  have he := mass_congr L (f:=fun z => w z*(avg (A.cell z) (fun _ => 1)*χ z))
    (g:=fun z => w z*χ z) (fun z hz => by rw [avg_const (h.left.live z hz)]; grind)
  rw [he,avg_const h.left.positive] at ht
  grind

def ind (R : Type) [Field R] (P : Prop) := if P then (1:R) else 0

theorem ind_unit (P : Prop) : 0≤ind R P ∧ ind R P≤1 := by unfold ind; split <;> grind

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem ind_count (R : Type) [Field R] (s : List V) (P : V → Prop) :
    mass s (fun x => ind R (P x))=cnt R (CapAD101.pop s P) := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    unfold CapAD101.pop at *
    rw [mass_cons,ih,CapAD101.mass_cons,cnt_add]
    by_cases h : P x
    · rw [CapAD101.tick_true h,cnt_succ,cnt_zero]
      simp [ind,h]; grind
    rw [CapAD101.tick_false h,cnt_zero]
    simp [ind,h]


theorem pair_left (hb : 0<b.length) (a : List V) (f : V → R) :
    pair a b (fun q => f q.1)=avg a f := by
  have h := pair_product a b f (fun _ => 1)
  rw [avg_const hb] at h
  simpa only [Semiring.mul_one] using h

theorem pair_right (ha : 0<a.length) (b : List V) (f : V → R) :
    pair a b (fun q => f q.2)=avg b f := by
  have h := pair_product a b (fun _ => 1) f
  rw [avg_const ha] at h
  simpa only [Semiring.one_mul] using h

theorem rank_near (ha : 0<a.length) (hb : 0<b.length)
    {r : R} (eq : cnt R a.length*(r*r)=1) (hk : 0≤κ) (f : V → R) :
    pair a b (fun q => ind R (Near a (fun _ => r) f κ q.1 q.2))≤κ := by
  let test := fun q : V × V => ind R (Near a (fun _ => r) f κ q.1 q.2)
  have har : vol R a*(r*r)=1 := eq
  have hap := vol_pos (R:=R) ha
  have hbp := vol_pos (R:=R) hb
  have hbi := inv_pos hbp
  have hei : (vol R a)⁻¹ = r*r := by
    have := Field.inv_mul_cancel (show vol R a≠0 by grind)
    grind
  have he (x y : V) : test (x,y)*(r*r)=mask (Near a (fun _ => r) f κ x y) (r*r) := by
    unfold test ind mask
    simp only
    split <;> grind
  have sum := mass_le b
    (f:=fun y => mass a (fun x => test (x,y)*(r*r))) (g:=fun _ => κ) (fun y _ => by
      simp only [he]
      exact near_fibre a _ _ hk y)
  simp only [mass_mul_right,mass_const] at sum
  change mass (cart a b) test*((vol R a)⁻¹*(vol R b)⁻¹)≤κ
  rw [mass_cart,hei]
  have sb : mass b (fun y => mass a (fun x => test (x,y)))*(r*r)≤vol R b*κ := sum
  rw [←Semiring.mul_assoc]
  have final := mul_le_mul_of_nonneg_right sb (show 0≤(vol R b)⁻¹ by grind)
  have eg := Field.mul_inv_cancel (show vol R b≠0 by grind)
  rw [show vol R b*κ*(vol R b)⁻¹=κ by
    rw [CommSemiring.mul_comm (vol R b), Semiring.mul_assoc,eg, Semiring.mul_one]] at final
  exact final

theorem gap_strict (ha : 0<a.length) (hb : 0<b.length)
    {r : R} (ord : ∀ x∈a, ∀ y∈b, f x<f y)
    (base : List V) :
    κ*(1-pair a b (fun q => ind R (Near base (fun _ => r) f κ q.1 q.2))) ≤
      avg b (rank base (fun _ => r) f)-avg a (rank base (fun _ => r) f) := by
  let T := rank base (fun _ => r) f
  have h := pair_le ha hb
      (f:=fun q => κ*(1-ind R (Near base (fun _ => r) f κ q.1 q.2)))
      (g:=fun q => T q.2-T q.1) (by
    intro x hx y hy
    have u := ord _ hx _ hy
    have le : T x≤T y := rank_le _ _ _ (by grind)
    unfold ind
    simp only
    split
    · grind
    · rename_i hh
      have hx' : ¬T y-T x≤κ := fun he => hh ⟨u,he⟩
      grind)
  rw [pair_mul,pair_sub,pair_const ha hb,pair_sub,pair_right ha,pair_left hb] at h
  exact h

theorem gap_reverse (ha : 0<a.length) (hb : 0<b.length)
    (ord : ∀ x∈a, ∀ y∈b, f y≤f x) (base : List V) (r : R) :
    avg b (rank base (fun _ => r) f) ≤ avg a (rank base (fun _ => r) f) := by
  let T := rank base (fun _ => r) f
  have h := pair_le ha hb (f:=fun q => T q.2) (g:=fun q => T q.1)
    (fun _ hx _ hy => rank_le _ _ _ (ord _ hx _ hy))
  rw [pair_right ha,pair_left hb] at h
  exact h

end
end CapPacking101
#print axioms CapPacking101.Regular.product
#print axioms CapPacking101.Regular.read
#print axioms CapPacking101.rank_near
#print axioms CapPacking101.gap_strict
#print axioms CapPacking101.gap_reverse
