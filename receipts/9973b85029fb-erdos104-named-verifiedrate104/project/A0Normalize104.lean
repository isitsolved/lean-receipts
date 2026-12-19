import A0Scale104
import C4Height104
import CapPrincipal101
import CapReinsert101
import Mathlib.Tactic

namespace Erdos104.A0
open Finset Erdos104Expander Erdos104.Poincare Erdos104C4

variable {α β : Type} [DecidableEq α] {K : Finset β} {support : β → Finset α} {W : Finset α} {γ : ℝ}
variable {F : Type} [Field F] {P : α → F × F} {C : β → F × F}

def unit (p c : F × F) : Prop := (p.1-c.1)*(p.2-c.2)=1

structure Physical (K : Finset β) (support : β → Finset α) (W : Finset α)
    (P : α → F × F) (C : β → F × F) : Prop where
  vertices : Set.InjOn P W
  centers : Set.InjOn C K
  hit : ∀ e ∈ K, ∀ v ∈ support e, unit (P v) (C e)

theorem unit.symm {p c : F × F} (u : unit p c) : unit c p := by
  unfold unit at *
  rw [←u];ring

theorem unit.shift {p c : F × F} (u : unit p c) (z : F × F) : unit (p-z) (c-z) := by
  unfold unit at *
  simpa only [Prod.fst_sub,Prod.snd_sub,sub_sub_sub_cancel_right]

def mass (h : Height F) (p : F × F) := h.h p.1 + h.h p.2

theorem mass.nn (h : Height F) (p : F × F) : 0 ≤ mass h p :=
  add_nonneg (h.nn _) (h.nn _)

theorem mass.zero (h : Height F) : mass h 0 = 0 := by
  have r := h.sub 1 1
  rw [sub_self,h.one,add_zero] at r
  have a := le_antisymm r (h.nn 0)
  simp [mass,a]

theorem mass.add (h : Height F) (x y : F × F) :
    mass h (x+y) ≤ mass h x + mass h y := by
  simp only [mass,Prod.fst_add,Prod.snd_add]
  linarith only [h.add x.1 y.1,h.add x.2 y.2]

theorem mass.sub (h : Height F) (x y : F × F) :
    mass h (x-y) ≤ mass h x + mass h y := by
  simp only [mass,Prod.fst_sub,Prod.snd_sub]
  linarith only [h.sub x.1 y.1,h.sub x.2 y.2]

theorem mass.bound (h : Height F) (x y z a : F × F) :
    |mass h (x-z)-mass h (y-z)| ≤ mass h (x-a) + mass h (y-a) := by
  have u := (mass.add h (y-z) ((x-a)-(y-a))).trans
    (add_le_add le_rfl (mass.sub h (x-a) (y-a)))
  have v := (mass.add h (x-z) ((y-a)-(x-a))).trans
    (add_le_add le_rfl (mass.sub h (y-a) (x-a)))
  rw [sub_sub_sub_cancel_right,show y-z+(x-y)=x-z by abel] at u
  rw [sub_sub_sub_cancel_right,show x-z+(y-x)=y-z by abel] at v
  exact abs_le.mpr (by constructor <;> linarith only [u,v])

theorem mass.center [CharZero F] (h : Height F) {x y z : F × F}
    (ne : x ≠ y) (a : unit x z) (b : unit y z) :
    mass h z ≤ 100*(mass h x+mass h y) := by
  unfold mass
  rw [←add_assoc (_+_) _ _]
  exact h.center x y z ne a b

def cost (h : Height F) (P : α → F × F) (C : β → F × F) (support : β → Finset α) (e : β) :=
  2 * ∑ x ∈ support e, mass h (P x-C e)

namespace Physical

variable (A : Physical K support W P C) (D : Design K support W γ)
include A D
variable [CharZero F]

theorem against (H : Height F) (a : F × F) (v : α) (e : β) (he : e ∈ star K support v) :
    mass H (C e-a) ≤ 100 * (∑ y ∈ (support e).erase v, mass H (P y-a)) := by
  obtain ⟨j,b⟩ := mem_filter.mp he
  have pair : ((support e).erase v).card = 2 := by
    have := card_erase_add_one b
    have := D.three e j
    omega
  obtain ⟨x,y,ne,q⟩ := card_eq_two.mp pair
  have uv : ∀ u ∈ ({x,y} : Finset α), u ∈ support e := by
    intro u z
    rw [←q] at z
    exact (mem_erase.mp z).2
  have x0 := uv x (by simp)
  have y0 := uv y (by simp)
  rw [q,sum_pair ne]
  exact mass.center H (fun m => ne (A.vertices (D.ground _ j x0)
    (D.ground _ j y0) (sub_left_inj.mp m))) ((A.hit e j x x0).shift a)
      ((A.hit e j y y0).shift a)

theorem recover (H : Height F) (a : F × F) (v : α)
    (e : β) (he : e ∈ star K support v) (j : β) (hj : j ∈ star K support v) (ne : e ≠ j) :
    mass H (P v-a) ≤ 10000 * ((∑ y ∈ (support e).erase v, mass H (P y-a)) +
      ∑ y ∈ (support j).erase v, mass H (P y-a)) := by
  obtain ⟨p,u⟩ := mem_filter.mp he
  obtain ⟨q,t⟩ := mem_filter.mp hj
  have f : C e-a ≠ C j-a := fun m => ne (A.centers p q (sub_left_inj.mp m))
  have c := mass.center H f ((A.hit e p v u).shift a).symm ((A.hit j q v t).shift a).symm
  linarith only [c,A.against D H a v e he,A.against D H a v j hj]

theorem vertex (H : Height F) : ∃ v ∈ W, ∀ x ∈ W,
    γ^3 * (W.card : ℝ)^2 * mass H (P x-P v) ≤
      40000 * (15*γ+12) * ∑ e ∈ K, cost H P C support e := by
  apply D.gauge (fun v x => mass H (P x-P v)) (cost H P C support)
  · exact fun _ _ _ _ => mass.nn _ _
  · exact fun _ _ => mul_nonneg (by norm_num) (sum_nonneg fun _ _ => mass.nn _ _)
  · intro v _
    rw [sub_self,mass.zero]
  · intro v _ e _ x hx y hy
    apply (mass.bound H _ _ _ (C e)).trans
    unfold cost
    rw [two_mul]
    exact add_le_add (single_le_sum (fun i _ => mass.nn H (P i-C e)) hx)
      (single_le_sum (fun i _ => mass.nn H (P i-C e)) hy)
  · exact fun v _ x _ => A.recover D H (P v) x

theorem atCenter (H : Height F) (a : F × F) {B : ℝ}
    (limit : ∀ v ∈ W, mass H (P v-a) ≤ B) (e : β) (he : e ∈ K) :
    mass H (C e-a) ≤ 200*B := by
  have m := D.three e he
  obtain ⟨v,t⟩ := card_pos.mp (show 0 < (support e).card by omega)
  have r := A.against D H a v e (mem_filter.mpr ⟨he,t⟩)
  have b := sum_le_sum (s:=(support e).erase v)
    (fun i z => limit i (D.ground e he (mem_erase.mp z).2))
  have s : ((support e).erase v).card=2 := by
    have := card_erase_add_one t;omega
  rw [sum_const,nsmul_eq_mul,s] at b
  norm_num at b
  linarith only [r,b]

end Physical


end Erdos104.A0


namespace Erdos104.A0
open Finset Erdos104C4 CapScaleVal101 CapVal101 WithZero
variable {F ι : Type} [Field F] {U : ι → Valuation F ℤᵐ⁰} {Z : Finset ι}
noncomputable section

def ν (U : ι → Valuation F ℤᵐ⁰) (p : ι) (x : F) : ℝ := ((place (U p)).ord x : ℝ)
def localPole (U : ι → Valuation F ℤᵐ⁰) (p : ι) (x : F) : ℝ := max (-ν U p x) 0
def hh (D : Principal U) (x : F) := ∑ p ∈ D.domain x, localPole U p x

theorem ord_zero (w:Valuation F ℤᵐ⁰) : (place w).ord 0=0 := by simp

theorem ord_keep (D : Principal U) (x:F) (p:ι) (o:p∉D.domain x) :
    (place (U p)).ord x = 0 := by
  by_cases z:x=0
  · subst x; exact ord_zero _
  exact (ord_zero_iff _ z).mpr (D.outside z p o)

theorem hh_support (D : Principal U) (x:F)
    (o:∀p∉Z,(place (U p)).ord x=0) : hh D x = ∑p∈Z,localPole U p x := by
  classical
  have off (p:ι) (e:(place (U p)).ord x=0) : localPole U p x=0 := by
    unfold localPole ν
    rw [e]
    simp
  exact (sum_subset (show D.domain x ⊆ D.domain x ∪ Z from subset_union_left)
    (f:=fun p=>localPole U p x) (fun p _ h=>off p (ord_keep D x p h))).trans
    (sum_subset (show Z ⊆ D.domain x ∪ Z from subset_union_right)
      (f:=fun p=>localPole U p x) (fun p _ h=>off p (o p h))).symm

theorem ν_add (p:ι) {x y:F} (a:x≠0) (b:y≠0) :
    ν U p (x*y)=ν U p x+ν U p y := by
  unfold ν
  rw [(place (U p)).prod x y a b,Int.cast_add]

theorem ν_inv (p:ι) (x:F) : ν U p x⁻¹ = -ν U p x := by
  unfold ν
  simp [ord_place,log_inv]

theorem hh_size (D : Principal U) (x : F) :
    hh D x = (sizeH D.divisors x:ℝ) := by
  classical
  change hh D x = (((D.domain x).toList.map (fun p => debt (place (U p)) x)).sum : ℕ)
  rw [←List.sum_toFinset _ (Finset.nodup_toList _),Finset.toList_toFinset,Nat.cast_sum]
  apply sum_congr rfl
  intro p _
  by_cases a : x=0
  · subst x
    simp [localPole,ν,debt]
  · simp only [localPole,ν,debt,if_neg a,pole]
    rw [←Int.cast_natCast,Int.ofNat_toNat,Int.cast_max,Int.cast_neg,Int.cast_zero]

theorem hh_nn (D:Principal U) (x:F) : 0≤hh D x := by
  rw [hh_size];exact Nat.cast_nonneg _

theorem hh_inv (D : Principal U) (x : F) : hh D x⁻¹ = hh D x := by
  have low (z:F) : sizeH D.divisors z⁻¹≤sizeH D.divisors z := by
    by_cases e:z=0
    · simp [e]
    have t:=sizeH_solve D.divisors e (inv_mul_cancel₀ e)
    simpa using t
  rw [hh_size,hh_size]
  exact_mod_cast Nat.le_antisymm (low x) (by simpa using low (x⁻¹))

theorem hh_sq (D : Principal U) (x : F) : hh D (x*x) = 2 * hh D x := by
  by_cases e:x=0
  · simp [e,hh_size]
  have q (p:ι) (hp:p∉D.domain x) : (place (U p)).ord (x*x)=0 := by
    rw [(place (U p)).prod x x e e,ord_keep D x p hp,zero_add]
  rw [hh_support D _ q,show hh D x=∑p∈D.domain x,localPole U p x from rfl,mul_sum]
  refine sum_congr rfl fun p _ => ?_
  unfold localPole
  rw [ν_add p e e]
  by_cases h:0≤ν U p x
  · rw [max_eq_right (by linarith : -(ν U p x+ν U p x)≤0),max_eq_right (neg_nonpos.mpr h),mul_zero]
  rw [max_eq_left (by linarith : 0≤ -(ν U p x+ν U p x)),
    max_eq_left (by linarith : 0≤ -ν U p x)]
  ring

theorem hh_plus (D:Principal U) (x y:F) : hh D (x+y)≤hh D x + hh D y := by
  rw [hh_size,hh_size,hh_size]
  exact_mod_cast sizeH_add D.divisors x y

theorem hh_sub (D:Principal U) (x y:F) : hh D (x-y)≤hh D x + hh D y := by
  rw [hh_size,hh_size,hh_size]
  exact_mod_cast sizeH_sub D.divisors x y

theorem hh_mul (D:Principal U) (x y:F) : hh D (x*y)≤hh D x + hh D y := by
  rw [hh_size,hh_size,hh_size]
  exact_mod_cast sizeH_mul D.divisors x y

def budget (D : Principal U) : Height F where
  h := hh D
  nn := hh_nn D
  sub := hh_sub D
  add := hh_plus D
  mul := hh_mul D
  div x y := by rw [div_eq_mul_inv,←hh_inv D y]; exact hh_mul D x y⁻¹
  inv := hh_inv D
  sq := hh_sq D
  one := by rw [hh_size,sizeH_one,Nat.cast_zero]

end
end Erdos104.A0


namespace Erdos104.A0
open Finset Erdos104C4 CapScaleVal101 CapVal101 WithZero
variable {F ι : Type} [Field F] {U : ι → Valuation F ℤᵐ⁰} {Z : Finset ι}
noncomputable section

open Erdos104.Poincare
variable {α β : Type} [DecidableEq α] {K : Finset β} {W : Finset α} {support : β → Finset α}
  {P : α → F × F} {C : β → F × F} {γ : ℝ} {m : ι → ℤ}

def radius (U : ι → Valuation F ℤᵐ⁰) (Z : Finset ι) (m : ι → ℤ) (x : F) :=
  ∑ p ∈ Z, |ν U p x - (m p : ℝ)|

theorem hh_ratio (D : Principal U) {x y : F} (a : x≠0) (b : y≠0)
    (o : ∀ p ∉ Z, (place (U p)).ord x = 0)
    (q : ∀ p ∉ Z, (place (U p)).ord y = 0) :
    hh D (x / y) ≤ radius U Z m x + radius U Z m y := by
  have t : ∀ p, ν U p (x/y) = ν U p x - ν U p y := by
    intro p
    rw [div_eq_mul_inv,ν_add p a (inv_ne_zero b),ν_inv,sub_eq_add_neg]
  have d : ∀ p ∉ Z, (place (U p)).ord (x/y) = 0 := by
    intro p h
    have e := t p
    simp only [ν,o p h,q p h,Int.cast_zero,sub_zero] at e
    exact_mod_cast e
  rw [hh_support D _ d,radius,radius,←sum_add_distrib]
  apply sum_le_sum
  intro p _
  unfold localPole
  rw [t]
  apply max_le
  · linarith only [neg_le_abs (ν U p x - (m p:ℝ)),le_abs_self (ν U p y-(m p:ℝ))]
  · exact add_nonneg (abs_nonneg _) (abs_nonneg _)

def turn (a : F) (z : F × F) := (z.1/a,z.2*a)
def placeAt (a : F) (o z : F × F) := turn a z - turn a o

theorem unit.nz {p c : F × F} (h : unit p c) : p.1-c.1 ≠ 0 :=
  left_ne_zero_of_mul_eq_one h

theorem turn.injective {a : F} (ha : a≠0) : Function.Injective (turn a) := by
  intro p q h
  have f : p.1/a = q.1/a := congrArg Prod.fst h
  have g : p.2*a = q.2*a := congrArg Prod.snd h
  exact Prod.ext ((div_left_inj' ha).mp f) (mul_right_cancel₀ ha g)

theorem unit.turn {p c : F × F} (h : unit p c) {a : F} (ha : a≠0) :
    unit (turn a p) (turn a c) := by
  unfold unit Erdos104.A0.turn
  dsimp
  rw [←sub_div,←sub_mul]
  field_simp
  exact h

omit [DecidableEq α] in
theorem Physical.rotate (A : Physical K support W P C) {a : F} (ha : a≠0) :
    Physical K support W (turn a ∘ P) (turn a ∘ C) where
  vertices := fun _ h _ g e => A.vertices h g (turn.injective ha e)
  centers := fun _ h _ g e => A.centers h g (turn.injective ha e)
  hit := fun _ r _ s => (A.hit _ r _ s).turn ha

omit [DecidableEq α] in
theorem Physical.shift (A : Physical K support W P C) (a : F × F) :
    Physical K support W (fun x => P x - a) (fun e => C e - a) where
  vertices := fun _ h _ g e => A.vertices h g (sub_left_inj.mp e)
  centers := fun _ h _ g e => A.centers h g (sub_left_inj.mp e)
  hit := fun _ r _ s => (A.hit _ r _ s).shift a

theorem mass.jump (D : Principal U) {p c : F × F} (h : unit p c)
    {a : F} (ha : a≠0) :
    mass (budget D) (turn a p - turn a c) = 2 * hh D ((p.1-c.1)/a) := by
  have u := h.turn ha
  have t := eq_inv_of_mul_eq_one_right u
  have x : (turn a p).1-(turn a c).1=(p.1-c.1)/a := (sub_div _ _ _).symm
  change hh D ((turn a p).1-(turn a c).1)+hh D ((turn a p).2-(turn a c).2) = _
  rw [t,x,hh_inv,two_mul]

def jump (P : α → F × F) (C : β → F × F) (e : β) (v : α) :=
  (P v).1-(C e).1

def total (U : ι → Valuation F ℤᵐ⁰) (Z : Finset ι) (m : ι → ℤ)
    (P : α → F × F) (C : β → F × F) (K : Finset β) (support : β → Finset α) :=
  ∑ e ∈ K, ∑ v ∈ support e, radius U Z m (jump P C e v)

def scale (U : ι → Valuation F ℤᵐ⁰) (Z : Finset ι) (m : ι → ℤ)
    (P : α → F × F) (C : β → F × F) (K : Finset β) (support : β → Finset α) :=
  total U Z m P C K support / (3*K.card : ℝ)

def Covers (U : ι → Valuation F ℤᵐ⁰) (Z : Finset ι) (P : α → F × F) (C : β → F × F)
    (K : Finset β) (support : β → Finset α) :=
  ∀ e ∈ K, ∀ v ∈ support e, ∀ p ∉ Z, (place (U p)).ord (jump P C e v) = 0

theorem Design.links (D : Design K support W γ) : K.Nonempty := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<W.card by exact_mod_cast D.size)
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < (star K support x).card by
    exact_mod_cast (lt_trans zero_lt_one (D.large.trans_le (D.dense x hx))))
  exact ⟨e,(mem_filter.mp he).1⟩

theorem Design.control (D : Design K support W γ) :
    (3:ℝ)*K.card ≤ (W.card:ℝ)^2 := by
  have r := card_le_card (directed_sub D.ground)
  rw [card_directed D.three D.unique,card_product] at r
  exact_mod_cast (show 3 * K.card ≤ W.card^2 by rw [sq];omega)

theorem origins (D : Design K support W γ) (U : ι → Valuation F ℤᵐ⁰) (Z : Finset ι)
    (m : ι → ℤ) (P : α → F × F) (C : β → F × F) :
    ∃ e ∈ K, ∃ v ∈ support e, radius U Z m (jump P C e v) ≤ scale U Z m P C K support := by
  let B := K.sigma (fun e => support e)
  let f := fun j : (_ : β) × α => radius U Z m (jump P C j.1 j.2)
  have k : B.card = 3*K.card := by
    rw [show B=K.sigma (fun e => support e) by rfl,card_sigma]
    calc
      _ = ∑ _ ∈ K, 3 := sum_congr rfl D.three
      _ = _ := by simp [Nat.mul_comm]
  have ne : B.Nonempty := card_pos.mp (by rw [k]; exact Nat.mul_pos (by decide) (card_pos.mpr D.links))
  obtain ⟨⟨e,v⟩,h,g⟩ := exists_min_image B f ne
  obtain ⟨x,y⟩ := mem_sigma.mp h
  refine ⟨e,x,v,y,?_⟩
  have a := sum_le_sum g
  rw [sum_const,nsmul_eq_mul,k,sum_sigma] at a
  push_cast at a
  have r : (0:ℝ)<K.card := by exact_mod_cast card_pos.mpr D.links
  exact (le_div_iff₀' (by positivity : (0:ℝ)<3*K.card)).mpr a

end

end Erdos104.A0


namespace Erdos104.A0
open Finset Erdos104C4 CapScaleVal101 CapVal101 WithZero
variable {F ι : Type} [Field F] {U : ι → Valuation F ℤᵐ⁰} {Z : Finset ι}
noncomputable section

open Erdos104.Poincare
variable {α β : Type} [DecidableEq α] {K : Finset β} {W : Finset α} {support : β → Finset α}
  {P : α → F × F} {C : β → F × F} {γ : ℝ} {m : ι → ℤ}

omit [DecidableEq α] in
theorem total_eq (k : K.Nonempty) : (3:ℝ)*K.card * scale U Z m P C K support =
    total U Z m P C K support := by
  have h : (0:ℝ)<K.card := by exact_mod_cast card_pos.mpr k
  exact mul_div_cancel₀ _ (by positivity : (3:ℝ)*K.card≠0)

omit [DecidableEq α] in
theorem scale_nn : 0 ≤ scale U Z m P C K support :=
  div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)
    (by positivity)

theorem cost_total (A : Physical K support W P C) (D : Design K support W γ)
    (pr : Principal U) (cov : Covers U Z P C K support)
    {e : β} {v : α} (he : e∈K) (hv : v∈support e)
    (h : radius U Z m (jump P C e v) ≤ scale U Z m P C K support) :
    (∑ j ∈ K, cost (budget pr) (turn (jump P C e v) ∘ P) (turn (jump P C e v) ∘ C) support j)
      ≤ 8 * ((W.card : ℝ)^2 * scale U Z m P C K support) := by
  let S := scale U Z m P C K support
  let a := jump P C e v
  let f := fun j x => radius U Z m (jump P C j x)
  have ha : a≠0 := (A.hit _ he _ hv).nz
  have link : ∀ j∈K, cost (budget pr) (turn a ∘ P) (turn a ∘ C) support j ≤
      4 * ((∑ x ∈ support j, f j x) + 3*S) := by
    intro j hj
    have b (x) (hx:x∈support j) :
        mass (budget pr) (turn a (P x)-turn a (C j)) ≤ 2 * (f j x+S) := by
      rw [mass.jump pr (A.hit j hj x hx) ha]
      exact mul_le_mul_of_nonneg_left ((hh_ratio (m:=m) pr (A.hit j hj x hx).nz ha
        (cov j hj x hx) (cov e he v hv)).trans (add_le_add le_rfl h)) (by norm_num)
    have t := sum_le_sum b
    rw [←mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,D.three j hj] at t
    push_cast at t
    simp only [cost,Function.comp_apply]
    linarith only [t]
  have t := sum_le_sum link
  rw [←mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at t
  have eq : 3 * (K.card:ℝ) * S = (∑ j ∈ K, ∑ x ∈ support j, f j x) := total_eq D.links
  change _ ≤ 8 * (_ * S)
  linarith only [t,eq,mul_le_mul_of_nonneg_right D.control
    (show 0≤S from scale_nn)]

def factor (γ : ℝ) := 320000 * (15*γ+12) / γ^3

theorem normalize [CharZero F] (A : Physical K support W P C) (D : Design K support W γ)
    (pr : Principal U) (cov : Covers U Z P C K support) (m : ι → ℤ) :
    let S := scale U Z m P C K support
    ∃ e ∈ K, ∃ x ∈ support e, ∃ v ∈ W,
      let a := jump P C e x
      let T := placeAt a (P v)
      a≠0 ∧ radius U Z m a ≤ S ∧ Physical K support W (T ∘ P) (T ∘ C) ∧
        (∀ y ∈ W, mass (budget pr) (T (P y)) ≤ factor γ * S) ∧
        (∀ j ∈ K, mass (budget pr) (T (C j)) ≤ 200*(factor γ * S)) := by
  intro S
  obtain ⟨e,he,x,hx,l⟩ := origins D U Z m P C
  let a := jump P C e x
  have nz : a≠0 := (A.hit _ he _ hx).nz
  let T := turn a
  have t := A.rotate nz
  obtain ⟨v,hv,f⟩ := t.vertex D (budget pr)
  refine ⟨e,he,x,hx,v,hv,nz,l,t.shift (T (P v)),?_⟩
  have b : ∀ y ∈ W, mass (budget pr) (T (P y)-T (P v)) ≤ factor γ * S := by
    intro y hy
    have c := D.pos
    have w := D.size
    have z := mul_le_mul_of_nonneg_left (cost_total A D pr cov he hx l)
      (show 0 ≤ 40000 * (15*γ+12) by positivity)
    have r : γ^3 * (W.card:ℝ)^2 * mass (budget pr) (T (P y)-T (P v)) ≤
        40000 * (15 * γ + 12) * (8 * ((W.card:ℝ)^2 * S)) := (f y hy).trans z
    apply le_of_mul_le_mul_left _ (show 0 < γ^3 * (W.card:ℝ)^2 by positivity)
    exact r.trans_eq (by unfold factor;field_simp;ring)
  exact ⟨b,t.atCenter D (budget pr) (T (P v)) b⟩

end

end Erdos104.A0

#print axioms Erdos104.A0.normalize
