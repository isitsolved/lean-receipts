import D2Union104

/-! The width and weight are both divided by ten in the flat-derivative
case. No choice of any field or active sample enters the thresholds. -/
namespace Erdos104C4.FourEdge
open Erdos104.OrderDet Cusp Finset UnitCircleNetwork
open UnitCircleNetwork.Chords UnitCircleNetwork.T4 UnitCircleNetwork.T4.QE
noncomputable section
open scoped Classical

variable {K F X Y Z : Type} [Field K] [Field F] {P I : Type*}
    {L : Finset I} {w : I → ℝ} {S : Finset P} {v : P → LocalOrder K}
    {s : Steps L w S 0} {D C δ : ℝ} {H : X → Y → Z → Prop}
    {J : Realization F H} {sl : RealSlice F} {n m k : ℕ}
    {V : Finset Y} {W : Finset Z} {A : Subring K} {ev : A →+* F}
    {f : Local.Fieldwork k H K}


open UnitCircleNetwork.T4.QE.Packets

def deci (w : I → ℝ) : I → ℝ := fun i => w i/10

theorem mass_deci (L : Finset I) (w : I → ℝ) (Q : I → Prop) :
    mass L (deci w) Q = mass L w Q / 10 := by
  rw [mass,mass,sum_div]
  refine sum_congr rfl (fun i _ => ?_)
  by_cases h : Q i <;> simp [h,deci]

def scaled (s : Steps L w S 0) : Steps L (deci w) S 0 where
  place := s.place
  h i := s.h i / 10
  shift := s.shift
  pos i hi := div_nonneg (s.pos _ hi) (by norm_num)
  here := s.here
  width p hp r hr := by
    rw [mass_deci,div_le_iff₀ (by norm_num : (0:ℝ)<10)]
    refine (mass_mono s.pos ?_).trans (s.width p hp (r*10) (by positivity))
    exact fun _ _ h => ⟨h.1,(div_le_iff₀ (by norm_num : (0:ℝ)<10)).mp h.2⟩
  loss := s.loss
  shiftPos := s.shiftPos

theorem total_deci (L : Finset I) (w : I → ℝ) (V : Finset Y) (W : Finset Z)
    (R : I → Y → Z → Prop) :
    total L (deci w) V W R = total L w V W R / 10 := by
  simp only [total,fee,mass_deci,sum_div]

theorem positions {φ : K →+* F} {p : K × K} {x : Pt F}
    (k : Local.Sample (Link.ambient φ) p x) : (φ p.1,φ p.2)=x := by
  obtain ⟨a,rfl,rfl⟩ := k
  rfl

theorem stars_bound (D₀ : Grid.Split sl) [CharZero F] (big : Large F)
    {e : ℝ} (he : 0<e) (d : 0<δ) :
    ∃ k₀ N m : ℕ, 2<k₀ ∧ 4≤(m:ℝ)*e ∧ ∀ k, k₀ ≤ k →
      ∀ {X Y Z : Type} {H : X → Y → Z → Prop} {J : Realization F H} {n : ℕ},
      N ≤ n → Table J sl n → D2.Off J → 8 ≤ δ*n →
      ∀ {K : Type} [Field K] {P I : Type*}
        {L : Finset I} {w : I → ℝ} {S : Finset P} {v : P → LocalOrder K}
        {D C : ℝ} {A : Subring K} {ev : A →+* F} (s : Steps L w S 0)
        (f : Local.Fieldwork k H K),
      0 < D → productBound S v → (∀ t∈S, Erdos104C3.constants (v t)) →
      (∀ i∈L, 0<s.h i) → Local.Base ev f J → Local.Rates f S v D C →
      ∀ (U : Finset X) (V : Finset Y) (W : Finset Z),
      bill L w U V W (fun i x y z => ∃ j, Fly s v f V W δ n m j i x y z)
        ≤ 4*(e*n^2*D) := by
  have cp := capStar_pos δ
  obtain ⟨m₀,N,st⟩ := activeStars D₀ big (div_pos he cp)
  obtain ⟨m₁,h⟩ := exists_nat_gt (4/e)
  let m := max m₀ m₁
  have h₁ : (m₁:ℝ) ≤ m := Nat.cast_le.mpr (le_max_right ..)
  have paid := (div_le_iff₀ he).mp (h.le.trans h₁)
  obtain ⟨k₀,hk,dep⟩ := Local.enough m
  refine ⟨k₀,N,m,hk,paid,?_⟩
  intro k le X Y Z H J n hn t o bn K _ P I L w S v D C A ev s f hd pr u hp g c U V W
  have depth : Erdos104C3.Large m k :=
    ⟨dep.1.trans_le le,dep.2.trans_le (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le)
      (by unfold Erdos104C3.inner;positivity))⟩
  have pay := flight (V:=V) (W:=W) s pr hp u t o g c depth (hk.trans_le le) hd.le d bn
  have h₀ : m₀ ≤ m := le_max_left ..
  refine (bill_any s.pos (Fly s v f V W δ n m)).trans
    ((sum_le_sum (s:=univ) (fun j _ => st h₀ hn t o s.pos U V W
      (Fly s v f V W δ n m j) (pay.ok j) (show 0 ≤ capStar δ*D by positivity)
      (pay.support j) (pay.cost j))).trans_eq ?_)
  rw [show e / capStar δ * n^2 * (capStar δ*D) = e*n^2*D by field_simp]
  simp

theorem echo_bound [CharZero F] (D₀ : Grid.Split sl) (big : Large F)
    {e : ℝ} (he : 0<e) : ∃ r N : ℕ, 0<r ∧
    ∀ {X Y Z : Type} {H : X → Y → Z → Prop} {J : Realization F H} {n r' : ℕ},
    N ≤ n → r ≤ r' → Table J sl n →
    ∀ {K : Type} [Field K] {P I : Type*}
      {L : Finset I} {w : I → ℝ} {S : Finset P} {v : P → LocalOrder K}
      {D : ℝ} {A : Subring K} {ev : A →+* F} (s : Steps L w S 0)
      (b : Y → Local.Tower K) (d : Z → Local.Tower K),
    0 < D → productBound S v →
    (∀ y, Local.Sample ev (b y).pos (J.q y)) →
    (∀ z, Local.Sample ev (d z).pos (J.r z)) →
    (∀ y, cap S v D (b y).pos) → (∀ z, cap S v D (d z).pos) →
    ∀ (V : Finset Y) (W : Finset Z),
      Echo L w H V W (meets s v b d) r' n (e*n^2*D) := by
  obtain ⟨r,N,hr,g⟩ := pairContact D₀ big he
  refine ⟨r,N,hr,?_⟩
  intro X Y Z H J n r' hn le t K _ P I L w S v D A ev s b d hd pr l h p q V W
  obtain ⟨s',⟨ticket⟩⟩ := realContact (b:=b) (d:=d) s hd l h p q
  intro R act few sub
  exact g (s:=s') hn t hd pr V W R act (few.weak le fun _ _ _ _ => id)
    (ticket.narrow sub)

theorem rates {δ e C : ℝ} (g : 0<δ) (h : 0<e)
    (hc : 0<C) (k r₀ : ℕ) (rr : 0<r₀) :
    ∃ p r : ℕ, ∃ β : ℝ, 0<p ∧ r₀ ≤ r ∧ 0<β ∧ β*width k p C ≤ e ∧
      allowance k C ≤ (r:ℝ)^2*e ∧
      ∀ n : ℕ, 4*p ≤ n → ∃ a : ℝ, 4 ≤ a ∧ p*a = n ∧
        8*a ≤ δ*n ∧ 4*(r:ℝ)^2*a ≤ n := by
  obtain ⟨r₁,hr⟩ := exists_nat_gt (allowance k C/e)
  let r := max r₀ r₁
  obtain ⟨p₁,hp⟩ := exists_nat_gt (8/δ)
  let p := max p₁ (4*r^2)
  have hq : 0<r := rr.trans_le (le_max_left ..)
  have pp : 0<p := lt_of_lt_of_le (by positivity : 0 < 4*r^2) (le_max_right ..)
  have pw : 0 < width k p C := by unfold width allowance;positivity
  refine ⟨p,r,e/width k p C,pp,le_max_left ..,div_pos h pw,(div_mul_cancel₀ e pw.ne').le,?_,?_⟩
  · apply (div_le_iff₀ h).mp
    exact hr.le.trans (by
      exact_mod_cast (show r₁ ≤ r from le_max_right ..).trans
        (Nat.le_self_pow (by decide : 2 ≠ 0) r))
  intro n hn
  have pp' : 0<(p:ℝ) := by positivity
  let a := (n:ℝ)/p
  have pa : 4 ≤ a := (le_div_iff₀ pp').mpr (by exact_mod_cast hn)
  have an : 0≤a := by linarith
  have eq : p*a = (n:ℝ) := by unfold a;field_simp
  have u : (8:ℝ) ≤ p*δ := (div_le_iff₀ g).mp
    (hp.le.trans (Nat.cast_le.mpr (show p₁ ≤ p from le_max_left ..)))
  have j : 4*(r:ℝ)^2 ≤ p := by exact_mod_cast (show 4*r^2 ≤ p from le_max_right ..)
  exact ⟨a,pa,eq,(mul_le_mul_of_nonneg_right u an).trans_eq
    (by rw [←eq];ring),(mul_le_mul_of_nonneg_right j an).trans_eq eq⟩

end
end Erdos104C4.FourEdge
