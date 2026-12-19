import D2Thick104
import D2Flight104

/-! Uniform width of crowded layers. -/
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


variable {a : ℝ} {x : Y → Pt K} {p : ℕ}
def crowd (s : Steps L w S 0) (v : P → LocalOrder K) (x : Y → Pt K)
    (V : Finset Y) (a : ℝ) (i : I) :=
  ∃ c : K, 2*a ≤ ((V.filter fun y => high (stage s v i) (th s i) ((x y).1-c)).card : ℝ)

theorem crowded (s : Steps L w S 0) (pr : productBound S v) (hd : 0≤D)
    (bound : V.card ≤ n) (ha : 4 ≤ a)
    (sep : Function.Injective (fun y => (x y).1)) (fee : ∀ y, cap S v D (x y)) :
    mass L w (crowd s v x V a) ≤ 2000*((n:ℝ)/a)^2 * D := by
  let z (y) := (x y).1
  let bank := (V ×ˢ V).filter (distinct z)
  let hit (i) (u : Y × Y) := high (stage s v i) (th s i) (z u.1-z u.2)
  have paid (u) (hu : u∈bank) : mass L w (fun i => hit i u) ≤ 2000*D := by
    have nz : z u.1-z u.2 ≠ 0 :=
      sub_ne_zero.mpr (fun e => (mem_filter.mp hu).2 (congrArg (fun r : K => r^2) e))
    refine (mass_mono s.pos ?_).trans ((feeHigh s pr
      ((fee u.1).left.sub (fee u.2).left) nz).trans_eq (by ring))
    exact fun _ _ h => not_not.mpr h
  have count (i) (_ : i∈L) (h : crowd s v x V a i) :
      a^2 ≤ ((bank.filter (hit i)).card:ℝ) := by
    obtain ⟨c,e⟩ := h
    let B := V.filter fun y => high (stage s v i) (th s i) (z y-c)
    have m := many B z (fun _ _ _ _ e => sep e) (show 8 ≤ 2*a by linarith)
      (show 3*(2*a)/4 ≤ (B.card:ℝ) by
        refine le_trans ?_ e
        linarith)
    rw [show (2*a)^2/4=a^2 by ring] at m
    refine m.trans (Nat.cast_le.mpr (card_le_card ?_))
    intro u hu
    obtain ⟨b,g⟩ := mem_filter.mp hu
    obtain ⟨y,t⟩ := mem_product.mp b
    obtain ⟨y,hx⟩ := mem_filter.mp y
    obtain ⟨t,hy⟩ := mem_filter.mp t
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨y,t⟩,g⟩,by
      simpa only [sub_sub_sub_cancel_right] using diff hx hy⟩
  have bnd : bank.card ≤ n*n :=
    (card_filter_le _ _).trans ((card_product _ _).le.trans (Nat.mul_le_mul bound bound))
  have pa : 0 < a := by linarith
  refine le_of_mul_le_mul_left ?_ (show 0 < a^2 by positivity)
  refine (weighted s.pos bank hit _ paid count).trans ?_
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr bnd)
    (show (0:ℝ) ≤ 2000*D by positivity)).trans_eq ?_
  push_cast
  field_simp

def countHot (s : Steps L w S 0) (v : P → LocalOrder K) (k : ℕ)
    (f : Y → Local.Tower K) (V : Finset Y) (i : I) :=
  (V.filter fun y => ¬cold s v k i (f y)).card

def allowance (k : ℕ) (C : ℝ) := 8000*k*C

theorem damage (s : Steps L w S 0) (f : Y → Local.Tower K)
    (fee : ∀ y, Local.CostCap k S v (C*D) (f y)) (y : Y) :
    mass L w (fun i => ¬cold s v k i (f y)) ≤ allowance k C*D := by
  have g := Local.damage_bound (s:=s) (fun _ => 0)
    (fun i hi => by simpa using s.shiftPos i hi) s.loss (f y) (fee y) false
  exact g.trans_eq (by unfold allowance;ring)

theorem burn (s : Steps L w S 0) (hd : 0≤D) (hc : 0≤C)
    (bound : V.card ≤ n) (ha : 0 < a)
    (f : Y → Local.Tower K) (fee : ∀ y, Local.CostCap k S v (C*D) (f y)) :
    mass L w (fun i => a ≤ (countHot s v k f V i:ℝ)) ≤ ((n:ℝ)/a)*allowance k C*D := by
  apply le_of_mul_le_mul_left _ ha
  refine (weighted (a:=a) s.pos V (fun i y => ¬cold s v k i (f y))
    (fun i => a ≤ (countHot s v k f V i : ℝ)) (fun y _ => damage s f fee y) ?_).trans ?_
  · intro i _ hi
    unfold countHot at hi
    convert! hi using 1
    apply congrArg (fun t : Finset Y => (t.card : ℝ))
    ext y
    simp
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr bound)
    (show 0≤allowance k C*D by unfold allowance;positivity)).trans_eq (by field_simp)

def coarse (s : Steps L w S 0) (v : P → LocalOrder K) (f : Local.Fieldwork k H K)
    (U : Finset X) (V : Finset Y) (W : Finset Z) (a : ℝ) (i : I) :=
  a ≤ (countHot s v k f.q V i : ℝ) ∨ a ≤ (countHot s v k f.r W i : ℝ) ∨
  full s v (fun y => (f.q y).pos) V a i ∨ full s v (fun z => (f.r z).pos) W a i ∨
  crowd s v (fun x => (f.p x).pos) U a i ∨ crowd s v (fun y => (f.q y).pos) V a i ∨
  crowd s v (fun z => (f.r z).pos) W a i

theorem orPrice (pos : ∀ i∈L, 0≤w i) {A B : I → Prop}
    (h : mass L w A ≤ D) (g : mass L w B ≤ C) :
    mass L w (fun i => A i ∨ B i) ≤ D+C := by
  rw [mass_or]
  exact add_le_add h ((mass_mono pos (fun _ _ h => h.1)).trans g)

def width (k p : ℕ) (C : ℝ) := 2*p*allowance k C + 144*(p:ℝ)^3 + 6000*(p:ℝ)^2

theorem coarseWidth [CharZero F] (s : Steps L w S 0) (pr : productBound S v)
    (hp : ∀ i∈L, 0 < s.h i)
    (T : Table J sl n) (rates : Local.Rates f S v D (C*D))
    (hd : 0≤D) (hc : 0≤C) (pp : 0<p) (na : 4 ≤ a) (hpa : p*a = (n:ℝ))
    (φ : K →+* F) (lx : ∀ x, (φ (f.p x).pos.1, φ (f.p x).pos.2)=J.p x)
    (ly : ∀ y, (φ (f.q y).pos.1, φ (f.q y).pos.2)=J.q y)
    (lz : ∀ z, (φ (f.r z).pos.1, φ (f.r z).pos.2)=J.r z)
    (cy : Erdos104D1.Clear V J.q 6 p n) (cz : Erdos104D1.Clear W J.r 6 p n)
    (U : Finset X) :
    mass L w (coarse s v f U V W a) ≤ width k p C*D := by
  have inj {Q : Type} {x : Q → Local.Tower K} {j : Q → Pt F}
      (link : ∀ y, (φ (x y).pos.1, φ (x y).pos.2)=j y)
      (sep : Function.Injective (fun y => Strata.coord true (j y))) :
      Function.Injective (fun y => (x y).pos.1) := by
    intro u w e
    apply sep
    change (j u).1 = (j w).1
    rw [←link u,←link w]
    exact congrArg φ e
  have apart {Q : Type} {z : Q → Pt F} (sep : ∀ b,
      Function.Injective (fun y => Strata.coord b (z y))) :
      ∀ x y, x ≠ y → Triad.disc (z x) (z y) ≠ 0 :=
    fun _ _ h => mul_ne_zero (sub_ne_zero.mpr ((sep true).ne h))
      (sub_ne_zero.mpr ((sep false).ne h))
  have ha : 0<a := by linarith
  have us := labels_finset T.xs U
  have vs := labels_finset T.ys V
  have ws := labels_finset T.zs W
  have g := orPrice s.pos (burn s hd hc vs ha f.q rates.mid)
    (orPrice s.pos (burn s hd hc ws ha f.r rates.right)
    (orPrice s.pos (thick s pr hp hd vs cy pp hpa.ge (by linarith : 1 ≤ a) (apart T.sep.q)
      φ ly rates.second)
    (orPrice s.pos (thick s pr hp hd ws cz pp hpa.ge (by linarith : 1 ≤ a) (apart T.sep.r)
      φ lz rates.third)
    (orPrice s.pos (crowded s pr hd us na (inj lx (T.sep.p true)) rates.first)
    (orPrice s.pos (crowded s pr hd vs na (inj ly (T.sep.q true)) rates.second)
     (crowded s pr hd ws na (inj lz (T.sep.r true)) rates.third))))))
  refine g.trans_eq ?_
  have e : (n:ℝ)/a = p := (div_eq_iff ha.ne').mpr hpa.symm
  simp only [e,width]
  ring

end
end Erdos104C4.FourEdge
