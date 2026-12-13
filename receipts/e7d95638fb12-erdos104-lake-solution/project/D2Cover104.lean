import D2Caps104
import D1Active104

/-! D2. Exact inclusion of each sparse near-diameter record in a priced
layer, a high pole, an endpoint fee, a two-coordinate contact, a flat
derivative bill or a simultaneous three-star term. -/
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
variable {U : Finset X} {i : I} {a e β : ℝ} {r : ℕ}
    {E : I → X → Y → Z → Prop}

def close4 (s : Steps L w S 0) (v : P → LocalOrder K) (f : Local.Fieldwork k H K)
    (m : ℕ) (i : I) (x : X) (y : Y) (z : Z) :=
  H x y z ∧ high (stage s v i) (m*s.h i) (Triad.disc (f.q y).pos (f.r z).pos-4)

def still (s : Steps L w S 0) (v : P → LocalOrder K) (f : Local.Fieldwork k H K)
    (i : I) (y : Y) (z : Z) :=
  Erdos104D1.incident (stage s v i) (s.h i/10) (f.q y) (f.r z)

def tiny (L : Finset I) (U : Finset X) (V : Finset Y) (W : Finset Z)
    (E : I → X → Y → Z → Prop) (β : ℝ) (n : ℕ) :=
  ∀ i∈L, (∑ x∈U, (((V ×ˢ W).filter fun a => E i x a.1 a.2).card:ℝ)) ≤ β*n^2

theorem coldCost (s : Steps L w S 0) (h : tiny L U V W E β n)
    (b : I → Prop) (cost : mass L w b ≤ C*D)
    (hb : 0≤β) (hd : 0≤D) (hβ : β*C ≤ e) :
    bill L w U V W (fun i x y z => E i x y z ∧ b i) ≤ e*n^2*D := by
  rw [bill_star]
  calc
    _ ≤ ∑ i∈L, (if b i then w i else 0) * (β*n^2) := by
      apply sum_le_sum
      intro i hi
      by_cases u : b i
      · simpa only [u,and_true,if_true] using
          mul_le_mul_of_nonneg_left (h i hi) (s.pos i hi)
      simp [u]
    _ = mass L w b * (β*n^2) := by rw [mass,sum_mul]
    _ ≤ C*D * (β*n^2) := mul_le_mul_of_nonneg_right cost (by positivity)
    _ = β*C*((n:ℝ)^2*D) := by ring
    _ ≤ _ := by rw [mul_assoc e];exact mul_le_mul_of_nonneg_right hβ (by positivity)

theorem highCost (s : Steps L w S 0) (pr : productBound S v)
    (T : Table J sl n) (o : D2.Off J) (g : Local.Base ev f J)
    (cost : Local.Rates f S v D C) (hd : 0≤D) (he : 0<e) (hm : 4 ≤ (m:ℝ)*e) :
    bill L w U V W (close4 s v f m) ≤ e*n^2*D := by
  have pm : 0<(m:ℝ) := pos_of_mul_pos_left (by linarith : 0 < (m:ℝ)*e) he.le
  have unit (p) : (v p).filter.high 0 4 := by simpa using nat_high (v p).filter 4
  have raw (y z) :
      Toll S v (4*D) (Triad.disc (f.q y).pos (f.r z).pos-4) := by
    rw [show 4*D=(D+D+(D+D))+0 by ring]
    exact (((cost.second y).left.sub (cost.third z).left).mul
      ((cost.second y).right.sub (cost.third z).right)).sub (Toll.constant v 4 unit)
  have each (y z) : fee L w (proj (close4 s v f m)) y z ≤ e*D := by
    by_cases d : ∃ x, H x y z
    · obtain ⟨x,h⟩ := d
      apply le_of_mul_le_mul_left _ pm
      rw [←mul_assoc]
      exact (Toll.price pr s (fun i => proj (close4 s v f m) i y z) (raw y z) (offset_ne (a:=(y,z)) o g h)
        pm.le (fun _ _ u => let ⟨_,_,r⟩ := u; r)).trans (mul_le_mul_of_nonneg_right hm hd)
    have t : ∀ i, ¬proj (close4 s v f m) i y z := fun i u =>
      let ⟨x,b,_⟩ := u; d ⟨x,b⟩
    simpa only [fee,mass,t,if_false,sum_const_zero] using (show 0 ≤ e*D by positivity)
  apply activeBill T.lat s.pos (fun _ _ _ _ _ h => h.1)
  calc
    _ ≤ ∑ _y∈V, ∑ _z∈W, e*D := sum_le_sum
      (fun y _ => sum_le_sum (fun z _ => each y z))
    _ = (V.card:ℝ)*W.card*(e*D) := by simp only [sum_const,nsmul_eq_mul,mul_assoc]
    _ ≤ (n:ℝ)*n*(e*D) := mul_le_mul_of_nonneg_right
      (mul_le_mul (Nat.cast_le.mpr (labels_finset T.ys V))
        (Nat.cast_le.mpr (labels_finset T.zs W)) (by positivity) (by positivity)) (by positivity)
    _ = _ := by ring

theorem realContact (s : Steps L w S 0) (hd : 0<D)
    {b : Y → Local.Tower K} {d : Z → Local.Tower K} {q : Y → Pt F} {u : Z → Pt F}
    (first : ∀ y, Local.Sample ev (b y).pos (q y))
    (second : ∀ z, Local.Sample ev (d z).pos (u z))
    (left : ∀ y, cap S v D (b y).pos) (right : ∀ z, cap S v D (d z).pos) :
    ∃ g : Steps L w S D, Nonempty (Sheet g v ev (meets s v b d) q u) := by
  choose r h p using first
  choose t j a using second
  refine ⟨{s with loss := s.loss.trans hd.le},⟨⟨r,t,p,a,fun y => by rw [h]; exact left y,
    fun z => by rw [j]; exact right z,?_⟩⟩⟩
  intro i hi y z m
  rw [h,j]
  have le : th s i-s.shift (s.place i) ≤ th s i :=
    sub_le_self _ (s.shiftPos _ (s.here _ hi))
  exact ⟨(stage s v i).filter.down le m.1,(stage s v i).filter.down le m.2⟩

theorem strictHigh {u : LocalOrder K} {x : K} {a b : ℝ} (e : a<b) (t : high u b x) :
    u.inside a x := t.imp id (fun h => e.trans_le h)

theorem discard {x y : Local.Tower K} {j : Fin 4}
    (b : Cusp.both (stage s v i) 0 (th s i) (jet x j) (jet y j)) :
    fine (stage s v i).filter (th s i) (x.pos-y.pos) := by
  rw [Cusp.both,zero_add,neg_zero,zero_add] at b
  exact b

theorem splitCase (T : Table J sl n) (hp : 0<s.h i)
    (ta : 8*a ≤ δ*n) (deg : ∀ x, δ*n ≤ (edges H x V W).card)
    (x y z) (h : H x y z)
    (lo : high (stage s v i) (2*s.h i) (Triad.disc (f.q y).pos (f.r z).pos-4))
    (ha : ¬coarse s v f U V W a i) (hi : ¬close4 s v f m i x y z)
    (qy : cold s v k i (f.q y)) (rz : cold s v k i (f.r z))
    (qp : ¬meets s v f.p f.q i x y) (rp : ¬meets s v f.r f.p i z x)
    (live : ¬still s v f i y z) : ∃ j, Fly s v f V W δ n m j i x y z := by
  have move : ∃ j : Fin 4,
      ¬high (stage s v i) (2*th s i) (dv (jet (f.q y) j) (jet (f.r z) j)) := by
    by_contra! u
    apply live
    refine ⟨strictHigh (by linarith : 2*(s.h i/10) < 2*s.h i) lo,?_,?_⟩
    · exact strictHigh (show s.h i/10/100 < 2*th s i by unfold th;linarith) (u 0)
    · exact strictHigh (show s.h i/10/100 < 2*th s i by unfold th;linarith) (u 1)
  obtain ⟨j,l⟩ := move
  refine ⟨j,h,decent T ha ta x (deg x),qy,rz,lo,fun t => hi ⟨h,t⟩,l,
    fun t => qp (discard t),?_⟩
  intro t
  have d := discard t
  apply rp
  have rev : (f.r z).pos-(f.p x).pos = -((f.p x).pos-(f.r z).pos) := (neg_sub ..).symm
  rw [meets,rev]
  exact ⟨(stage s v i).filter.neg d.1,(stage s v i).filter.neg d.2⟩

end
end Erdos104C4.FourEdge
