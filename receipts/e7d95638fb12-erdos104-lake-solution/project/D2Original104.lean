import D2Average104
import C4Slim104

/-! D2 work on genuine incidences only. Radius equations and projection
injectivity give both denominator tests used in the star average. -/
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

abbrev jet (u : Local.Tower K) (j : Fin 4) : Jet K := (u.display false).jet j
abbrev leaf (f : Local.Fieldwork k H K) (j : Fin 4) (x : X) (a : Y×Z) :=
  jet (f.c x a.1 a.2) j
abbrev rootQ (f : Local.Fieldwork k H K) (j : Fin 4) (a : Y×Z) := jet (f.q a.1) j
abbrev rootR (f : Local.Fieldwork k H K) (j : Fin 4) (a : Y×Z) := jet (f.r a.2) j

theorem sameSample {p q : Pt K} {y z : Pt F} (a : Local.Sample ev p y) (b : Local.Sample ev q z)
    (e : p=q) : y=z := by
  obtain ⟨t,rfl,rfl⟩ := a
  obtain ⟨u,rfl,rfl⟩ := b
  have h : t=u := Prod.ext (Subtype.ext (congrArg Prod.fst e)) (Subtype.ext (congrArg Prod.snd e))
  rw [h]

theorem offset_ne (o : D2.Off J) (g : Local.Base ev f J)
    {x : X} {a : Y×Z} (h : H x a.1 a.2) :
    Triad.disc (f.q a.1).pos (f.r a.2).pos - 4 ≠ 0 := by
  intro d
  obtain ⟨q,eq,mq⟩ := g.second a.1
  obtain ⟨r,er,mr⟩ := g.third a.2
  rw [←eq,←er] at d
  have e : Triad.disc q r = 4 := Subtype.ext (by
    change (A.subtype (Triad.disc q r)) = A.subtype 4
    simpa only [Triad.disc,lift,map_ofNat,map_mul,map_sub] using! sub_eq_zero.mp d)
  apply o _ _ _ h
  rw [←mq,←mr]
  simpa only [dist2,Triad.disc,specializeAt,map_ofNat,map_mul,map_sub] using congrArg ev e

theorem orientations (hk : 2 < k) (f : Local.Fieldwork k H K)
    {x : X} {a : Y×Z} (h : H x a.1 a.2) (j : Fin 4) :
    Spoke (jet (f.p x) j) (leaf f j x a) ∧ Spoke (rootQ f j a) (leaf f j x a) ∧
    Spoke (rootR f j a) (leaf f j x a) :=
  ⟨(f.left _ _ _ h).spoke false hk j,(f.mid _ _ _ h).spoke false hk j,
    (f.right _ _ _ h).spoke false hk j⟩

theorem radial_ne (T : Table J sl n) (o : D2.Off J) (g : Local.Base ev f J)
    (hk : 2<k) {x : X} {a : Y×Z} (h : H x a.1 a.2) (j : Fin 4) :
    denom (rootQ f j a) (leaf f j x a) (rootR f j a) (leaf f j x a) ≠ 0 := by
  obtain ⟨_,q,r⟩ := orientations hk f h j
  have nz : (f.q a.1).pos.1 ≠ (f.r a.2).pos.1 := by
    obtain ⟨b,u,z⟩ := (g.second a.1).coord true
    obtain ⟨d,t,w'⟩ := (g.third a.2).coord true
    intro e
    apply coord_sep T true _ _ _ h
    rw [←z,←w']
    exact congrArg ev (Subtype.ext (u.trans (e.trans t.symm)))
  unfold denom jump
  rw [sq_sub_sq,sub_sub_sub_cancel_right]
  refine mul_ne_zero ?_ (sub_ne_zero.mpr nz)
  intro e
  have u := twin q r
  rw [e,zero_pow (by decide),eq_comm,neg_eq_zero] at u
  exact mul_ne_zero (mul_ne_zero (offset_ne o g h) q.xnz) r.xnz u

theorem prime (g : Local.Base ev f J) (hk : 2<k)
    {x : X} {a b : Y×Z} (u : H x a.1 a.2) (w : H x b.1 b.2) (j : Fin 4)
    (eq : jump (jet (f.p x) j) (leaf f j x a)=jump (jet (f.p x) j) (leaf f j x b)) :
    a=b := by
  have r := (orientations hk f u j).1
  have r' := (orientations hk f w j).1
  unfold jump at eq
  have h := r.base
  rw [eq] at h
  have v := mul_left_cancel₀ r'.xnz (h.trans r'.base.symm)
  have me : (f.c x a.1 a.2).pos=(f.c x b.1 b.2).pos :=
    Prod.ext (sub_right_inj.mp eq) (sub_right_inj.mp v)
  obtain ⟨_,t,y⟩ := J.distinct _ _ _ _ _ _ u w
    (sameSample (g.center _ _ _ u) (g.center _ _ _ w) me)
  exact Prod.ext t y

def edges (H : X → Y → Z → Prop) (x : X) (V : Finset Y) (W : Finset Z) :=
  (V ×ˢ W).filter fun a => H x a.1 a.2

theorem capEdges (T : Table J sl n) (x : X) (V : Finset Y) (W : Finset Z) :
    (edges H x V W).card ≤ n := by
  refine (card_le_card_of_injOn Prod.fst ?_ ?_).trans (labels_finset T.ys V)
  · intro a ha
    exact (mem_product.mp (mem_filter.mp ha).1).1
  rintro ⟨y,z⟩ a ⟨y',z'⟩ b t
  change y=y' at t
  subst y'
  exact Prod.ext rfl (T.lat.z (mem_filter.mp a).2 (mem_filter.mp b).2)

abbrev cold (s : Steps L w S 0) (v : P → LocalOrder K) (k : ℕ) (i : I) (t : Local.Tower K) :=
  Local.tight (Local.profile s v (fun _ => 0)) k false i t

theorem off_of_cold {i : I} {b : Local.Tower K} (h : cold s v k i b)
    (hk : 1 < k) (j : Fin 4) :
    pos (stage s v i) (th s i) (jet b j) ∧ light (stage s v i) (th s i) (jet b j) := by
  have a := (h j).low 0 (by omega)
  have b' := (h j).upper 0 (by omega)
  rw [Local.Tower.zero] at a b'
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · simpa only [Local.a,Local.profile,zero_sub] using a
  · simpa only [Local.a,Local.profile,neg_zero,zero_sub] using b'
  · simpa only [Local.a,Local.profile,zero_sub] using! (h j).low 1 hk
  · simpa only [Local.a,Local.profile,neg_zero,zero_sub] using! (h j).upper 1 hk

def denseStar (s : Steps L w S 0) (v : P → LocalOrder K)
    (f : Local.Fieldwork k H K) (V : Finset Y) (W : Finset Z)
    (δ : ℝ) (n : ℕ) (i : I) (x : X) :=
  3*(δ*n)/4 ≤ (((edges H x V W).filter (fun a =>
    cold s v k i (f.q a.1) ∧ cold s v k i (f.r a.2))).card : ℝ)

theorem support (s : Steps L w S 0) (pr : productBound S v)
    (hp : ∀ i∈L, 0 < s.h i)
    (T : Table J sl n) (o : D2.Off J) (g : Local.Base ev f J)
    (cost : Local.Rates f S v D C)
    (hk : 2<k) (hd : 0≤D) (hdp : 0<δ) (big : 8 ≤ δ*n)
    (x : X) (j : Fin 4) :
    mass L w (fun i => denseStar s v f V W δ n i x ∧
      ¬light (stage s v i) (100*th s i) (jet (f.p x) j)) ≤ 144000/δ^2 * D := by
  have u {a} (h : a∈edges H x V W) : H x a.1 a.2 := (mem_filter.mp h).2
  refine highSupport s pr hp (jet (f.p x) j) (rootQ f j) (rootR f j) (leaf f j x)
    (edges H x V W) _ hd (cost.first x).left (fun a _ => (cost.second a.1).left)
    (fun a _ => (cost.third a.2).left) (fun _ ha => (cost.center _ _ _ (u ha)).left)
    (fun _ ha => orientations hk f (u ha) j)
    (fun _ ha => radial_ne T o g hk (u ha) j)
    (fun _ ha _ hb => prime g hk (u ha) (u hb) j) n T.pos (capEdges T x _ _) δ hdp big ?_
    (fun _ _ h => h.2)
  intro i _ h
  refine h.1.trans (Nat.cast_le.mpr (card_le_card ?_))
  intro a ha
  obtain ⟨ha,u',w⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨ha,(off_of_cold u' (by omega) j).2,(off_of_cold w (by omega) j).2⟩

end
end Erdos104C4.FourEdge
