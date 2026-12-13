import D2Original104

/-! The active near-four term has k-independent support and k-dependent
simultaneous order on every non-exceptional ordered triple. -/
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


structure Fly (s : Steps L w S 0) (v : P → LocalOrder K)
    (f : Local.Fieldwork k H K) (V : Finset Y) (W : Finset Z)
    (δ : ℝ) (n m : ℕ) (j : Fin 4) (i : I) (x : X) (y : Y) (z : Z) : Prop where
  ok : H x y z
  dense : denseStar s v f V W δ n i x
  q : cold s v k i (f.q y)
  r : cold s v k i (f.r z)
  low : (stage s v i).filter.high (2*s.h i) (Triad.disc (f.q y).pos (f.r z).pos - 4)
  cap : ¬ (stage s v i).filter.high (m*s.h i) (Triad.disc (f.q y).pos (f.r z).pos - 4)
  live : ¬high (stage s v i) (2*th s i) (dv (jet (f.q y) j) (jet (f.r z) j))
  noQ : ¬Cusp.both (stage s v i) 0 (th s i) (jet (f.p x) j) (jet (f.q y) j)
  noR : ¬Cusp.both (stage s v i) 0 (th s i) (jet (f.p x) j) (jet (f.r z) j)

variable {i : I} {j : Fin 4} {x : X} {y : Y} {z : Z}

theorem Fly.eligible (g : Fly s v f V W δ n m j i x y z) :
    Erdos104C3.Rushing (stage s v i) m k (th s i)
      ((f.p x).t j) ((f.q y).t j) ((f.r z).t j) ((f.c x y z).t j) := by
  refine ⟨g.q j,g.r j,?_,?_,?_,
    f.mid _ _ _ g.ok j,f.right _ _ _ g.ok j,f.left _ _ _ g.ok j⟩
  · rw [Local.Tower.start,Local.Tower.start,show 2000*th s i=2*s.h i by unfold th;ring]
    exact g.low
  · rw [Local.Tower.start,Local.Tower.start,show 1000*th s i=s.h i by unfold th;ring]
    exact g.cap
  rw [Erdos104C3.response,Local.Tower.start,Local.Tower.start]
  exact g.live

theorem Fly.hot (g : Fly s v f V W δ n m j i x y z) (hk : 2<k)
    (hp : 0 < s.h i) (units : Erdos104C3.constants (stage s v i))
    (a : pos (stage s v i) (th s i) (jet (f.p x) j)) :
    ¬ light (stage s v i) (100*th s i) (jet (f.p x) j) := by
  intro l
  obtain ⟨b,c⟩ := off_of_cold g.q (by omega) j
  obtain ⟨d,e⟩ := off_of_cold g.r (by omega) j
  obtain ⟨u,t,r⟩ := orientations (x:=x) (a:=(y,z)) hk f g.ok j
  have low := g.low
  rw [show 2*s.h i = 2000*th s i by unfold th;ring] at low
  exact (escape (θ:=th s i) (div_pos hp (by norm_num)) units u t r b d c e low g.live a l).elim
    g.noQ g.noR

theorem Fly.star {a b c : Y × Z}
    (u : Fly s v f V W δ n m j i x a.1 a.2)
    (t : Fly s v f V W δ n m j i x b.1 b.2)
    (r : Fly s v f V W δ n m j i x c.1 c.2)
    (cons : Erdos104C3.constants (stage s v i)) (depth : Erdos104C3.Large m k)
    (hk : 2 < k) (hp : 0 < s.h i) :
    high (stage s v i) (m*s.h i)
      (Triad.cleared (Local.home f x a) (Local.home f x b) (Local.home f x c)) := by
  have h := Erdos104C3.moving_estimate cons depth (by omega)
    (show 0 < th s i by unfold th;positivity) u.eligible t.eligible r.eligible
  rw [show 1000*th s i=s.h i by unfold th; ring] at h
  simp only [Local.Tower.start] at h
  exact h

def roster (s : Steps L w S 0) (v : P → LocalOrder K)
    (f : Local.Fieldwork k H K) (V : Finset Y) (W : Finset Z) (δ : ℝ) (n m : ℕ) :
    Menu I X Y Z where
  x _ _ := False
  y _ _ := False
  z _ _ := False
  qr _ _ _ := False
  rp _ _ _ := False
  pq _ _ _ := False
  speed _ _ _ := False
  star := Fly s v f V W δ n m

def capStar (δ : ℝ) := 2000 + 144000/δ^2

theorem capStar_pos (δ : ℝ) : 0 < capStar δ := by
  unfold capStar; positivity

theorem flight (s : Steps L w S 0) (pr : productBound S v)
    (hp : ∀ i∈L, 0 < s.h i) (cons : ∀ t∈S, Erdos104C3.constants (v t))
    (T : Table J sl n) (o : D2.Off J) (g : Local.Base ev f J)
    (cost : Local.Rates f S v D C) (depth : Erdos104C3.Large m k)
    (hk : 2<k) (hd : 0≤D) (hdp : 0<δ) (big : 8 ≤ δ*n) :
    StarPrice (roster s v f V W δ n m) L w J m (capStar δ * D) := by
  have ax : ∀ j i, i∈L → ∀ x y z, Fly s v f V W δ n m j i x y z → H x y z :=
    fun _ _ _ _ _ _ h => h.ok
  refine ⟨ax,?_,?_⟩
  · intro j x
    have y := support (V:=V) (W:=W) s pr hp T o g cost hk hd hdp big x j
    have b := feeAnd s.pos (feeLow s (cost.first x).left) (feeLow s (cost.first x).right)
    let r (i) := pos (stage s v i) (th s i) (jet (f.p x) j)
    let t (i) := denseStar s v f V W δ n i x ∧
      ¬light (stage s v i) (100*th s i) (jet (f.p x) j)
    refine (mass_mono s.pos (Q:=fun i => ¬r i ∨ t i) ?_).trans ?_
    · rintro i hi ⟨y,z,h⟩
      change Fly s v f V W δ n m j i x y z at h
      by_cases d : r i
      · exact .inr ⟨h.dense,h.hot hk (hp i hi) (cons _ (s.here i hi)) d⟩
      exact .inl d
    rw [mass_or]
    refine (add_le_add b ((mass_mono s.pos (fun _ _ h => h.1)).trans y)).trans_eq ?_
    unfold capStar;ring
  obtain ⟨b,link⟩ := g.home cost
  have paid : b.green s m (roster s v f V W δ n m) := by
    intro j i hi x a d e _ u t r
    change Fly s v f V W δ n m j i x a.1 a.2 at u
    change Fly s v f V W δ n m j i x d.1 d.2 at t
    change Fly s v f V W δ n m j i x e.1 e.2 at r
    unfold Sources.raw
    rw [link x a u.ok,link x d t.ok,link x e r.ok]
    exact Fly.star (a:=a) (b:=d) (c:=e) u t r (cons _ (s.here i hi)) depth hk (hp i hi)
  intro j x a d e exc
  have b₀ : 156 ≤ capStar δ := by
    unfold capStar
    linarith [show 0 ≤ 144000/δ^2 by positivity]
  exact (b.price T pr hd paid ax j x a d e exc).trans (mul_le_mul_of_nonneg_right b₀ hd)

end
end Erdos104C4.FourEdge
