import C4Contact104

/-! One common real recombination preserving all nonzero rank minors. -/

namespace Erdos104C4
open Finset Erdos104.OrderDet UnitCircleNetwork
open UnitCircleNetwork.Chords UnitCircleNetwork.T4 UnitCircleNetwork.T4.QE
open UnitCircleNetwork.T4.QE.Velocity UnitCircleNetwork.T4.QE.Packets

noncomputable section
open scoped Classical

variable {K F X Y Z : Type} [Field K] [Field F] [CharZero F] {A : Subring K}
    {P I : Type*} {S : Finset P} {v : P → LocalOrder K} {B : ℝ}
    {L : Finset I} {w : I → ℝ} {sl : RealSlice F} {H : X → Y → Z → Prop}
    {J : Realization F H} {n : ℕ}
    {s : Steps L w S B} {ev : A →+* F} {R : I → Y → Z → Prop}
    {U : Finset X} {V : Finset Y} {W : Finset Z}


namespace Mix
open Filter

variable (sl : RealSlice F)

def conj (x : Pt F) := (sl.star x.2, sl.star x.1)

def blend (u t a b : F) := (1+u*t)*a + (1-u*t)*b

def join (u t : F) (v w : Pt F) :=
  (blend u t v.1 w.1, blend u t v.2 w.2)

def jet (u t : F) (j : Jet F) : Jet F :=
  ⟨j.x,join u t j.v (conj sl j.v),join u t j.w (conj sl j.w)⟩

omit [CharZero F] in
theorem speed_join (u t : F) (p q a b c d : Pt F) :
    speed p q (join u t a c) (join u t b d) =
      blend u t (speed p q a b) (speed p q c d) := by
  simp only [speed,join,blend]
  ring

omit [CharZero F] in
theorem speed_conj {p q : Pt F} (a b : Pt F) (rp : D2.Physical sl p) (rq : D2.Physical sl q) :
    speed p q (conj sl a) (conj sl b) = sl.star (speed p q a b) := by
  simp only [D2.Physical] at rp rq
  simp only [speed,conj,Grid.starAdd,sl.mul,sl.sub,rp,rq,sl.twice]
  ring

omit [CharZero F] in
theorem star_nat (n : ℕ) : sl.star (n:F) = n := by
  induction n with
  | zero => simpa using Grid.starZero sl
  | succ n h => rw [Nat.cast_succ,Grid.starAdd,h,Grid.Line.starOne]

omit [CharZero F] in
theorem real {u : F} (anti : sl.star u = -u) (n : ℕ) (v : Pt F) :
    (join u n v (conj sl v)).2 = sl.star (join u n v (conj sl v)).1 := by
  simp only [join,conj,blend,Grid.starAdd,sl.mul,sl.sub,sl.twice,
    anti,star_nat,Grid.Line.starOne]
  ring

omit [CharZero F] in
theorem tan {P C : Jet F} (u t : F)
    (rp : D2.Physical sl P.x) (rc : D2.Physical sl C.x)
    (h : Velocity.tangent P C) :
    Velocity.tangent (jet sl u t P) (jet sl u t C) := by
  simp only [Velocity.tangent,jet,speed_join,speed_conj sl _ _ rp rc,h.1,h.2,
    Grid.starZero,blend,mul_zero,add_zero,and_self]

omit [CharZero F] in
theorem aff (u a b : F) : Deg 1 (fun t => blend u t a b) := by
  have h : (fun t => blend u t a b) = (fun t => a+b + (u*(a-b))*t) := by
    ext t; unfold blend; ring
  rw [h]
  exact (Deg.const 1 _).add (Deg.id.scalar _)

theorem eventually_nz {f : F → F} (m : ℕ) (d : Deg m f) (nz : ∃ r, f r ≠ 0) :
    ∀ᶠ n : ℕ in cofinite, f n ≠ 0 := by
  obtain ⟨a,b⟩ := d.roots nz
  have h : {x | f x = 0}.Finite :=
    Set.finite_coe_iff.mp (Finite.of_injective a b)
  rw [eventually_cofinite]
  simp only [not_not]
  exact Set.Finite.preimage (Nat.cast_injective (R:=F)).injOn h

def minor (A B U V : Jet F) := Velocity.slope A B * Velocity.tilt U V - Velocity.tilt A B * Velocity.slope U V

omit [CharZero F] in
theorem dsub {f g : F → F} {m : ℕ} (a : Deg m f) (b : Deg m g) :
    Deg m (fun t => f t - g t) := by
  simpa only [sub_eq_add_neg,neg_one_mul] using a.add (b.scalar (-1))

theorem keep {u : F} (hu : u ≠ 0) {A B U V : Jet F} (nz : minor A B U V ≠ 0) :
    ∀ᶠ n : ℕ in cofinite,
      minor (jet sl u n A) (jet sl u n B) (jet sl u n U) (jet sl u n V) ≠ 0 := by
  let g (t : F) := minor (jet sl u t A) (jet sl u t B) (jet sl u t U) (jet sl u t V)
  apply eventually_nz (f:=g) (1+1)
  · simp only [g,minor,Velocity.slope,Velocity.tilt,jet,speed_join]
    exact dsub ((aff _ _ _).mul (aff _ _ _)) ((aff _ _ _).mul (aff _ _ _))
  refine ⟨u⁻¹,?_⟩
  have h : g u⁻¹ = 4 * minor A B U V := by
    simp only [g,minor,Velocity.slope,Velocity.tilt,jet,speed_join,blend,mul_inv_cancel₀ hu]
    ring
  rw [h]
  exact mul_ne_zero (by norm_num) nz

theorem preserve {u : F} (hu : u ≠ 0) {P Q R : Jet F} (rk : Rank P Q R) :
    ∀ᶠ n : ℕ in cofinite, Rank (jet sl u n P) (jet sl u n Q) (jet sl u n R) := by
  obtain ⟨A,B,U,V,a,b,c,d,h⟩ := rk
  apply (keep sl hu (A:=A) (B:=B) (U:=U) (V:=V) (sub_ne_zero.mpr h)).mono
  intro n hn
  have mem (j : Jet F) (hj : j ∈ [P,Q,R]) :
      jet sl u n j ∈ [jet sl u n P,jet sl u n Q,jet sl u n R] :=
    List.mem_map_of_mem hj
  exact ⟨_,_,_,_,mem _ a,mem _ b,mem _ c,mem _ d,sub_ne_zero.mp hn⟩

omit [CharZero F] in
theorem anti (nr : ∃ u, ¬ Grid.Real sl u) : ∃ u, u ≠ 0 ∧ sl.star u = -u := by
  obtain ⟨u,h⟩ := nr
  exact ⟨_, sub_ne_zero.mpr h, by rw [sl.sub,sl.twice,neg_sub]⟩

end Mix

/-- No reality assumption on the two velocity fields. -/
structure ComplexSpeeds (J : Realization F H) (p : X → Jet F) (q : Y → Jet F)
    (r : Z → Jet F) (c : X → Y → Z → Jet F) : Prop where
  first : ∀ x, (p x).x = J.p x
  second : ∀ y, (q y).x = J.q y
  third : ∀ z, (r z).x = J.r z
  center : ∀ x y z, H x y z → (c x y z).x = J.c x y z
  localData : ∀ x y z, H x y z → Velocity.tangent (p x) (c x y z) ∧
    Velocity.tangent (q y) (c x y z) ∧ Velocity.tangent (r z) (c x y z) ∧ Rank (p x) (q y) (r z)

open Filter in
/-- For every fixed nonzero anti-real u, all but finitely many n work
simultaneously on every record for *both* directions. -/
theorem Speeds.realize {p : X → Jet F} {q : Y → Jet F} {r : Z → Jet F}
    {c : X → Y → Z → Jet F} {u : F}
    (T : Table J sl n) (h : ComplexSpeeds J p q r c) (hu : u ≠ 0) (ha : sl.star u = -u) :
    ∀ᶠ m : ℕ in cofinite, Speeds J sl (Mix.jet sl u m ∘ p)
      (Mix.jet sl u m ∘ q) (Mix.jet sl u m ∘ r) (fun x y z => Mix.jet sl u m (c x y z)) := by
  let : Finite X := Finite.of_injective T.xs.some.f T.xs.some.inj
  let : Finite Y := Finite.of_injective T.ys.some.f T.ys.some.inj
  let : Finite Z := Finite.of_injective T.zs.some.f T.zs.some.inj
  have good : ∀ᶠ m : ℕ in cofinite, ∀ x y z, H x y z →
      Rank (Mix.jet sl u m (p x)) (Mix.jet sl u m (q y)) (Mix.jet sl u m (r z)) := by
    refine eventually_all.mpr fun x => eventually_all.mpr fun y => eventually_all.mpr fun z =>
      eventually_all.mpr fun a => Mix.preserve sl hu (h.localData _ _ _ a).2.2.2
  refine good.mono fun m hm => ⟨h.first,h.second,h.third,h.center,
    fun _ => ⟨Mix.real sl ha m _,Mix.real sl ha m _⟩,
    fun _ => ⟨Mix.real sl ha m _,Mix.real sl ha m _⟩,?_⟩
  intro x y z a
  have rc : D2.Physical sl (c x y z).x := by
    rw [h.center _ _ _ a]
    exact D2.physicalCenter (T.first x) (T.second y) (T.third z) (J.tri _ _ _ a)
  obtain ⟨hp,hq,hr,_⟩ := h.localData _ _ _ a
  exact ⟨Mix.tan sl u _ (by rw [h.first];exact T.first x) rc hp,
    Mix.tan sl u _ (by rw [h.second];exact T.second y) rc hq,
    Mix.tan sl u _ (by rw [h.third];exact T.third z) rc hr, hm x y z a⟩

end
end Erdos104C4
