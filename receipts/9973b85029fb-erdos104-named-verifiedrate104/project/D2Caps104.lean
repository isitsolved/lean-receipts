import D2Crowd104

/-! Caps after the expensive layers have been removed. The first-role
degree condition refers only to genuine records in the retained product. -/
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


variable {U : Finset X} {i : I} {a : ℝ} {r : ℕ}

theorem trim {G B : Y → Prop} (T : Finset Y)
    (h : ((T.filter (fun y => G y ∧ B y)).card : ℝ) < 2*a)
    (g : ((T.filter (fun y => ¬B y)).card : ℝ) < a) :
    ((T.filter G).card:ℝ) < 3*a := by
  have eq : (((T.filter G).filter B).card:ℝ) +
      ((T.filter G).filter fun y => ¬B y).card = (T.filter G).card := by
    exact_mod_cast card_filter_add_card_filter_not (s:=T.filter G) B
  have s : ((((T.filter G).filter fun y => ¬B y).card):ℝ) < a :=
    lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card
      (filter_subset_filter _ (filter_subset G T)))) g
  rw [filter_filter] at eq
  linarith

theorem spare {t : ℕ} (ha : 0≤a) (le : 4*(r:ℝ)^2*a ≤ n) (few : (t:ℝ) < 3*a) :
    r^2*t ≤ n := by
  have g := mul_le_mul_of_nonneg_left (show (t:ℝ) ≤ 4*a by linarith only [ha, few])
    (sq_nonneg (r:ℝ))
  have e : (r:ℝ)^2*t ≤ n := by linarith
  exact_mod_cast e

theorem basin {b : Y → Local.Tower K} {G : Prop} {R : Y → Prop}
    (hk : 1<k) (ha : 0≤a) (le : 4*(r:ℝ)^2*a ≤ n)
    (budget : G → (countHot s v k b V i:ℝ) < a ∧
      ¬full s v (fun y => (b y).pos) V a i)
    (c : Pt K) (ok : ∀ y, R y → G ∧
      high (stage s v i) (2*s.h i) (Triad.disc (b y).pos c - 4)) :
    r^2*(V.filter R).card ≤ n := by
  by_cases ex : ∃ y, R y
  · obtain ⟨y,hy⟩ := ex
    obtain ⟨h,h'⟩ := budget (ok y hy).1
    refine spare ha le (trim (B:=fun z => cold s v k i (b z)) V ?_ h)
    by_contra! e
    refine h' ⟨c,_,filter_subset _ _,e,?_⟩
    intro z hz
    obtain ⟨_,a,b'⟩ := mem_filter.mp hz
    exact ⟨(off_of_cold b' hk 0).1,(ok z a).2⟩
  have t : V.filter R = ∅ := eq_empty_iff_forall_notMem.mpr
    (fun y hy => ex ⟨y,(mem_filter.mp hy).2⟩)
  simp [t]

def core (s : Steps L w S 0) (v : P → LocalOrder K) (f : Local.Fieldwork k H K)
    (U : Finset X) (V : Finset Y) (W : Finset Z) (a : ℝ) (i : I) (y : Y) (z : Z) :=
  ¬coarse s v f U V W a i ∧
    high (stage s v i) (2*s.h i) (Triad.disc (f.q y).pos (f.r z).pos - 4)

theorem bounded (s : Steps L w S 0) (v : P → LocalOrder K)
    (f : Local.Fieldwork k H K) (U : Finset X) (V : Finset Y) (W : Finset Z)
    (hk : 1<k) (ha : 0≤a) (le : 4*(r:ℝ)^2*a ≤ n) :
    FewNeighbors L V W (core s v f U V W a) r n := by
  constructor
  · intro y _ i _
    refine basin (G:=¬coarse s v f U V W a i) (s:=s) (v:=v) (i:=i) (b:=f.r)
      hk ha le ?_ (f.q y).pos ?_
    · exact fun h => ⟨lt_of_not_ge (fun g => h (.inr (.inl g))),
        fun g => h (.inr (.inr (.inr (.inl g))))⟩
    intro z hz
    have eq : Triad.disc (f.r z).pos (f.q y).pos = Triad.disc (f.q y).pos (f.r z).pos := by
      unfold Triad.disc;ring
    rw [eq]
    exact hz
  intro z _ i _
  exact basin (G:=¬coarse s v f U V W a i) (s:=s) (v:=v) (i:=i) (b:=f.q)
    hk ha le (fun h => ⟨lt_of_not_ge (fun g => h (.inl g)),
      fun g => h (.inr (.inr (.inl g)))⟩) (f.r z).pos (fun _ h => h)

def meets (s : Steps L w S 0) (v : P → LocalOrder K) (b : Y → Local.Tower K)
    (d : Z → Local.Tower K) (i : I) (y : Y) (z : Z) :=
  fine (stage s v i).filter (th s i) ((b y).pos-(d z).pos)

def pairGate (s : Steps L w S 0) (v : P → LocalOrder K) (b : Y → Local.Tower K)
    (d : Z → Local.Tower K) (B : I → Prop) (i : I) (y : Y) (z : Z) :=
  ¬B i ∧ meets s v b d i y z

theorem narrow {B : I → Prop} (s : Steps L w S 0) (v : P → LocalOrder K)
    (b : Y → Local.Tower K) (d : Z → Local.Tower K) (V : Finset Y) (W : Finset Z)
    (ha : 0<a) (le : 4*(r:ℝ)^2*a ≤ n)
    (left : ∀ i, crowd s v (fun y => (b y).pos) V a i → B i)
    (right : ∀ i, crowd s v (fun z => (d z).pos) W a i → B i) :
    FewNeighbors L V W (pairGate s v b d B) r n := by
  constructor
  · intro y _ i _
    apply spare ha.le le
    by_cases e : B i
    · have eq : W.filter (pairGate s v b d B i y) = ∅ :=
        eq_empty_iff_forall_notMem.mpr (fun z hz => (mem_filter.mp hz).2.1 e)
      rw [eq,card_empty,Nat.cast_zero]
      linarith
    by_contra! h
    apply e
    apply right i
    refine ⟨(b y).pos.1,le_trans (by linarith : 2*a ≤ ((W.filter (pairGate s v b d B i y)).card:ℝ))
      (Nat.cast_le.mpr (card_le_card ?_))⟩
    intro z hz
    obtain ⟨hz,_,u⟩ := mem_filter.mp hz
    refine mem_filter.mpr ⟨hz,?_⟩
    have t : high (stage s v i) (th s i) ((b y).pos.1-(d z).pos.1) := u.1
    simpa only [neg_sub] using (stage s v i).filter.neg t
  intro z _ i _
  apply spare ha.le le
  by_cases e : B i
  · have eq : V.filter (flip (pairGate s v b d B) i z) = ∅ :=
      eq_empty_iff_forall_notMem.mpr (fun y hy => (mem_filter.mp hy).2.1 e)
    rw [eq,card_empty,Nat.cast_zero]
    linarith
  by_contra! h
  apply e
  apply left i
  refine ⟨(d z).pos.1,le_trans (by linarith :
    2*a ≤ ((V.filter (flip (pairGate s v b d B) i z)).card:ℝ))
    (Nat.cast_le.mpr (card_le_card ?_))⟩
  intro y hy
  obtain ⟨hy,_,u⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨hy,u.1⟩

theorem decent (T : Table J sl n) (h : ¬coarse s v f U V W a i)
    (le : 8*a ≤ δ*n) (x : X) (deg : δ*n ≤ (edges H x V W).card) :
    denseStar s v f V W δ n i x := by
  let E := edges H x V W
  let p := fun y => cold s v k i (f.q y)
  let q := fun z => cold s v k i (f.r z)
  let C := E.filter fun e => p e.1 ∧ q e.2
  let A := E.filter fun e => ¬p e.1
  let B := E.filter fun e => ¬q e.2
  have hA : A.card ≤ countHot s v k f.q V i := by
    refine card_le_card_of_injOn Prod.fst ?_ ?_
    · intro e he
      obtain ⟨u,v⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨(mem_product.mp (mem_filter.mp u).1).1,v⟩
    rintro ⟨y,z⟩ g ⟨y',z'⟩ g' t
    change y=y' at t
    subst y'
    exact Prod.ext rfl (T.lat.z (mem_filter.mp (mem_filter.mp g).1).2
      (mem_filter.mp (mem_filter.mp g').1).2)
  have hB : B.card ≤ countHot s v k f.r W i := by
    refine card_le_card_of_injOn Prod.snd ?_ ?_
    · intro e he
      obtain ⟨u,v⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨(mem_product.mp (mem_filter.mp u).1).2,v⟩
    rintro ⟨y,z⟩ g ⟨y',z'⟩ g' t
    change z=z' at t
    subst z'
    exact Prod.ext (T.lat.y (mem_filter.mp (mem_filter.mp g).1).2
      (mem_filter.mp (mem_filter.mp g').1).2) rfl
  have xa : (A.card:ℝ) < a := lt_of_le_of_lt (Nat.cast_le.mpr hA)
    (lt_of_not_ge fun e => h (.inl e))
  have xb : (B.card:ℝ) < a := lt_of_le_of_lt (Nat.cast_le.mpr hB)
    (lt_of_not_ge fun e => h (.inr (.inl e)))
  have sub : E ⊆ C ∪ (A ∪ B) := by
    intro e he
    by_cases u : p e.1
    · by_cases t : q e.2
      · exact mem_union.mpr (.inl (mem_filter.mpr ⟨he,u,t⟩))
      exact mem_union.mpr (.inr (mem_union.mpr (.inr (mem_filter.mpr ⟨he,t⟩))))
    exact mem_union.mpr (.inr (mem_union.mpr (.inl (mem_filter.mpr ⟨he,u⟩))))
  have upper : (E.card:ℝ) ≤ C.card + ((A.card:ℝ)+B.card) := by
    exact_mod_cast (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_union_le _ _) _))
  change δ*n ≤ (E.card:ℝ) at deg
  change 3*(δ*n)/4 ≤ (C.card:ℝ)
  linarith

end
end Erdos104C4.FourEdge
