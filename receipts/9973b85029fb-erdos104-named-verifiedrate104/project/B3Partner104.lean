import B3Demand104
/- Alternate centers. For a fixed fiber power d we choose q=4d first,
then the rank-cut exponent E, and only then the scales of all bands. -/
namespace UnitCircleNetwork.B3
open Lean.Grind Chords T4 T4.QE Cutting
variable {F : Type} [Field F] {S : RealSlice F}
  {m n C d q E u v : Nat} {X Y : Type}

def roundPlane (c z : Pt F) := (z.1+(0-c.1))*(z.2+(0-c.2))+(0-1)

theorem roundDeg (c : Pt F) : Plane 2 (roundPlane c) :=
  .add (.mul (.add .x (.step (.const _))) (.add .y (.step (.const _))))
    (.step (.step (.const _)))

theorem roundZero (c z : Pt F) : roundPlane c z=0 ↔ on z c := by
  unfold roundPlane on
  grind

theorem roundFamily (c : Pt F) : planes id 2 (fun p => on p c) := by
  refine ⟨roundPlane c, roundDeg _,⟨c,?_⟩,funext fun p => propext (roundZero c p).symm⟩
  intro h
  rw [roundZero] at h
  unfold on at h
  grind

/-- A relation with a rank cut on its point side. -/
def Tariff (F : Type) [Field F] (q E C : Nat) :=
  ∀ {X : Type} {n m : Nat} (y : X → Pt F) (U : Pt F → Prop),
    Labels X n → Function.Injective y → 0<m → AtMost U m →
    SparseCost (fun x (z : {z // U z}) => on (y x) z.val) m n q E C

theorem tariff [IsCharP F 0] (D : Grid.Split S) (big : Large F) (q : Nat) :
    ∃ E C, 0<E ∧ Tariff F q E C := by
  obtain ⟨e,c,pos,w⟩ := richPlane D big.infinite 2 2 q
  refine ⟨e,c,pos,?_⟩
  intro X n m y U hx inj pm upper
  let z := fun a : {z // U z} => a.val
  have iz : Function.Injective z := fun _ _ => Subtype.ext
  have f := w (fun x => roundPlane (y x)) z pm
    (AtMost.byCode hx.f (fun _ _ _ _ h => hx.inj h))
    (AtMost.pull z iz (fun i _ => i.property) upper)
    (fun _ => roundDeg _) (by
      intro i j ne
      exact AtMost.pull z iz (fun _ p =>
        ⟨fun e => ne (inj e),Chords.symm ((roundZero _ _).mp p.1),
          Chords.symm ((roundZero _ _).mp p.2)⟩) (centerCount (y i) (y j)))
  obtain ⟨a,b,t,h,v⟩ := f
  exact ⟨a,b,t.weaken (fun _ p => (roundZero _ _).mpr (Chords.symm p)),h,v⟩

theorem highCost (t : Tariff F q E C) (y : X → Pt F) (hx : Labels X n)
    (inj : Function.Injective y) {U : Pt F → Prop} (r : Qty U m) (pm : 0<m)
    (all : ∀ z, U z → ¬AtMost (fun x => on (y x) z) u) :
    ∃ A B, m*u ≤ n*A+m*B ∧ (A^2)^E*m ≤ C^E*m^E ∧ B^q ≤ C^q*m := by
  obtain ⟨A,B,e,g,h⟩ := t y U hx inj pm r.1
  refine ⟨A,B,?_,g,h⟩
  obtain ⟨l,a,b,rfl⟩ := r.2
  obtain ⟨k,j,m,t⟩ := Cutting.packets a (fun z v => all z (b _ v))
  have J : AtMost (fun w => w ∈ k) (n*A+l.length*B) := by
    obtain ⟨f,hf⟩ := e
    refine ⟨fun w => f ⟨(w.val.2,⟨w.val.1,b _ (m _ w.property).1⟩),
      (m _ w.property).2⟩,?_⟩
    intro z w h
    have eq := congrArg Subtype.val (hf h)
    exact Subtype.ext (Prod.ext (congrArg (fun a => a.2.val) eq) (congrArg Prod.fst eq))
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_succ _))
    (Nat.le_trans t (J.list k j fun _ v => v))

end UnitCircleNetwork.B3
namespace UnitCircleNetwork.B3
open T4 Cutting
variable {m n E t u d p C L A B W : Nat}

def fee (E : Nat) := 512*(3*E+1)

theorem largeBand (pm : 0<m) (pe : 0<E) (pd : 0<d)
    (cap : m≤n^2) (top : n≤(2*t)^(2*d))
    (scale : 2*C*(2*t) ≤ u) (many : p^(3*E) ≤ m)
    (inc : m*u ≤ n*A+m*B)
    (a : (A^2)^E*m ≤ C^E*m^E) (b : B^(4*d) ≤ C^(4*d)*m) :
    m*(u*(2*p))^2*p ≤ (16*C)*n^2 := by
  have w : B ≤ C*(2*t) := by
    apply (Nat.pow_le_pow_iff_left (by omega : 4*d≠0)).mp
    rw [Nat.mul_pow]
    have z : m ≤ (2*t)^(4*d) := by
      apply Nat.le_trans cap
      apply Nat.le_trans (Nat.pow_le_pow_left top 2)
      rw [←Nat.pow_mul,show 2*d*2=4*d by omega]
      exact Nat.le_refl _
    exact Nat.le_trans b (Nat.mul_le_mul_left _ z)
  have z : 2*B ≤ u := Nat.le_trans (Nat.mul_le_mul_left 2 w)
    (by rwa [←Nat.mul_assoc])
  have y : m*u ≤ 2*(n*A) := by
    have r := Nat.mul_le_mul_left m z
    rw [Nat.mul_left_comm] at r
    omega
  have s : A^2*p^3 ≤ C*m := by
    apply (Nat.pow_le_pow_iff_left (Nat.ne_of_gt pe)).mp
    rw [Nat.mul_pow,←Nat.pow_mul p,Nat.mul_pow C]
    exact Nat.le_trans (Nat.mul_le_mul_left _ many) a
  apply Nat.le_of_mul_le_mul_left (c:=m) _ pm
  calc
    _ = 4*(m*u)^2*p^3 := by rw [Nat.mul_pow u,Nat.mul_pow 2,Nat.mul_pow m,Nat.pow_two m,
       Nat.pow_succ p 2,show (2:Nat)^2=4 by decide];ac_rfl
    _ ≤ 4*(2*(n*A))^2*p^3 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left y _))
    _ = 16*n^2*(A^2*p^3) := by
      rw [Nat.mul_pow,Nat.mul_pow,show (2:Nat)^2=4 by decide,
        show (16:Nat)=4*4 by decide];ac_rfl
    _ ≤ 16*n^2*(C*m) := Nat.mul_le_mul_left _ s
    _ = _ := by ac_rfl

set_option exponentiation.threshold 1024 in
theorem smallBand (cap : W^512*n ≤ L^512*(n^2)^512)
    (scale : p^fee E ≤ n) (few : m≤p^(3*E)) :
    m*W*p ≤ L*n^2 := by
  apply (Nat.pow_le_pow_iff_left (by decide : (512:Nat)≠0)).mp
  rw [show m*W*p=W*(m*p) by ac_rfl,Nat.mul_pow,Nat.mul_pow L]
  have u := Nat.pow_le_pow_left (Nat.mul_le_mul_right p few) 512
  rw [←Nat.pow_succ,←Nat.pow_mul,Nat.mul_comm _ 512] at u
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans u scale)) cap

end UnitCircleNetwork.B3
namespace UnitCircleNetwork.B3
open Lean.Grind Chords T4 T4.QE Cutting
variable {F : Type} [Field F] {X Y Z T : Type}
  {m n E t u d p C L A B W : Nat}

def fiber (a : T → Pt F) (K : T → Prop) (z : Pt F) (x : T) := K x ∧ a x=z

omit [Field F] in
theorem visible (a : T → Pt F) {K : T → Prop} (cap : AtMost K m) :
    AtMost (fun c => ∃ x, fiber a K c x) m := by
  obtain ⟨f,e⟩ := cap
  let R := {c // ∃ x, fiber a K c x}
  let w (c : R) := Classical.choose c.property
  have h : ∀ c, fiber a K c.val (w c) := fun c => Classical.choose_spec c.property
  refine ⟨fun c => f ⟨w c,(h c).1⟩,?_⟩
  intro c c' j
  have y : w c=w c' := congrArg Subtype.val (e j)
  exact Subtype.ext ((h c).2.symm.trans ((congrArg a y).trans (h c').2))

set_option exponentiation.threshold 1024 in
structure Support (a : T → Pt F) (K : T → Prop)
    (y : Y → Pt F) (z : Z → Pt F) (n L W : Nat) : Prop where
  cap : AtMost K (n^2)
  ys : Nonempty (Labels Y n)
  zs : Nonempty (Labels Z n)
  iy : Function.Injective y
  iz : Function.Injective z
  limited : ∀ c, AtMost (fiber a K c) W
  slots : ∀ c u, AtMost (fun i => on (y i) c) u → AtMost (fun i => on (z i) c) u →
    AtMost (fiber a K c) (u^2)
  power : W^512*n ≤ L^512*(n^2)^512

variable {a : T → Pt F} {K : T → Prop} {y : Y → Pt F} {z : Z → Pt F}

set_option exponentiation.threshold 1024 in
theorem Support.band (s : Support a K y z n L W)
    (pd : 0<d) (pe : 0<E) (hp : 0<p) (tar : Tariff F (4*d) E C)
    (top : n≤(2*t)^(2*d)) (scale : p^fee E ≤ n)
    (level : 2*C*(2*t) ≤ u) (w : X → Pt F)
    (hx : Labels X n) (ix : Function.Injective w) :
    AtMost (fun v => K v ∧ ¬AtMost (fun i => on (w i) (a v)) u ∧
      AtMost (fiber a K (a v)) ((u*(2*p))^2)) ((16*C+L)*n^2/p) := by
  let U := fun c => (∃ x, fiber a K c x) ∧ ¬AtMost (fun i => on (w i) c) u ∧
    AtMost (fiber a K c) ((u*(2*p))^2)
  have v : AtMost U (n^2) := (visible a s.cap).weaken (fun _ e => e.1)
  obtain ⟨m,r⟩ := qty v
  have cover (v : T) (e : K v ∧ ¬AtMost (fun i => on (w i) (a v)) u ∧
      AtMost (fiber a K (a v)) ((u*(2*p))^2)) :
      ∃ c, U c ∧ fiber a K c v := ⟨a v,⟨⟨v,e.1,rfl⟩,e.2⟩,e.1,rfl⟩
  by_cases few : m≤p^(3*E)
  · refine ((many (Q:=fiber a K) r.1 (fun c _ => s.limited c)).increase ?_).weaken cover
    apply (Nat.le_div_iff_mul_le hp).mpr
    exact Nat.le_trans (smallBand s.power scale few)
      (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
  · have pm : 0<m := Nat.lt_of_le_of_lt (Nat.zero_le _) (Nat.lt_of_not_ge few)
    obtain ⟨A,B,i,b,c⟩ := highCost tar w hx ix r pm (fun _ e => e.2.1)
    refine ((many (Q:=fiber a K) r.1 (fun _ e => e.2.2)).increase ?_).weaken cover
    apply (Nat.le_div_iff_mul_le hp).mpr
    exact Nat.le_trans (largeBand pm pe pd (r.le v) top level (Nat.le_of_not_ge few) i b c)
      (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))

theorem Support.layer (s : Support a K y z n L W)
    (pd : 0<d) (pe : 0<E) (hp : 0<p) (tar : Tariff F (4*d) E C)
    (top : n≤(2*t)^(2*d)) (scale : p^fee E ≤ n)
    (level : 2*C*(2*t) ≤ u) :
    AtMost (fun v => K v ∧ ¬AtMost (fiber a K (a v)) (u^2) ∧
      AtMost (fiber a K (a v)) ((u*(2*p))^2)) (2*((16*C+L)*n^2/p)) := by
  have f := s.band pd pe hp tar top scale level y (Classical.choice s.ys) s.iy
  have g := s.band pd pe hp tar top scale level z (Classical.choice s.zs) s.iz
  rw [Nat.two_mul ((16*C+L)*n^2/p)]
  refine (f.union g).weaken ?_
  rintro v ⟨h,b,e⟩
  by_cases i : AtMost (fun j => on (y j) (a v)) u
  · exact .inr ⟨h,fun j => b (s.slots _ u i j),e⟩
  · exact .inl ⟨h,i,e⟩

end UnitCircleNetwork.B3
namespace UnitCircleNetwork.B3
open Lean.Grind Chords T4 T4.QE Cutting
variable {F : Type} [Field F] {S : RealSlice F} {Y Z T : Type}
  {m n E t u d p C L A B W : Nat}
  {a : T → Pt F} {K : T → Prop} {y : Y → Pt F} {z : Z → Pt F}

theorem rangeBand {Q : Nat → Prop} {k : Nat}
    (nz : ¬ Q u) (fin : Q (u*p^k)) :
    ∃ i : Fin k, ¬Q (u*p^i.val) ∧ Q (u*p^i.val*p) := by
  induction k with
  | zero => rw [Nat.pow_zero,Nat.mul_one] at fin;exact (nz fin).elim
  | succ k ih =>
    by_cases q : Q (u*p^k)
    · obtain ⟨i,h,v⟩ := ih q
      exact ⟨i.castSucc,h,v⟩
    · rw [Nat.pow_succ,←Nat.mul_assoc] at fin
      exact ⟨⟨k,Nat.lt_succ_self _⟩,q,fin⟩

theorem Support.allBands (s : Support a K y z n L W)
    (pd : 0<d) (pe : 0<E) (hp : 0<p) (tar : Tariff F (4*d) E C)
    (top : n≤(2*t)^(2*d)) (scale : p^fee E ≤ n)
    (high : n≤(2*p)^fee E) (level : 2*C*(2*t) ≤ u) (pu : 0<u) :
    AtMost (fun v => K v ∧ ¬AtMost (fiber a K (a v)) (u^2))
      (fee E*(2*((16*C+L)*n^2/p))) := by
  let U (i : Fin (fee E)) := u*(2*p)^i.val
  let Q := fun i v => K v ∧ ¬AtMost (fiber a K (a v)) ((U i)^2) ∧
    AtMost (fiber a K (a v)) ((U i*(2*p))^2)
  apply AtMost.partition (Q:=Q)
  · rintro v ⟨h,no⟩
    have r : AtMost (fiber a K (a v)) ((u*(2*p)^fee E)^2) :=
      (s.cap.weaken (fun _ e => e.1)).increase
        (Nat.pow_le_pow_left (Nat.le_trans high (Nat.le_mul_of_pos_left _ pu)) _)
    obtain ⟨i,b,l⟩ := rangeBand (Q:=fun j => AtMost (fiber a K (a v)) (j^2)) no r
    exact ⟨i,h,b,l⟩
  · intro i
    have pos : 0<2*p := by omega
    exact s.layer pd pe hp tar top scale
      (Nat.le_trans level (Nat.le_mul_of_pos_right _ (Nat.pow_pos pos)))

def GoodRemoval (K : T → Prop) (a : T → Pt F) (n d e B : Nat) :=
  ∃ M W, AtMost (fun v => K v ∧ ¬AtMost (fiber a K (a v)) M) W ∧
    M^d ≤ B^d*n ∧ W^e*n ≤ B^e*(n^2)^e

def richPrice (L E C : Nat) := (4*(C+1))^2 + 2*(fee E*2*(16*C+L))

theorem Support.prune (s : Support a K y z n L W)
    (hn : 0<n) (pd : 0<d) (pe : 0<E) (tar : Tariff F (4*d) E C) :
    GoodRemoval K a n d (fee E) (richPrice L E C) := by
  have pos : 0<fee E := by unfold fee;omega
  obtain ⟨p,hp,pn,np⟩ := T4.root_scale hn pos
  obtain ⟨t,pt,tn,nt⟩ := T4.root_scale hn (show 0<2*d by omega)
  let u := 2*(C+1)*(2*t)
  have level : 2*C*(2*t) ≤ u := Nat.mul_le_mul_right _ (by omega)
  have pu : 0<u := Nat.mul_pos (by omega) (by omega)
  have f := s.allBands pd pe hp tar (Nat.le_of_lt nt) pn (Nat.le_of_lt np) level pu
  refine ⟨_,_,f,?_,?_⟩
  · rw [show u=4*(C+1)*t from by unfold u;rw [show (4:Nat)=2*2 by decide];ac_rfl,
        Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul t]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_add_right _ _) _) tn
  · have e : fee E*(2*((16*C+L)*n^2/p))*p ≤ (fee E*2*(16*C+L))*n^2 := by
      rw [Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc (fee E*2),Nat.mul_assoc (fee E) 2]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _))
    apply Nat.le_trans (saved (Nat.le_of_lt np) e)
    rw [←Nat.mul_assoc 2 _ (n^2),Nat.mul_pow]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_add_left _ _) _)

end UnitCircleNetwork.B3
namespace UnitCircleNetwork.B3
open Lean.Grind Chords T4 T4.QE Cutting
variable {F : Type} [Field F] {S : RealSlice F} {X Y Z : Type}
  {H : X → Y → Z → Prop} {n d E C L : Nat}
  {R : Realization F H} {a : X × Y × Z → Pt F}

def Alternate (R : Realization F H) (a : X × Y × Z → Pt F) :=
  ∀ x y z, H x y z → on (R.q y) (a (x,y,z)) ∧ on (R.r z) (a (x,y,z))

set_option exponentiation.threshold 1024 in
theorem Alternate.support (t : Table R S n) (a' : Alternate R a)
    (two : Output S 2 L) : ∃ W, Support a (entries H) R.q R.r n L W := by
  obtain ⟨_,iq,ir⟩ := t.sep.inj
  obtain ⟨W,b,_,p⟩ := two t
  refine ⟨W,T4.latinAll (Classical.choice t.xs) (Classical.choice t.ys) t.lat,
    t.ys,t.zs,iq,ir,?_,?_,p⟩
  · intro c
    have m := b _ (.qr (q:=fun y => on (R.q y) c) (r:=fun z => on (R.r z) c)
      ⟨_,roundFamily c,rfl⟩ ⟨_,roundFamily c,rfl⟩)
    refine m.weaken ?_
    rintro ⟨x,y,z⟩ ⟨e,rfl⟩
    exact ⟨e,a' _ _ _ e⟩
  · intro c u y z
    rw [Nat.pow_two]
    obtain ⟨f,j⟩ := rows (Q:=fun _ k => on (R.r k) c) y (fun _ _ => z)
    have e : ∀ v, fiber a (entries H) c v →
        on (R.q v.2.1) c ∧ on (R.r v.2.2) c := by
      rintro ⟨x,y,z⟩ ⟨g,rfl⟩
      exact a' _ _ _ g
    refine ⟨fun v => f ⟨v.val.2,e _ v.property⟩,?_⟩
    rintro ⟨⟨x,y,z⟩,b⟩ ⟨⟨x',y',z'⟩,b'⟩ eq
    have g : (y,z)=(y',z') := congrArg Subtype.val (j eq)
    obtain rfl : y=y' := congrArg Prod.fst g
    obtain rfl : z=z' := congrArg Prod.snd g
    exact Subtype.ext (Prod.ext (t.lat.x b.1 b'.1) rfl)

set_option exponentiation.threshold 1024 in
/-- For *every* fixed d the loss in reducing the alternate-center multiplicity
to O(n^(1/d)) has an unconditional power saving. The alternate center need
not be injective, or lie on any prescribed locus prior to this step. -/
theorem removeRich [IsCharP F 0] (D : Grid.Split S) (big : Large F) (pd : 0<d) :
    ∃ e B : Nat, 0<e ∧
      ∀ {X Y Z : Type} {H : X → Y → Z → Prop} {n : Nat}
        {R : Realization F H} {a : X × Y × Z → Pt F},
      Table R S n → Alternate R a → GoodRemoval (entries H) a n d e B := by
  obtain ⟨E,C,pos,f⟩ := tariff D big (4*d)
  obtain ⟨L,two⟩ := unconditional D.closed big D.nonreal 2
  refine ⟨fee E,richPrice L E C,by unfold fee;omega,?_⟩
  intro X Y Z H n R a t h
  obtain ⟨_,s⟩ := h.support t two
  exact s.prune t.pos pd pos f

end UnitCircleNetwork.B3
/- Coloring the small center fibers, then classifying the alternate
first-role key fibers. Neither the alternate center nor the alternate first
point is assumed injective. -/
namespace UnitCircleNetwork.B3
open Lean.Grind Chords T4 T4.QE
variable {F : Type} [Field F] {S : RealSlice F} {X Y Z T : Type}
  {H : X → Y → Z → Prop} {n m k L : Nat}
  {R : Realization F H} {a : X × Y × Z → Pt F} {b : X → Pt F}

def Duo (S : RealSlice F) (n : Nat) (H : X → Y → Z → Prop) :=
  ∃ R R' : Realization F H, Table R S n ∧ Table R' S n ∧ R.q=R'.q ∧ R.r=R'.r ∧
    ∀ x y z, H x y z → R.c x y z ≠ R'.c x y z

structure Partner (R : Realization F H) (S : RealSlice F)
    (b : X → Pt F) (a : X × Y × Z → Pt F) : Prop where
  second : Alternate R a
  key : ∀ x y z, H x y z → on (b x) (a (x,y,z))
  real : ∀ x, (b x).2 = S.star (b x).1
  different : ∀ x y z, H x y z → R.c x y z ≠ a (x,y,z)

omit [Field F] in
theorem color (a : T → Pt F) (K : T → Prop) (m : Nat) :
    ∃ U : Fin m → T → Prop,
      (∀ i t, U i t → K t) ∧
      (∀ i t s, U i t → U i s → a t=a s → t=s) ∧
      (∀ t, K t → AtMost (fiber a K (a t)) m → ∃ i, U i t) := by
  let q := fun c (u : AtMost (fiber a K c) m) => Classical.choose u
  let W := fun (i : Fin m) (c : Pt F) (t : T) =>
    ∃ (u : AtMost (fiber a K c) m) (p : fiber a K c t), q c u ⟨t,p⟩=i
  refine ⟨fun i t => W i (a t) t,?_,?_,?_⟩
  · rintro _ t ⟨_,p,_⟩
    exact p.1
  · intro i t s ht hs e
    change W i (a t) t at ht
    rw [e] at ht
    obtain ⟨u,p,h⟩ := ht
    obtain ⟨v,r,l⟩ := hs
    exact congrArg Subtype.val ((Classical.choose_spec u) (h.trans l.symm))
  · exact fun t p u => ⟨_,u,⟨p,rfl⟩,rfl⟩

omit [Field F] in
theorem manyKeys (b : X → Pt F) (xs : Labels X n) (pk : 0<k) :
    AtMost (fun c => ¬AtMost (fun x => b x=c) k) (n/k) := by
  apply AtMost.of_list
  intro l nd h
  obtain ⟨s,d,w,q⟩ := Cutting.packets nd h
  have a : AtMost (fun z => z∈s) n :=
    AtMost.byCode (fun z => xs.f z.2) (by
      intro z v hz hv e
      have i := xs.inj e
      exact Prod.ext ((w _ hz).2.symm.trans ((congrArg b i).trans (w _ hv).2)) i)
  exact (Nat.le_div_iff_mul_le pk).mpr (Nat.le_trans
    (Nat.mul_le_mul_left _ (Nat.le_succ _)) (Nat.le_trans q (a.list s d fun _ g => g)))

def clean (R : Realization F H) (b : X → Pt F) (t : X × Y × Z) :=
  entries H t ∧ b t.1 ≠ R.q t.2.1 ∧ b t.1 ≠ R.r t.2.2

theorem coincident (t : Table R S n) (b : X → Pt F) :
    AtMost (fun w => entries H w ∧ ¬clean R b w) (2*n) := by
  obtain ⟨xs⟩ := t.xs
  obtain ⟨_,iq,ir⟩ := t.sep.inj
  have y : AtMost (fun w => entries H w ∧ b w.1=R.q w.2.1) n := by
    apply AtMost.byCode (fun w => xs.f w.1)
    rintro ⟨x,y,z⟩ ⟨x',y',z'⟩ ⟨h,r⟩ ⟨g,s⟩ e
    obtain rfl : x=x' := xs.inj e
    obtain rfl : y=y' := iq (r.symm.trans s)
    exact Prod.ext rfl (Prod.ext rfl (t.lat.z h g))
  have z : AtMost (fun w => entries H w ∧ b w.1=R.r w.2.2) n := by
    apply AtMost.byCode (fun w => xs.f w.1)
    rintro ⟨x,y,z⟩ ⟨x',y',z'⟩ ⟨h,r⟩ ⟨g,s⟩ e
    obtain rfl : x=x' := xs.inj e
    obtain rfl : z=z' := ir (r.symm.trans s)
    exact Prod.ext rfl (Prod.ext (t.lat.y h g) rfl)
  rw [Nat.two_mul]
  apply (y.union z).weaken
  rintro w ⟨h,t⟩
  by_cases v : b w.1=R.q w.2.1
  · exact .inl ⟨h,v⟩
  · exact .inr ⟨h,Classical.byContradiction (fun g => t ⟨h,v,g⟩)⟩

end UnitCircleNetwork.B3
namespace UnitCircleNetwork.B3
open Lean.Grind Chords T4 T4.QE
variable {F : Type} [Field F] {S : RealSlice F} {X Y Z : Type}
  {H : X → Y → Z → Prop} {n m k L : Nat}
  {R : Realization F H} {a : X × Y × Z → Pt F} {b : X → Pt F}

def Budget (S : RealSlice F) (n L : Nat) : Prop :=
  ∀ {X Y Z : Type} {H : X → Y → Z → Prop}, Duo S n H → AtMost (entries H) L

theorem Partner.piece (w : Partner R S b a) (t : Table R S n)
    {I : X → Prop} {P : X × Y × Z → Prop}
    (ub : ∀ x x', I x → I x' → b x=b x' → x=x')
    (ua : ∀ v v', P v → P v' → a v=a v' → v=v')
    (ok : ∀ v, P v → clean R b v) (h : Budget S n L) :
    AtMost (fun v => P v ∧ I v.1) L := by
  let A := {x // I x}
  let G := fun (x : A) y z => P (x.val,y,z)
  have p : ∀ x y z, G x y z → H x.val y z :=
    fun _ _ _ e => (ok _ e).1
  let U : Realization F G := {
    p := fun x => R.p x.val, q := R.q, r := R.r, c := fun x => R.c x.val
    tri := fun _ _ _ e => R.tri _ _ _ (p _ _ _ e)
    distinct := by
      intro x y z x' y' z' e f j
      obtain ⟨u,v,l⟩ := R.distinct _ _ _ _ _ _ (p _ _ _ e) (p _ _ _ f) j
      exact ⟨Subtype.ext u,v,l⟩ }
  let V : Realization F G := {
    p := fun x => b x.val, q := R.q, r := R.r, c := fun x y z => a (x.val,y,z)
    tri := by
      intro x y z e
      have g := p _ _ _ e
      obtain ⟨q,r⟩ := w.second _ _ _ g
      exact ⟨w.key _ _ _ g,q,r,(ok _ e).2.1,(R.tri _ _ _ g).2.2.2.2.1,(ok _ e).2.2⟩
    distinct := by
      intro x y z x' y' z' e f j
      have r : (x.val,y,z)=(x'.val,y',z') := ua _ _ e f j
      exact ⟨Subtype.ext (congrArg Prod.fst r),congrArg (fun d => d.2.1) r,
        congrArg (fun d => d.2.2) r⟩ }
  have g : Latin G := by
    constructor
    · intro _ _ _ _ e f; exact Subtype.ext (t.lat.x (p _ _ _ e) (p _ _ _ f))
    · intro _ _ _ _ e f; exact t.lat.y (p _ _ _ e) (p _ _ _ f)
    · intro _ _ _ _ e f; exact t.lat.z (p _ _ _ e) (p _ _ _ f)
  obtain ⟨xs⟩ := t.xs
  have us : Nonempty (Labels A n) :=
    ⟨⟨fun x => xs.f x.val, fun _ _ h => Subtype.ext (xs.inj h)⟩⟩
  have t₀ : Table U S n :=
    ⟨⟨fun s _ _ e => Subtype.ext (t.sep.p s e),t.sep.q,t.sep.r⟩,
      fun x => t.first x.val,t.second,t.third,g,us,t.ys,t.zs,t.pos⟩
  have iv : Function.Injective V.p :=
    fun x y e => Subtype.ext (ub _ _ x.property y.property e)
  have rv : ∀ x, (V.p x).2=S.star (V.p x).1 := fun x => w.real x.val
  have t₁ : Table V S n := by
    refine ⟨⟨?_,t.sep.q,t.sep.r⟩,rv,t.second,t.third,g,us,t.ys,t.zs,t.pos⟩
    intro s x y e
    cases s
    · exact S.yInj _ iv rv e
    · exact S.xInj _ iv rv e
  obtain ⟨f,k⟩ := h (H:=G) ⟨U,V,t₀,t₁,rfl,rfl,fun _ _ _ e => w.different _ _ _ (p _ _ _ e)⟩
  refine ⟨fun z => f ⟨(⟨z.val.1,z.property.2⟩,z.val.2),z.property.1⟩,?_⟩
  intro v v' e
  exact Subtype.ext (congrArg (fun t => (t.val.1.val,t.val.2)) (k e))

theorem Partner.fixed (w : Partner R S b a) (t : Table R S n)
    {P : X × Y × Z → Prop}
    (ua : ∀ v v', P v → P v' → a v=a v' → v=v')
    (ok : ∀ v, P v → clean R b v) (c : Pt F) :
    AtMost (fun v => P v ∧ b v.1=c) (n*2) := by
  obtain ⟨ys⟩ := t.ys
  have u := rows (Q:=fun y => centers c (R.q y))
    (AtMost.byCode (P:=fun _ => True) ys.f fun _ _ _ _ h => ys.inj h)
    (fun _ _ => centerCount _ _)
  have point : ∀ v, P v ∧ b v.1=c → centers c (R.q v.2.1) (a v) := by
    rintro ⟨x,y,z⟩ ⟨e,rfl⟩
    have g := (ok _ e).1
    exact ⟨(ok _ e).2.1,w.key _ _ _ g,(w.second _ _ _ g).1⟩
  obtain ⟨f,j⟩ := u
  refine ⟨fun v => f ⟨(v.val.2.1,a v.val),trivial,point _ v.property⟩,?_⟩
  intro v v' e
  exact Subtype.ext (ua _ _ v.property.1 v'.property.1
    (congrArg (fun w => w.val.2) (j e)))

end UnitCircleNetwork.B3
namespace UnitCircleNetwork.B3
open Lean.Grind Chords T4 T4.QE
variable {F : Type} [Field F] {S : RealSlice F} {X Y Z : Type}
  {H : X → Y → Z → Prop} {n m k L W : Nat}
  {R : Realization F H} {a : X × Y × Z → Pt F} {b : X → Pt F}

theorem Partner.keyCost (w : Partner R S b a) (t : Table R S n)
    {P : X × Y × Z → Prop}
    (ua : ∀ v v', P v → P v' → a v=a v' → v=v')
    (ok : ∀ v, P v → clean R b v) (h : Budget S n L) (pk : 0<k) :
    AtMost P ((n/k)*(n*2)+k*L) := by
  obtain ⟨I,_,i,c⟩ := color b (fun _ => True) k
  have u := manyKeys b (Classical.choice t.xs) pk
  have q := u.proj (Q:=fun c v => P v ∧ b v.1=c) (fun c _ => w.fixed t ua ok c)
  have l := AtMost.exists_fin (fun j v => P v ∧ I j v.1)
    (fun j => w.piece t (i j) ua ok h)
  refine (q.union l).weaken ?_
  intro v e
  by_cases g : AtMost (fun x => b x=b v.1) k
  · obtain ⟨j,z⟩ := c v.1 trivial (g.weaken fun _ a => a.2)
    exact .inr ⟨j,e,z⟩
  · exact .inl ⟨_,g,e,rfl⟩

theorem Partner.cost (w : Partner R S b a) (t : Table R S n)
    (loss : AtMost (fun v => entries H v ∧ ¬AtMost (fiber a (entries H) (a v)) m) W)
    (h : Budget S n L) (pk : 0<k) :
    AtMost (entries H) (2*n+m*((n/k)*(n*2)+k*L)+W) := by
  obtain ⟨I,_,i,c⟩ := color a (entries H) m
  let P := fun j v => I j v ∧ clean R b v
  have u := AtMost.exists_fin P (fun j => w.keyCost t
    (fun _ _ p q => i j _ _ p.1 q.1) (fun _ p => p.2) h pk)
  refine (((coincident t b).union u).union loss).weaken ?_
  intro v e
  by_cases g : clean R b v
  · by_cases s : AtMost (fiber a (entries H) (a v)) m
    · obtain ⟨j,x⟩ := c v e s
      exact .inl (.inr ⟨j,x,g⟩)
    · exact .inr ⟨e,s⟩
  · exact .inl (.inl ⟨e,g⟩)

end UnitCircleNetwork.B3
namespace UnitCircleNetwork.B3
open Lean.Grind Chords T4 T4.QE Cutting
variable {F : Type} [Field F] {S : RealSlice F} {X Y Z : Type}
  {H : X → Y → Z → Prop} {n m k L W p s B C e : Nat}
  {R : Realization F H} {a : X × Y × Z → Pt F} {b : X → Pt F}

def Reduced (S : RealSlice F) (s C : Nat) :=
  ∀ {X Y Z : Type} {H : X → Y → Z → Prop} {n : Nat}, Duo S n H →
    ∃ L, AtMost (entries H) L ∧ L^s*n ≤ C^s*(n^2)^s

def bill (B C : Nat) := 2+4*B+2*B*C

theorem Reduced.scale (h : Reduced S s C) (ps : 0<s) (hp : 0<p) (pn : p^(4*s) ≤ n) :
    Budget S n (C*n^2/p^4) := by
  intro X Y Z H g
  obtain ⟨L,u,v⟩ := h g
  refine u.increase ((Nat.le_div_iff_mul_le (Nat.pow_pos hp)).mpr ?_)
  apply (Nat.pow_le_pow_iff_left (Nat.ne_of_gt ps)).mp
  rw [Nat.mul_pow,Nat.mul_pow C,←Nat.pow_mul p]
  exact Nat.le_trans (Nat.mul_le_mul_left _ pn) v

theorem netCost (pn : p≤n) (m0 : m ≤ B*(2*p)) :
    (2*n + m*((n/p^2)*(n*2)+p^2*(C*n^2/p^4)))*p ≤ bill B C * n^2 := by
  rw [Nat.mul_add m,Nat.add_mul,Nat.add_mul _ _ p,bill,Nat.add_mul,Nat.add_mul _ _ (n^2)]
  have l : 2*n*p ≤ 2*n^2 := by
    rw [Nat.mul_assoc,Nat.pow_two];exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ pn)
  have h : m*((n/p^2)*(n*2))*p ≤ 4*B*n^2 := by
    apply Nat.le_trans (Nat.mul_le_mul_right p (Nat.mul_le_mul_right _ m0))
    calc
      _ = 4*B*n*(n/p^2*p^2) := by
        rw [Nat.pow_two p,show (4:Nat)=2*2 by decide];ac_rfl
      _ ≤ 4*B*n*n := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
      _ = _ := by rw [Nat.pow_two,Nat.mul_assoc]
  have t : m*(p^2*(C*n^2/p^4))*p ≤ 2*B*C*n^2 := by
    apply Nat.le_trans (Nat.mul_le_mul_right p (Nat.mul_le_mul_right _ m0))
    calc
      _ = 2*B*(C*n^2/p^4*p^4) := by
        let a := C*n^2/p^4
        change B*(2*p)*(p^2*a)*p=2*B*(a*p^4)
        rw [Nat.pow_succ p 3,Nat.pow_succ p 2];ac_rfl
      _ ≤ 2*B*(C*n^2) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
      _ = _ := by rw [Nat.mul_assoc (2*B)]
  omega

theorem Partner.recover (w : Partner R S b a) (t : Table R S n)
    (hs : Reduced S s C) (ps : 0<s) (pe : 0<e)
    (u : GoodRemoval (entries H) a n (4*s) e B) :
    ∃ L, AtMost (entries H) L ∧
      L^(max (4*s) e)*n ≤ (2*(2*bill B C+B))^(max (4*s) e)*(n^2)^(max (4*s) e) := by
  obtain ⟨M,W,loss,m',z⟩ := u
  have pd : 0<4*s := by omega
  obtain ⟨p,hp,pn,np⟩ := root_scale t.pos pd
  have m0 : M ≤ B*(2*p) := by
    apply (Nat.pow_le_pow_iff_left (Nat.ne_of_gt pd)).mp
    rw [Nat.mul_pow]
    exact Nat.le_trans m' (Nat.mul_le_mul_left _ (Nat.le_of_lt np))
  have r := w.cost t loss (hs.scale ps hp pn) (Nat.pow_pos (n:=2) hp)
  have v := saved (Nat.le_of_lt np)
    (netCost (C:=C) (Nat.le_trans (Nat.le_pow pd) pn) m0)
  rw [←Nat.mul_assoc 2 _ (n^2)] at v
  rw [←Nat.mul_pow] at z
  exact ⟨_,r,addPower (weakenPower t.pos pd (Nat.le_max_left _ e) v)
    (weakenPower t.pos pe (Nat.le_max_right (4*s) _) z)⟩

theorem reduce [IsCharP F 0] (D : Grid.Split S) (big : Large F)
    (ps : 0<s) (h : Reduced S s C) :
    ∃ u A : Nat, 0<u ∧ ∀ {X Y Z : Type} {H : X → Y → Z → Prop} {n : Nat}
       {R : Realization F H} {b : X → Pt F} {a : X × Y × Z → Pt F},
      Table R S n → Partner R S b a →
      ∃ L, AtMost (entries H) L ∧ L^u*n ≤ A^u*(n^2)^u := by
  obtain ⟨e,B,pe,v⟩ := removeRich D big (show 0<4*s by omega)
  refine ⟨max (4*s) e,2*(2*bill B C+B),by omega,?_⟩
  exact fun t w => w.recover t h ps pe (v t w.second)

end UnitCircleNetwork.B3

namespace UnitCircleNetwork.B3
open Lean.Grind Chords Chords.Jets Chords.Jets.Marked Chords.T3Fiber
  T4 T4.QE T4.QE.Packets T4.Atoms Cutting
variable {F X Y Z : Type} [Field F] {S : RealSlice F} {H : X → Y → Z → Prop}
  {R R' : Realization F H} {n e h k m l : Nat}
  {p q : X → Pt F} {u : Y → Pt F}

def reversible (i : Pair F) := Step i.1 i.2

theorem dualTable [IsCharP F 0] (D : Grid.Split S) (big : Large F) :
    ∃ cost, ∀ {X Y Z : Type} {H : X → Y → Z → Prop} {R R' : Realization F H}
      {n : Nat}, Pairing S n R R' → Occ.Dual R cost := by
  have g : Packets.Uniform (fun i _ q r => reversible (F:=F) i q r) := by
    intro I C π v _ _ _ _ q r
    have a : Point C (fun j => (π j).1) :=
      ⟨v (fun i => i.1.1),v (fun i => i.1.2)⟩
    have b : Point C (fun j => (π j).2) :=
      ⟨v (fun i => i.2.1),v (fun i => i.2.2)⟩
    exact (routeFormula D.closed big.infinite a b q r).both
      (routeFormula D.closed big.infinite a b r q)
  obtain ⟨c,u⟩ := Packets.dual D.closed big (W:=reversible) g
    (fun i q => ⟨4,(Route.bound i.1 i.2 q).weaken (fun _ h => h.1)⟩)
    (fun i r => ⟨4,(Route.bound i.1 i.2 r).weaken (fun _ h => h.2)⟩)
  refine ⟨c,?_⟩
  intro X Y Z H R R' n b
  exact u (fun x => (R.p x,R'.p x)) (fun _ _ _ a => (b.turn a).1)

theorem reduced [IsCharP F 0] (D : Grid.Split S) (big : Large F) :
    ∃ s M : Nat, 0<s ∧ Reduced S s M := by
  obtain ⟨cost,move⟩ := dualTable D big
  obtain ⟨d,small⟩ := low D big
  obtain ⟨E,C,pe,pc,occ⟩ := Occ.menuOccupancy D big
    (unconditional D.closed big D.nonreal) cost d
  obtain ⟨t,L,pt,save⟩ := small C E pe
  refine ⟨E+t,2*(3*C+L),by omega,?_⟩
  intro X Y Z H n duo
  obtain ⟨R,R',a,a',eq,er,ne⟩ := duo
  obtain ⟨sx⟩ := a.xs
  obtain ⟨sy⟩ := a.ys
  obtain ⟨sz⟩ := a.zs
  obtain ⟨h,b,k⟩ := threshold n C a.pos pe
  obtain ⟨A,P,Q,busy,u⟩ := Occ.Prune.prune H sx sy sz h
  have tab := Occ.subtable a (Occ.from_labels sx A)
    (Occ.from_labels sy P) (Occ.from_labels sz Q) a.pos
  have tab' := Occ.subtable a' (Occ.from_labels sx A)
    (Occ.from_labels sy P) (Occ.from_labels sz Q) a.pos
  have pair : Pairing S n (Occ.subR R A P Q) (Occ.subR R' A P Q) :=
    ⟨tab,tab',funext (fun _ => congrFun eq _),funext (fun _ => congrFun er _),
      fun _ _ _ e => ne _ _ _ e⟩
  obtain ⟨j,w,x,_,z⟩ := (occ tab busy (move pair)).resolve_left k
  apply Cost.reinsert a.pos pe pt b u
  have cap : ((max j 1)^2)^E*n ≤ C^E*n^E := by
    by_cases p : 1 ≤ j
    · simpa only [Nat.max_eq_left p] using w
    rw [Nat.max_eq_right (by omega : j≤1),Nat.one_pow,Nat.one_mul]
    exact Nat.le_trans (Nat.le_pow pe)
      (by simpa using Nat.mul_le_mul_right (n^E) (Nat.one_le_pow E C pc))
  exact save pair (by omega) cap
    (fun f q v => (x.tight f q v).increase (Nat.le_max_left _ _))
    (fun p q => (z p q).increase (Nat.le_max_left _ _))

theorem partner [IsCharP F 0] (D : Grid.Split S) (big : Large F) :
    ∃ s M : Nat, 0<s ∧ ∀ {X Y Z : Type} {H : X → Y → Z → Prop} {n : Nat}
       {R : Realization F H} {b : X → Pt F} {a : X × Y × Z → Pt F},
      Table R S n → Partner R S b a → Cost H n s M := by
  obtain ⟨_,_,ps,z⟩ := reduced D big
  exact reduce D big ps z

end UnitCircleNetwork.B3
