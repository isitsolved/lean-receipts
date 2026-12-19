import CapInteriorArea101

/-!
# Integer coordinates of every actual descendant square

The count of cells hit by an oblique strip is obtained by a congruence
on the vertical index, with axes exchangeable. Closed cell boundaries
are allowed for the incidence witnesses, but atoms retain their
original half-open assignment.
-/
namespace CapRows101
open Lean.Grind CapChart101 CapRank101 CapBinary101 CapWide101 CapProjection101
  CapShift101 CapSupport101 CapSlide101 CapJet101
noncomputable section
open Classical
set_option maxHeartbeats 950000
variable {R : Type} [Field R] [LE R] [LT R]
  [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]

open CapProduct101 CapPlaced101 CapUI101 CapStrip101
variable {root a b : Tag} {k n i j : Nat} {J h s t B : R}

theorem nodup (k : Nat) (root : Tag) : (rows k root).Nodup := by
  induction k with
  | zero => simp [rows]
  | succ k ih =>
    rw [rows_next,List.nodup_iff_pairwise_ne,List.pairwise_flatMap]
    refine ⟨fun a _ => children_nodup a,ih.imp ?_⟩
    intro a b hab x hx y hy he
    subst y
    exact hab (parent_unique hx hy)

theorem nest (ha : a∈rows k root) : Nest root a ∧ a.2.length=root.2.length+k := by
  induction k generalizing a with
  | zero =>
    simp [rows] at ha
    subst a
    exact ⟨⟨rfl,List.prefix_refl _⟩,rfl⟩
  | succ k ih =>
    rw [rows_next] at ha
    obtain ⟨b,hb,hba⟩ := List.mem_flatMap.mp ha
    obtain ⟨⟨h₁,h₂⟩,h₃⟩ := ih hb
    have hn := children_nest hba
    exact ⟨⟨h₁.trans hn.1,h₂.trans hn.2⟩,by rw [children_depth hba,h₃];omega⟩

theorem same_lo (hJ : 0<J) (ha : a∈rows k root) (hb : b∈rows k root)
    (he : (tile J 0 a).lo=(tile J 0 b).lo) : a=b := by
  obtain ⟨⟨h₁,_⟩,h₂⟩ := nest ha
  obtain ⟨⟨h₃,_⟩,h₄⟩ := nest hb
  have hx := tile_lo hJ 0 a
  rw [he] at hx
  have hg := h₁.symm.trans h₃
  have hh := nest_of_half hx (tile_lo hJ 0 b) hg (by omega)
  exact Prod.ext hg (hh.2.eq_of_length_le (by omega))

structure Grid (T U : Tile R) (k i j : Nat) : Prop where
  mx : i < 2^k
  my : j < 2^k
  side : U.side=T.side*width 1 k
  x : U.lo.1=T.lo.1+T.side*(cnt R i*width 1 k)
  y : U.lo.2=T.lo.2+T.side*(cnt R j*width 1 k)

def twiceBit (i : Nat) (x : Bool) := if x then i+i+1 else i+i

theorem twice_bound (hi : i<2^k) (x : Bool) : twiceBit i x<2^(k+1) := by
  rw [Nat.pow_succ]
  unfold twiceBit
  split <;> omega

theorem bit_move (a s t : R) (x : Bool) (k i : Nat)
    (hs : s=t*width 1 k) :
    move (a+t*(cnt R i*width 1 k)) s x =
      a+t*(cnt R (twiceBit i x)*width 1 (k+1)) := by
  have h₁ := halve s
  have h₂ := halve (width 1 k : R)
  cases x
  · simp only [move,twiceBit,Bool.false_eq_true,if_false,cnt_add,CapShift101.width]
    grind
  · simp only [move,twiceBit,if_true,cnt_succ,cnt_add,CapShift101.width]
    grind

theorem Grid.step {T U : Tile R} (h : Grid T U k i j) (d : Digit) :
    Grid T (U.child d) (k+1) (twiceBit i d.1) (twiceBit j d.2) := by
  refine ⟨twice_bound h.mx _,twice_bound h.my _,?_,?_,?_⟩
  · change U.side/2=T.side*width 1 (k+1)
    rw [CapShift101.width]
    have := halve U.side
    have := halve (width 1 k : R)
    have := h.side
    grind
  · change move U.lo.1 U.side d.1=_
    rw [h.x]
    exact bit_move _ _ _ _ _ _ h.side
  · change move U.lo.2 U.side d.2=_
    rw [h.y]
    exact bit_move _ _ _ _ _ _ h.side

theorem grid (J : R) (ha : a∈rows k root) :
    ∃ i j, Grid (tile J 0 root) (tile J 0 a) k i j := by
  induction k generalizing a with
  | zero =>
    simp [rows] at ha
    subst a
    exact ⟨0,0,by decide,by decide,by rw [CapShift101.width];grind,
      by rw [cnt_zero];grind,by rw [cnt_zero];grind⟩
  | succ k ih =>
    rw [rows_next] at ha
    obtain ⟨b,hb,hba⟩ := List.mem_flatMap.mp ha
    obtain ⟨i,j,hij⟩ := ih hb
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp hba
    rw [tile_extend]
    exact ⟨_,_,hij.step d⟩

def Interval (h : R) (i : Nat) (x : R) :=
  cnt R i*h ≤ x ∧ x≤cnt R i*h+h

theorem Grid.coord {T U : Tile R} {z : R×R} (g : Grid T U k i j)
    (ht : 0<T.side) (hz : Closed U z) :
    Interval (width 1 k) i (norm T z).1 ∧ Interval (width 1 k) j (norm T z).2 := by
  obtain ⟨h₁,h₂⟩ := norm_id ht z
  have := g.x
  have := g.y
  have := g.side
  unfold Interval
  unfold Closed at hz
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> apply le_mul_cancel ht <;> grind

def flip {α : Type} (sw : Bool) (p : α×α) := if sw then (p.2,p.1) else p

theorem flip_eq {α : Type} (sw : Bool) {p q : α×α} (h : flip sw p=flip sw q) : p=q := by
  cases sw <;> simp [flip] at h <;> grind

def linear (sw : Bool) (t : R) (p : R×R) :=
  t*(flip sw p).1+(flip sw p).2

def Hits (sw : Bool) (t s B : R) (T U : Tile R) (k : Nat) :=
  ∃ z, Closed U z ∧ Box (B*width 1 k) (linear sw t (norm T z)-s)

def code (sw : Bool) (n : Nat) (p : Nat×Nat) :=
  (flip sw p).2%n+n*(flip sw p).1

theorem code_mod {sw : Bool} {p q : Nat×Nat} (hn : 0<n)
    (he : code sw n p = code sw n q) :
    (flip sw p).1=(flip sw q).1 ∧ (flip sw p).2%n=(flip sw q).2%n := by
  have hp := (Nat.div_mod_unique hn).mpr
    (show (flip sw p).2%n+n*(flip sw p).1=code sw n p ∧ (flip sw p).2%n<n from
      ⟨rfl,Nat.mod_lt _ hn⟩)
  have hq := (Nat.div_mod_unique hn).mpr
    (show (flip sw q).2%n+n*(flip sw q).1=code sw n q ∧ (flip sw q).2%n<n from
      ⟨rfl,Nat.mod_lt _ hn⟩)
  grind

theorem code_bound {sw : Bool} {p : Nat×Nat} (hn : 0<n)
    (hi : p.1<2^k) (hj : p.2<2^k) :
    code sw n p<n*2^k := by
  have hh : (flip sw p).1+1≤2^k := by cases sw <;> simp [flip] <;> omega
  have h₁ := Nat.mul_le_mul_left n hh
  rw [Nat.mul_add,Nat.mul_one] at h₁
  have h₂ := Nat.mod_lt (flip sw p).2 hn
  unfold code
  omega

theorem mod_gap {a b n : Nat} (he : a%n=b%n) (hl : a<b) : a+n≤b := by
  have h₁ := Nat.mod_add_div a n
  have h₂ := Nat.mod_add_div b n
  have h₃ : a/n+1≤b/n := by
    apply Classical.byContradiction
    intro hn
    have := Nat.mul_le_mul_left n (by omega : b/n≤a/n)
    omega
  have h₄ := Nat.mul_le_mul_left n h₃
  rw [Nat.mul_add,Nat.mul_one] at h₄
  omega

theorem gap_exclude {x y : R} (hh : 0<h) (hi : Interval h i x) (hj : Interval h j y)
    (hs : Box (s*h) (x-y)) (hb : s+1<cnt R n) : ¬ i+n≤j := by
  intro hn
  have h₁ := cnt_mono (R:=R) hn
  rw [cnt_add] at h₁
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_right h₁ (by grind : 0≤h)
  have h₃ := OrderedRing.mul_pos (by grind : 0<cnt R n-(s+1)) hh
  unfold Interval Box at *
  grind

theorem gap_eq {x y : R} (hh : 0<h) (hi : Interval h i x) (hj : Interval h j y)
    (hs : Box (s*h) (x-y)) (hb : s+1<cnt R n) (he : i%n=j%n) : i=j := by
  have h₁ := gap_exclude hh hi hj hs hb
  have h₂ := gap_exclude hh hj hi (by unfold Box at *;grind : Box (s*h) (y-x)) hb
  have h₃ := mod_gap he
  have h₄ := mod_gap he.symm
  omega

theorem strip_eq {x y : R×R} (hh : 0<h) (ht : Box 1 t) (hb : 2*B+2<cnt R n)
    {p q : Nat×Nat} (hx : Interval h p.1 x.1 ∧ Interval h p.2 x.2)
    (hy : Interval h q.1 y.1 ∧ Interval h q.2 y.2)
    (hx' : Box (B*h) (t*x.1+x.2-s)) (hy' : Box (B*h) (t*y.1+y.2-s))
    (he : p.1=q.1 ∧ p.2%n=q.2%n) : p=q := by
  have h₁ : Box h (x.1-y.1) := by
    have h₂ := hx.1
    rw [he.1] at h₂
    have h₃ := hy.1
    unfold Interval Box at *
    grind
  have h₂ := box_mul ht h₁
  have h₃ : Box ((2*B+1)*h) (x.2-y.2) := by unfold Box at *;grind
  exact Prod.ext he.1 (gap_eq hh hx.2 hy.2 h₃ (by grind : 2*B+1+1<cnt R n) he.2)

theorem strip_code {x y : R×R} (sw : Bool) (hh : 0<h) (ht : Box 1 t)
    (hn : 0<n) (hb : 2*B+2<cnt R n)
    {p q : Nat×Nat} (hx : Interval h p.1 x.1 ∧ Interval h p.2 x.2)
    (hy : Interval h q.1 y.1 ∧ Interval h q.2 y.2)
    (hx' : Box (B*h) (linear sw t x-s)) (hy' : Box (B*h) (linear sw t y-s))
    (he : code sw n p=code sw n q) : p=q := by
  apply flip_eq sw
  have e (u : Nat×Nat) (v : R×R) (hu : Interval h u.1 v.1 ∧ Interval h u.2 v.2) :
      Interval h (flip sw u).1 (flip sw v).1 ∧ Interval h (flip sw u).2 (flip sw v).2 := by
    cases sw
    · exact hu
    · exact ⟨hu.2,hu.1⟩
  exact strip_eq hh ht hb (e p x hx) (e q y hy) hx' hy' (code_mod hn he)

theorem strip_count (hJ : 0<J) (sw : Bool) (ht : Box 1 t)
    (hn : 0<n) (hb : 2*B+2<cnt R n) (active : Tag → Prop)
    (hh : ∀ a∈rows k root, active a →
      Hits sw t s B (tile J 0 root) (tile J 0 a) k) :
    (choose (rows k root) active).length ≤ n*2^k := by
  let A := choose (rows k root) active
  let T := tile J 0 root
  have hp := tile_pos hJ 0 root
  have witness (a : Tag) : ∃ p : Nat×Nat, a∈A → Grid T (tile J 0 a) k p.1 p.2 := by
    by_cases h : a∈A
    · obtain ⟨i,j,hg⟩ := grid J ((mem_choose _ _).mp h).1
      exact ⟨(i,j),fun _ => hg⟩
    · exact ⟨(0,0),fun h' => False.elim (h h')⟩
  let p : Tag → Nat×Nat := fun a => Classical.choose (witness a)
  let key (a : Tag) := code sw n (p a)
  have hg (a : Tag) (ha : a∈A) : Grid T (tile J 0 a) k (p a).1 (p a).2 :=
    Classical.choose_spec (witness a) ha
  have hkey (a : Tag) (ha : a∈A) : key a∈List.range (n*2^k) :=
    List.mem_range.mpr (code_bound hn (hg a ha).mx (hg a ha).my)
  have inj (a : Tag) (ha : a∈A) (b : Tag) (hb' : b∈A) (he : key a=key b) : a=b := by
    obtain ⟨ra,aa⟩ := (mem_choose _ _).mp ha
    obtain ⟨rb,ab⟩ := (mem_choose _ _).mp hb'
    obtain ⟨x,hx,hx'⟩ := hh a ra aa
    obtain ⟨y,hy,hy'⟩ := hh b rb ab
    have h₁ := hg a ha
    have h₂ := hg b hb'
    have h₃ := strip_code sw (width_pos (by grind : (0:R)<1) k) ht hn hb
      (p:=p a) (q:=p b) (x:=norm T x) (y:=norm T y)
      (h₁.coord hp hx) (h₂.coord hp hy) hx' hy' he
    apply same_lo hJ ra rb
    apply Prod.ext
    · rw [h₁.x,h₂.x,h₃]
    · rw [h₁.y,h₂.y,h₃]
  have hN : A.Nodup := (nodup k root).sublist (sub_choose _ _)
  have hm := mass_inj A (List.range (n*2^k)) key (fun _ => (1:R))
    (fun _ => by grind) hN hkey inj
  rw [mass_const,mass_const,List.length_range] at hm
  change A.length≤n*2^k
  apply Classical.byContradiction
  intro h
  have hm' := cnt_mono (R:=R) (by omega : n*2^k+1≤A.length)
  rw [cnt_succ] at hm'
  grind

theorem enough (ha : Accumulates R) (B : R) : ∃ n : Nat, 0<n ∧ 2*B+2<cnt R n := by
  obtain ⟨n,hn⟩ := CapContract101.above ha (by grind : (0:R)<1) (2*B+2)
  refine ⟨n+1,by omega,?_⟩
  rw [cnt_succ]
  grind

end
end CapRows101

#print axioms CapRows101.grid
#print axioms CapRows101.strip_count
