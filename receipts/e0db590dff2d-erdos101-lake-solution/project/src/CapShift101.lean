import CapShell101

/-!
# Three diagonal translates suffice for all buffered populations

A grid address is a top label and a finite word of binary pairs. The three
squares have side 6J, and are translated by a third of this side in both
coordinates at once. Doubling swaps the two nonzero offset classes modulo
one; the proof below works by linear inequalities, without floor functions.
All coordinates are those of the original physical chart.
-/

namespace CapShift101
open Lean.Grind CapChart101 CapRoles101 CapRank101 CapBinary101 CapWide101
  CapAnchors101 CapProjection101 CapGaps101 CapRecords101 CapTrace101 CapShell101

abbrev Digit := Bool × Bool
abbrev Tag := Fin 3 × List Digit

structure Tile (R : Type) where
  lo : R×R
  side : R

variable {R I : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

def move (a s : R) (b : Bool) : R := if b then a+s/2 else a

def Tile.child (T : Tile R) (b : Digit) : Tile R :=
  ⟨(move T.lo.1 T.side b.1, move T.lo.2 T.side b.2), T.side/2⟩

def Tile.down (T : Tile R) (p : List Digit) := p.foldl Tile.child T

def off (J t : R) (g : Fin 3) : R :=
  if g.val = 0 then t-J else if g.val = 1 then t-3*J else t-5*J

def top (J t : R) (g : Fin 3) : Tile R := ⟨(off J t g,off J t g),6*J⟩

def tile (J t : R) (a : Tag) : Tile R := (top J t a.1).down a.2

def Nest (a b : Tag) := a.1=b.1 ∧ a.2.IsPrefix b.2

def Closed (T : Tile R) (z : R×R) : Prop :=
  (T.lo.1 ≤ z.1 ∧ z.1 ≤ T.lo.1+T.side) ∧
  (T.lo.2 ≤ z.2 ∧ z.2 ≤ T.lo.2+T.side)

def Half (T : Tile R) (z : R×R) : Prop :=
  (T.lo.1 ≤ z.1 ∧ z.1 < T.lo.1+T.side) ∧
  (T.lo.2 ≤ z.2 ∧ z.2 < T.lo.2+T.side)

def Deep (T : Tile R) (z : R×R) : Prop :=
  (T.side ≤ 8*(z.1-T.lo.1) ∧ 8*(z.1-T.lo.1) ≤ 7*T.side) ∧
  (T.side ≤ 8*(z.2-T.lo.2) ∧ 8*(z.2-T.lo.2) ≤ 7*T.side)

def Separate (T U : Tile R) : Prop := ∀ z, Closed T z → Closed U z → False

def width (s : R) : Nat → R
  | 0 => s
  | n+1 => width s n/2

variable {J t s r A F : R} {T U : Tile R} {z y : R×R} {a b : Tag}

theorem halve (s : R) : s/2*2=s := Field.div_mul_cancel (by grind)

theorem width_pos (hs : 0 < s) (n : Nat) : 0 < width s n := by
  induction n with
  | zero => exact hs
  | succ n ih => rw [width]; have := halve (width s n); grind

theorem shrink {s r : R} (ha : Accumulates R) (hr : 0 < r) :
    ∃ n : Nat, width s n < r := by
  by_cases hs : s < r
  · exact ⟨0,hs⟩
  have hs' : 0 < s := by grind
  have he : r/s*s=r := Field.div_mul_cancel (by grind)
  have hl : 0 < r/s := by
    apply Classical.byContradiction; intro hn
    have := OrderedRing.mul_le_mul_of_nonneg_right (by grind : r/s ≤ 0) (by grind : 0 ≤ s)
    grind
  obtain ⟨k,hk⟩ := ha _ hl
  rw [← mul_cnt] at hk
  have hb := OrderedRing.mul_le_mul_of_nonneg_right hk (by grind : 0 ≤ s)
  have h₁ : s ≤ r * cnt R k := by
    rw [← he]
    grind
  apply Classical.byContradiction
  intro hh
  have h₂ (n : Nat) : width s n + r * cnt R n ≤ s := by
    induction n with
    | zero => rw [cnt_zero,width]; grind
    | succ n ih =>
      have h₃ : r ≤ width s (n+1) := by
        apply Classical.byContradiction
        intro h
        exact hh ⟨n+1,by grind⟩
      have h₄ := halve (width s n)
      rw [cnt_succ,width]
      rw [width] at h₃
      grind
  have := h₂ k
  have := width_pos hs' k
  grind

theorem fit (ha : Accumulates R) (hr : 0 < r) (hs : r ≤ s) :
    ∃ n, r ≤ width s n ∧ width s n < 2*r := by
  obtain ⟨n,hn⟩ := shrink (s := s) ha hr
  induction n with
  | zero => rw [width] at hn; grind
  | succ n ih =>
    by_cases h : width s n < r
    · exact ih h
    rw [width] at hn
    have := halve (width s n)
    exact ⟨n,by grind,by grind⟩

theorem Deep.half (h : Deep T z) (hp : 0 < T.side) : Half T z := by
  unfold Deep Half at *
  grind

theorem Half.closed (h : Half T z) : Closed T z := by
  unfold Half Closed at *
  grind

theorem Half.pos (h : Half T z) : 0 < T.side := by
  unfold Half at h
  grind

theorem closed_distance (hz : Closed T z) (hy : Closed T y) :
    square T.side z y := by
  unfold Closed square Box at *
  grind

theorem move_bounds (a : R) (hs : 0 < s) (b : Bool) :
    a ≤ move a s b ∧ move a s b + s/2 ≤ a+s := by
  have := halve s
  unfold move
  split <;> grind

theorem parent_closed (hs : 0 < T.side) (d : Digit)
    (h : Closed (T.child d) z) : Closed T z := by
  have := move_bounds T.lo.1 hs d.1
  have := move_bounds T.lo.2 hs d.2
  unfold Closed Tile.child at *
  grind

theorem parent_half (d : Digit) (h : Half (T.child d) z) : Half T z := by
  have hp : 0 < T.side := by
    have := h.pos
    have := halve T.side
    unfold Tile.child at *
    grind
  have := move_bounds T.lo.1 hp d.1
  have := move_bounds T.lo.2 hp d.2
  unfold Half Tile.child at *
  grind

theorem down_pos (hs : 0 < T.side) (p : List Digit) : 0 < (T.down p).side := by
  induction p generalizing T with
  | nil => exact hs
  | cons d p ih =>
    apply ih (T := T.child d)
    have := halve T.side
    unfold Tile.child
    grind

theorem down_closed (hs : 0 < T.side) (p : List Digit) (h : Closed (T.down p) z) :
    Closed T z := by
  induction p generalizing T with
  | nil => exact h
  | cons d p ih => exact parent_closed hs d (ih (T := T.child d) (down_pos hs [d]) h)

theorem down_half (p : List Digit) (h : Half (T.down p) z) : Half T z := by
  induction p generalizing T with
  | nil => exact h
  | cons d p ih => exact parent_half d (ih (T := T.child d) h)

theorem tile_pos (hJ : 0 < J) (t : R) (a : Tag) : 0 < (tile J t a).side := by
  apply down_pos
  unfold top
  grind

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem Nest.down (h : Nest a b) (J t : R) :
    ∃ p, tile J t b=(tile J t a).down p := by
  obtain ⟨he,p,hp⟩ := h
  refine ⟨p,?_⟩
  unfold tile Tile.down
  rw [← hp,← he,List.foldl_append]

theorem Nest.closed (h : Nest a b) (hJ : 0 < J) (hz : Closed (tile J t b) z) :
    Closed (tile J t a) z := by
  obtain ⟨p,hp⟩ := h.down J t
  rw [hp] at hz
  exact down_closed (tile_pos hJ _ _) p hz

theorem Nest.half (h : Nest a b) (hz : Half (tile J t b) z) :
    Half (tile J t a) z := by
  obtain ⟨p,hp⟩ := h.down J t
  rw [hp] at hz
  exact down_half p hz

theorem locate (a x : R) (hx : a ≤ x ∧ x < a+s) :
    ∃ b : Bool, move a s b ≤ x ∧ x < move a s b+s/2 := by
  have := halve s
  by_cases h : x < a+s/2
  · exact ⟨false,hx.1,h⟩
  · refine ⟨true,?_⟩
    simp only [move, if_true]
    grind

theorem single_move (a x : R) (b c : Bool)
    (hb : move a s b ≤ x ∧ x < move a s b+s/2)
    (hc : move a s c ≤ x ∧ x < move a s c+s/2) : b=c := by
  cases b <;> cases c <;> simp [move] at * <;> grind

theorem child_at (h : Half T z) : ∃ d, Half (T.child d) z := by
  obtain ⟨b,hb⟩ := locate _ _ h.1
  obtain ⟨c,hc⟩ := locate _ _ h.2
  exact ⟨(b,c),hb,hc⟩

theorem single_child {c d : Digit} (hc : Half (T.child c) z)
    (hd : Half (T.child d) z) : c=d := by
  exact Prod.ext (single_move T.lo.1 z.1 c.1 d.1 hc.1 hd.1)
    (single_move T.lo.2 z.2 c.2 d.2 hc.2 hd.2)

theorem realize (h : Half T z) (n : Nat) :
    ∃ p : List Digit, p.length=n ∧ Half (T.down p) z := by
  induction n generalizing T with
  | zero => exact ⟨[],rfl,h⟩
  | succ n ih =>
    obtain ⟨d,hd⟩ := child_at h
    obtain ⟨p,hp,hh⟩ := ih hd
    exact ⟨d::p,by simp [hp],hh⟩

theorem prefix_of_half {p q : List Digit}
    (hp : Half (T.down p) z) (hq : Half (T.down q) z)
    (hl : p.length ≤ q.length) : p.IsPrefix q := by
  induction p generalizing T q with
  | nil => exact ⟨q,rfl⟩
  | cons c p ih =>
    cases q with
    | nil => simp at hl
    | cons d q =>
      have he := single_child (down_half (T := T.child c) p hp)
        (down_half (T := T.child d) q hq)
      subst d
      obtain ⟨r,hr⟩ := ih (T := T.child c) (q := q) hp hq (by simpa using hl)
      exact ⟨r,by rw [List.cons_append,hr]⟩

theorem nest_of_half (ha : Half (tile J t a) z) (hb : Half (tile J t b) z)
    (hg : a.1=b.1) (hl : a.2.length≤b.2.length) : Nest a b := by
  unfold tile at ha hb
  rw [hg] at ha
  exact ⟨hg,prefix_of_half ha hb hl⟩

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem width_shift (s : R) (n : Nat) : width (s/2) n=width s (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [width,ih]; rfl

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem down_width (T : Tile R) (p : List Digit) :
    (T.down p).side=width T.side p.length := by
  induction p generalizing T with
  | nil => rfl
  | cons d p ih =>
    change ((T.child d).down p).side=width T.side (p.length+1)
    rw [ih]
    exact width_shift _ _

def Third (s x y : R) :=
  3*(x-y)=s ∨ 3*(x-y)= -s ∨ 3*(x-y)=2*s ∨ 3*(x-y)= -2*s

def Aligned (T U : Tile R) :=
  T.side=U.side ∧ Third T.side T.lo.1 U.lo.1 ∧ Third T.side T.lo.2 U.lo.2

theorem third_step (x y p : R) (b c : Bool) (h : Third s x y)
    (hb : move x s b ≤ p ∧ p < move x s b+s/2)
    (hc : move y s c ≤ p ∧ p < move y s c+s/2) :
    Third (s/2) (move x s b) (move y s c) := by
  have := halve s
  unfold Third at *
  cases b <;> cases c <;> simp [move] at * <;> grind

theorem Aligned.child (h : Aligned T U) (c d : Digit)
    (hc : Half (T.child c) z) (hd : Half (U.child d) z) :
    Aligned (T.child c) (U.child d) := by
  obtain ⟨he,hx,hy⟩ := h
  unfold Half Tile.child at hd
  rw [← he] at hd
  unfold Aligned Tile.child
  rw [← he]
  exact ⟨rfl,third_step _ _ z.1 c.1 d.1 hx hc.1 hd.1,
    third_step _ _ z.2 c.2 d.2 hy hc.2 hd.2⟩

theorem Aligned.down (h : Aligned T U) {p q : List Digit}
    (hp : Half (T.down p) z) (hq : Half (U.down q) z)
    (hl : p.length=q.length) : Aligned (T.down p) (U.down q) := by
  induction p generalizing T U q with
  | nil => cases q with
    | nil => exact h
    | cons _ _ => simp at hl
  | cons c p ih =>
    cases q with
    | nil => simp at hl
    | cons d q =>
      have he := h.child c d (down_half (T := T.child c) p hp)
        (down_half (T := U.child d) q hq)
      exact ih he hp hq (by simpa using hl)

def Margin (s x p : R) := s ≤ 6*(p-x) ∧ 6*(p-x) ≤ 5*s

def Centered (T : Tile R) (z : R×R) :=
  Margin T.side T.lo.1 z.1 ∧ Margin T.side T.lo.2 z.2

theorem third_margin {x y p : R} (h : Third s x y)
    (hx : x ≤ p ∧ p < x+s) (hy : y ≤ p ∧ p < y+s) :
    Margin s x p ∨ Margin s y p := by
  unfold Third Margin at *
  grind

theorem Aligned.margin (h : Aligned T U) (ht : Half T z) (hu : Half U z) :
    (Margin T.side T.lo.1 z.1 ∨ Margin U.side U.lo.1 z.1) ∧
    (Margin T.side T.lo.2 z.2 ∨ Margin U.side U.lo.2 z.2) := by
  obtain ⟨he,hx,hy⟩ := h
  unfold Half at hu
  rw [← he] at hu ⊢
  exact ⟨third_margin hx ht.1 hu.1,third_margin hy ht.2 hu.2⟩

theorem three_centered {V : Tile R} (h₁ : Aligned T U) (h₂ : Aligned T V)
    (h₃ : Aligned U V) (ht : Half T z) (hu : Half U z) (hv : Half V z) :
    Centered T z ∨ Centered U z ∨ Centered V z := by
  have := h₁.margin ht hu
  have := h₂.margin ht hv
  have := h₃.margin hu hv
  unfold Centered
  grind

theorem tops :
    Aligned (top J t 0) (top J t 1) ∧ Aligned (top J t 0) (top J t 2) ∧
    Aligned (top J t 1) (top J t 2) := by
  simp [Aligned,Third,top,off]
  grind

theorem top_half (hJ : 0 < J) (g : Fin 3)
    (ht : Box (J/4) t) (hz : square (J/2) z (0,0)) :
    Half (top J t g) z := by
  have h₁ := halve J
  have h₂ : J/4*4=J := Field.div_mul_cancel (by grind)
  unfold Half top off
  unfold square Box at *
  split <;> first | grind | split <;> grind

theorem find_centered (hJ : 0 < J) (ht : Box (J/4) t) (hz : square (J/2) z (0,0))
    (n : Nat) : ∃ a : Tag, (tile J t a).side=width (6*J) n ∧ Centered (tile J t a) z := by
  obtain ⟨p,hp,h₁⟩ := realize (top_half hJ 0 ht hz) n
  obtain ⟨q,hq,h₂⟩ := realize (top_half hJ 1 ht hz) n
  obtain ⟨r,hr,h₃⟩ := realize (top_half hJ 2 ht hz) n
  obtain ⟨ha,hb,hc⟩ := tops (J := J) (t := t)
  rcases three_centered (ha.down h₁ h₂ (hp.trans hq.symm))
      (hb.down h₁ h₃ (hp.trans hr.symm)) (hc.down h₂ h₃ (hq.trans hr.symm))
      h₁ h₂ h₃ with h|h|h
  · exact ⟨(0,p),by simp [tile,down_width,hp,top],h⟩
  · exact ⟨(1,q),by simp [tile,down_width,hq,top],h⟩
  · exact ⟨(2,r),by simp [tile,down_width,hr,top],h⟩

theorem Centered.deep (h : Centered T z) (hs : 48*r ≤ T.side) (hy : square (2*r) y z) :
    Deep T y := by
  unfold Centered Margin Deep square Box at *
  grind

theorem Centered.half (h : Centered T z) (hs : 0 < T.side) : Half T z := by
  unfold Centered Margin Half at *
  grind

structure Placement (A F r : R) (z : R×R) (T : Tile R) : Prop where
  low : A*r ≤ T.side
  high : T.side < 2*(A*r)
  core : ∀ y, square (2*r) y z → Deep T y
  safe : ∀ y, Closed T y → square (F*r) y z

theorem place (ha : Accumulates R) (hA : 48 ≤ A) (hF : 2*A ≤ F)
    (hJ : 0 < J) (ht : Box (J/4) t) (hz : square (J/2) z (0,0))
    (hr : 0 < r) (hu : A*r ≤ 6*J) :
    ∃ a, Placement A F r z (tile J t a) := by
  have hp : 0 < A*r := OrderedRing.mul_pos (by grind : 0 < A) hr
  obtain ⟨n,hl,hh⟩ := fit ha hp hu
  obtain ⟨a,he,hc⟩ := find_centered hJ ht hz n
  rw [← he] at hl hh
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_right hA (by grind : 0 ≤ r)
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_right hF (by grind : 0 ≤ r)
  refine ⟨a,hl,hh,fun _ hy => hc.deep (by grind) hy,?_⟩
  intro y hy
  have := closed_distance hy (hc.half (tile_pos hJ _ _)).closed
  unfold square Box at *
  grind

def extend (a : Tag) (d : Digit) : Tag := (a.1,a.2++[d])

theorem Nest.refl (a : Tag) : Nest a a := ⟨rfl,[],List.append_nil _⟩

theorem Nest.trans {c : Tag} (h : Nest a b) (k : Nest b c) : Nest a c :=
  ⟨h.1.trans k.1,h.2.trans k.2⟩

theorem nest_extend (a : Tag) (d : Digit) : Nest a (extend a d) :=
  ⟨rfl,[d],rfl⟩

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem tile_extend (J t : R) (a : Tag) (d : Digit) :
    tile J t (extend a d)=(tile J t a).child d := by
  simp [extend,tile,Tile.down,List.foldl_append]

theorem tile_lo (hJ : 0 < J) (t : R) (a : Tag) :
    Half (tile J t a) (tile J t a).lo := by
  have := tile_pos hJ t a
  unfold Half
  grind

theorem Separate.excludes (h : Separate (tile J t a) (tile J t b))
    (hJ : 0 < J) (c : Tag) : Nest a c → Nest b c → False := by
  intro hac hbc
  have h₁ := (tile_lo hJ t c).closed
  exact h _ (hac.closed hJ h₁) (hbc.closed hJ h₁)

end CapShift101

#print axioms CapShift101.fit
#print axioms CapShift101.single_child
#print axioms CapShift101.nest_of_half
#print axioms CapShift101.place
#print axioms CapShift101.Separate.excludes

