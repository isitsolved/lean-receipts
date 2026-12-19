import CapRectRoles101

/- Geometric-mean normalization for restrictions indexed by
four role supports. All cardinalities refer to actual identity counts. -/
namespace CapPacking101
open Lean.Grind Classical CapRank101 CapCart101 CapLedger101
open CapWide101 (cnt cnt_zero cnt_succ cnt_mul cnt_add cnt_mono cnt_pos
  uniform_exists mass_const)
open Lean.Grind.OrderedRing (mul_nonneg mul_pos mul_le_mul_of_nonneg_left
  mul_le_mul_of_nonneg_right mul_lt_mul_of_pos_left mul_lt_mul_of_pos_right)
noncomputable section
set_option maxHeartbeats 1300000
variable {F V H I R : Type} [Field F] [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
  {L : List H} {A B C D : Slice H V} {w u : H → R} {t p κ : R}
  {a b : List V} {f g : V → R}

open CapChart101 (Role)
open CapBall101 (Four Family)
open CapBinary101 (choose sub_choose mem_choose)
open CapAffineProject101 (Pattern)
variable {s : List V} {E r : List I} {q : I → Four V} {j k : Role}
  {role : V → Role} {x y : V → F} {e : I}

variable {m n α β d d' G G' : R} {X Y : Role → R}

open CapProjectionIX101 (mul_both cancel_left)

def prod4 (X : Role → R) := X .A * X .B * X .C * X .D

omit [Std.LawfulOrderLT R] in
theorem prod4_pos (h : ∀ j, 0<X j) : 0<prod4 X :=
  mul_pos (mul_pos (mul_pos (h .A) (h .B)) (h .C)) (h .D)

theorem prod4_mono (h : ∀ j, 0≤X j) (l : ∀ j, X j≤Y j) : prod4 X≤prod4 Y :=
  mul_both (mul_nonneg (mul_nonneg (h .A) (h .B)) (h .C)) (h .D)
    (mul_both (mul_nonneg (h .A) (h .B)) (h .C)
      (mul_both (h .A) (h .B) (l .A) (l .B)) (l .C)) (l .D)

theorem prod4_slot (j : Role) (h : ∀ k, 1≤X k) : X j≤prod4 X := by
  let Y : Role → R := fun k => if k=j then X k else 1
  have hm := prod4_mono (X:=Y) (Y:=X)
    (fun k => by specialize h k; unfold Y; split <;> grind)
    (fun k => by specialize h k; unfold Y; split <;> grind)
  have he : prod4 Y=X j := by cases j <;> simp [prod4,Y] <;> grind
  rwa [he] at hm

theorem sq_order (h : 0<β) (hm : α*α≤β*β) : α≤β := by
  apply Classical.byContradiction; intro hn
  have hx := mul_lt_mul_of_pos_left (show β<α by grind) h
  have hy := mul_lt_mul_of_pos_right (show β<α by grind) (show 0<α by grind)
  grind

structure Scale (X : Role → R) (G : R) : Prop where
  lower : ∀ j, 1≤X j
  pos : 0<G
  sq : G*G=prod4 X

theorem Scale.make (root : PositiveRoots R) (h : ∀ j,1≤X j) : ∃ G, Scale X G := by
  have hp := prod4_pos (X:=X) (fun j => by specialize h j; grind)
  obtain ⟨G,hg,he⟩ := root _ (by exact Std.le_of_lt hp)
  have hn : G≠0 := by intro hz; rw [hz] at he; grind
  exact ⟨G,h,by grind,he⟩

theorem Scale.live (h : Scale X G) (j) : 0<X j := by have := h.lower j; grind

theorem Scale.mono (h : Scale X G) (h' : Scale Y G') (le : ∀ j, X j≤Y j) : G≤G' := by
  apply sq_order h'.pos
  rw [h.sq,h'.sq]
  exact prod4_mono (fun j => by have := h.live j; grind) le

theorem Scale.slot (h : Scale X G) (j) : X j≤G*G := by
  rw [h.sq]
  exact prod4_slot _ h.lower

structure Gauge (m : R) (X : Role → R) (G d : R) : Prop extends Scale X G where
  dense : 0<d
  eqn : d*G=m
  pairs : ∀ j k, j≠k → m≤X j*X k

omit [Std.LawfulOrderLT R] in
theorem Gauge.live (h : Gauge m X G d) : 0<m := h.eqn ▸ mul_pos h.dense h.pos

theorem Gauge.unit (h : Gauge m X G d) : d≤1 := by
  have hn : 0≤m := by have := h.live; grind
  have he := mul_both hn hn (h.pairs .A .B (by decide)) (h.pairs .C .D (by decide))
  have hm := sq_order h.pos (α:=m) (by rw [h.sq]; unfold prod4; grind)
  apply cancel_left h.pos
  have := h.eqn
  grind

theorem Gauge.pair_bound (h : Gauge m X G d) {a b : R}
    (ha : 0≤a) (hb : m≤b) (he : a*b=prod4 X) : d*a≤G := by
  have hw := mul_le_mul_of_nonneg_left hb ha
  apply cancel_left h.pos
  rw [h.sq,←he]
  have h₁ : G*(d*a)=a*m := by rw [←h.eqn]; grind
  rwa [h₁]

theorem Gauge.upper_AB (h : Gauge m X G d) : d*(X .A*X .B)≤G :=
  h.pair_bound (Std.le_of_lt (mul_pos (h.toScale.live .A) (h.toScale.live .B)))
    (h.pairs .C .D (by decide)) (by unfold prod4; grind)

theorem Gauge.upper_CD (h : Gauge m X G d) : d*(X .C*X .D)≤G :=
  h.pair_bound (Std.le_of_lt (mul_pos (h.toScale.live .C) (h.toScale.live .D)))
    (h.pairs .A .B (by decide)) (by unfold prod4; grind)

theorem Gauge.ample (h : Gauge m X G d) (hW : 1<m*d*d) (j) : 1<X j := by
  apply Classical.byContradiction; intro hn
  have h₁ := h.lower j
  have h₂ : X j=1 := by grind
  have lo (k : Role) (hk : j≠k) : m≤X k := by
    have hp := h.pairs j k hk
    rw [h₂] at hp
    grind
  let Y := fun k => if k=j then (1:R) else m
  have hl := h.live
  have hm := prod4_mono (X:=Y) (Y:=X) (fun k => by unfold Y; split <;> grind)
    (fun k => by unfold Y; split; · exact h.lower k
                 exact lo k (by grind))
  have eY : prod4 Y=m*m*m := by cases j <;> simp [prod4,Y] <;> grind
  rw [eY,←h.sq] at hm
  have gt := mul_lt_mul_of_pos_right hW (mul_pos h.pos h.pos)
  have he : m*d*d*(G*G)=m*m*m := by rw [←h.eqn]; grind
  rw [he] at gt
  grind

theorem Gauge.within (h : Gauge m X G d) : m*d≤G := by
  have he := mul_le_mul_of_nonneg_left h.unit (Std.le_of_lt h.live)
  have hh := mul_le_mul_of_nonneg_right h.unit (Std.le_of_lt h.pos)
  rw [h.eqn] at hh
  grind

theorem Gauge.descend (h : Gauge m X G d) (h' : Gauge n Y G' d')
    (hw : 0≤α ∧ α≤1) (hg : G'≤α*G) (hm : m*(1+α)≤2*n) :
    d≤d' ∧ m*d≤n*d' := by
  have hs := mul_le_mul_of_nonneg_left hw.2 (Std.le_of_lt h.live)
  have hsmall := mul_le_mul_of_nonneg_left hg (Std.le_of_lt h.dense)
  have hprod : d*G'≤α*m := by rw [←h.eqn]; grind
  have hd : d≤d' := by
    apply cancel_left h'.pos
    have := h'.eqn
    grind
  have hnn : 0≤m*(1+α) := mul_nonneg (Std.le_of_lt h.live) (by grind)
  have hsq := mul_both hnn hnn hm hm
  have ham : 0≤(m-m*α)*(m-m*α) := mul_nonneg (by grind) (by grind)
  have hmul := mul_le_mul_of_nonneg_left hprod (Std.le_of_lt h.live)
  refine ⟨hd,cancel_left h'.pos ?_⟩
  have he : G'*(n*d')=n*n := by rw [←h'.eqn]; grind
  rw [he]
  grind

theorem unit_vol {l : List I} (h : 0<l.length) : 1≤vol R l := by
  have hm := cnt_mono (R:=R) (show 1≤l.length from h)
  rw [cnt_succ,cnt_zero] at hm
  unfold vol
  grind

theorem make_gauge (root : PositiveRoots R) (pat : Pattern s E q role x) (hne : E≠[]) :
    ∃ G d, Gauge (vol R E) (profile R s E q) G d := by
  have hx : ∀ j, 1≤profile R s E q j := fun j => unit_vol (act_pos pat.family hne j)
  obtain ⟨G,hG⟩ := Scale.make root hx
  refine ⟨G,vol R E*G⁻¹,hG,mul_pos (vol_pos (List.length_pos_iff.mpr hne)) (inv_pos hG.pos),
    ?_,fun _ _ h => profile_pair pat h⟩
  have := hG.pos
  grind

theorem restrict_act (sub : r.Sublist E) (q : I → Four V) (s : List V) (j : Role) :
    act s r q j⊆act s E q j := by
  intro a ha
  obtain ⟨hs,e,he,h⟩ := (mem_choose _ _).mp ha
  exact (mem_choose _ _).mpr ⟨hs,e,sub.subset he,h⟩

theorem restrict_profile (R : Type) [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
    [Std.LawfulOrderLT R] [OrderedRing R] (hs : s.Nodup) (sub : r.Sublist E) (q : I → Four V)
    (j : Role) : profile R s r q j≤profile R s E q j :=
  cnt_mono (CapAD101.length_sub (hs.sublist (sub_choose _ _)) (restrict_act sub q s j))

theorem choose_slice (hs : s.Nodup) (pat : Pattern s E q role x) (hne : E≠[])
    (hg : Gauge (vol R E) (profile R s E q) G d) (hw : 1<vol R E*d*d) :
    ∃ y Z, SliceData s E q role x y Z := by
  have rich := rich_of_large hs (hg.ample hw)
  obtain ⟨y,hy⟩ := pat.split (used s E q) (sub_choose _ _).subset E (fun _ h => h) hne rich
    (used_all pat.family)
  obtain ⟨Z,nd,hZ⟩ := distinct_lines E q x y
  exact ⟨y,Z,hs,pat,hy,nd,hZ⟩

end
end CapPacking101
#print axioms CapPacking101.Gauge.descend
#print axioms CapPacking101.Gauge.ample
#print axioms CapPacking101.make_gauge
#print axioms CapPacking101.choose_slice
