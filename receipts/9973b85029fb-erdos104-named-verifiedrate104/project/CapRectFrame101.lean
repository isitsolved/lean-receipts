import CapRectGauge101

/- The active restriction gauge controls the line-cell packing weights.
Cells are not trimmed to the points participating in their own row. -/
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
open CapSector101 (Plane Rect hereditary)
open CapBinary101 (mass_partition)
variable {Z : List (F × F)} {z : F × F} {wC : F × F → R}

def cellProfile (R : Type) [Field R] (s : List V) (E : List I) (q : I → Four V)
    (x y : V → F) (z : F × F) (j : Role) := vol R ((block s E q x y j).cell z)

def parts (R : Type) [Field R] (s : List V) (E : List I) (q : I → Four V)
    (x y : V → F) (z : F × F) (j : Role) := (block s E q x y j).frac R z

structure Frame (s : List V) (E : List I) (q : I → Four V) (role : V → Role)
    (x y : V → F) (Z : List (F × F)) (G d : R) (wC : F × F → R) : Prop
    extends SliceData s E q role x y Z where
  gauge : Gauge (vol R E) (profile R s E q) G d
  cells : ∀ z∈Z, Scale (cellProfile R s E q x y z) (wC z*G)

theorem make_frame (root : PositiveRoots R) (sd : SliceData s E q role x y Z)
    (hg : Gauge (vol R E) (profile R s E q) G d) :
    ∃ wC, Frame s E q role x y Z G d wC := by
  have hp (z : F × F) : ∃ r, z∈Z → Scale (cellProfile R s E q x y z) (r*G) := by
    by_cases hz : z∈Z
    · obtain ⟨g,h⟩ := Scale.make root (X:=cellProfile R s E q x y z)
        (fun j => unit_vol ((sd.sound j).live z hz))
      exact ⟨g*G⁻¹,fun _ => by rwa [show g*G⁻¹*G=g by have := hg.pos; grind]⟩
    exact ⟨0,fun h => False.elim (hz h)⟩
  exact ⟨fun z => Classical.choose (hp z),sd,hg,fun z => Classical.choose_spec (hp z)⟩

theorem Frame.positive (hf : Frame s E q role x y Z G d wC) (z) (hz : z∈Z) :
    0<wC z := by
  have hp := (hf.cells z hz).pos
  apply Classical.byContradiction; intro hn
  have := mul_le_mul_of_nonneg_right (show wC z≤0 by grind) (Std.le_of_lt hf.gauge.pos)
  grind

theorem Frame.ratio (hf : Frame s E q role x y Z G d wC) (z) (hz : z∈Z) :
    wC z*wC z=prod4 (parts R s E q x y z) := by
  have fact (j : Role) :
      parts R s E q x y z j * profile R s E q j=cellProfile R s E q x y z j :=
    wt_expand R (hf.sound j).positive _
  have hp : prod4 (parts R s E q x y z)*prod4 (profile R s E q)=
      prod4 (cellProfile R s E q x y z) := by
    unfold prod4
    rw [←fact .A,←fact .B,←fact .C,←fact .D]
    grind
  rw [←hf.gauge.sq,←(hf.cells z hz).sq] at hp
  have hn := hf.gauge.pos
  have h : G*G≠0 := by have := mul_pos hn hn; grind
  have hw : (wC z*wC z-prod4 (parts R s E q x y z))*(G*G)=0 := by grind
  grind

theorem Frame.unit_parts (hf : Frame s E q role x y Z G d wC) (hz : z∈Z) (j) :
    0<parts R s E q x y z j ∧ parts R s E q x y z j≤1 :=
  (hf.sound j).frac hz

theorem Frame.part_ge (hf : Frame s E q role x y Z G d wC) (hz : z∈Z) (j) :
    wC z*wC z≤parts R s E q x y z j := by
  let Y := fun k => if k=j then parts R s E q x y z k else 1
  have h := hf.unit_parts hz
  have hm := prod4_mono (X:=parts R s E q x y z) (Y:=Y)
    (fun k => Std.le_of_lt (h k).1)
    (fun k => by unfold Y; split; · exact Std.le_refl _
                 exact (h k).2)
  have he : prod4 Y=parts R s E q x y z j := by cases j <;> simp [prod4,Y] <;> grind
  rwa [he,←hf.ratio z hz] at hm

theorem Frame.unit (hf : Frame s E q role x y Z G d wC) (hz : z∈Z) :
    0≤wC z ∧ wC z≤1 := by
  refine ⟨Std.le_of_lt (hf.positive _ hz),sq_order (by grind) ?_⟩
  have := hf.part_ge hz .A
  have := (hf.unit_parts hz .A).2
  grind

theorem Frame.reg_pair (hf : Frame s E q role x y Z G d wC) (full : Full Z wC t)
    {i j k l : Role} (a : i≠j) (b : k≠l)
    (h : ∀ P : Role → R, prod4 P=P i*P j*(P k*P l)) :
    Regular Z wC t (block s E q x y i) (block s E q x y j) :=
  regular hf.lineND (hf.sound i) (hf.sound j) (hf.sound k) (hf.sound l)
    (block_packs hf.pattern _ _ a) (block_packs hf.pattern _ _ b) full hf.positive
    (fun z hz => (hf.ratio z hz).trans (h _))

omit [LE R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem frame_narrow (y : V → F) (s : List V)
    {π : Plane F R} {c : R × R} (rect : Rect π c E q x)
    (z) (a) (ha : a∈(block s E q x y .A).cell z)
    (b) (hb : b∈(block s E q x y .B).cell z) :
    CapSector101.sector π c (x a) (x b) := by
  obtain ⟨i,hi,rfl⟩ := act_slot (((mem_choose _ _).mp ha).1)
  obtain ⟨j,hj,rfl⟩ := act_slot (((mem_choose _ _).mp hb).1)
  exact rect _ hi _ hj

theorem Frame.dominates (hf : Frame s E q role x y Z G d wC)
    (root : PositiveRoots R) {π : Plane F R} {c : R × R} (rect : Rect π c E q x)
    (full : Full Z wC t) (hp : 0<p) (sm : 5*p≤1) (ht : 128*t=p*p) :
    ∃ z∈Z, ∀ j, 1-10*p<parts R s E q x y z j := by
  have ab := hf.reg_pair full (i:=.A) (j:=.B) (k:=.C) (l:=.D)
    (by decide) (by decide) (by intro P; unfold prod4; grind)
  have ac := hf.reg_pair full (i:=.A) (j:=.C) (k:=.B) (l:=.D)
    (by decide) (by decide) (by intro P; unfold prod4; grind)
  have ad := hf.reg_pair full (i:=.A) (j:=.D) (k:=.B) (l:=.C)
    (by decide) (by decide) (by intro P; unfold prod4; grind)
  have bd := hf.reg_pair full (i:=.B) (j:=.D) (k:=.A) (l:=.C)
    (by decide) (by decide) (by intro P; unfold prod4; grind)
  obtain ⟨z,hz,a,b,c,d⟩ := dominant root ab ac ad bd hp sm ht π c x y Prod.fst
    (fun z _ => frame_narrow y s rect z) (by
      intro z _ a ha b hb
      have h₁ := through_finite (j:=.A) (by decide) ((mem_choose _ _).mp ha).2
      have h₂ := through_finite (j:=.B) (by decide) ((mem_choose _ _).mp hb).2
      grind) (by intro z _; rfl)
  refine ⟨z,hz,?_⟩
  intro j
  cases j
  · exact a
  · exact b
  · exact c
  exact d

theorem Frame.child (hf : Frame s E q role x y Z G d wC) (root : PositiveRoots R)
    (hz : z∈Z) :
    ∃ G' d', Gauge (vol R (row E q x y z)) (profile R s (row E q x y z) q) G' d' ∧
      G'≤wC z*G := by
  obtain ⟨i,he,heq⟩ := (hf.lines z).mp hz
  have hi : i∈row E q x y z := (mem_choose _ _).mpr ⟨he,heq⟩
  obtain ⟨G',d',h'⟩ := make_gauge root (hereditary hf.pattern (sub_choose E _))
    (List.ne_nil_of_mem hi)
  exact ⟨G',d',h',h'.toScale.mono (hf.cells z hz) (fun j =>
    cnt_mono (CapAD101.length_sub (hf.nd.sublist (sub_choose _ _)) (hf.row_act z j)))⟩


def misses (s : List V) (E : List I) (q : I → Four V) (x y : V → F) (z : F × F) (j : Role) :=
  choose (act s E q j) (fun a => ¬through x y j z a)

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem vol_partition (R : Type) [Field R] (l : List V) (P : V → Prop) :
    vol R (choose l P)+vol R (choose l (fun a => ¬P a))=vol R l := by
  have := mass_partition l P (fun _ => (1:R))
  rwa [mass_one,mass_one,mass_one] at this

theorem SliceData.missing (sd : SliceData s E q role x y Z) (z : F × F) (j : Role) :
    vol R (misses s E q x y z j)=(1-parts R s E q x y z j)*profile R s E q j := by
  have hp : cellProfile R s E q x y z j+vol R (misses s E q x y z j)=profile R s E q j :=
    vol_partition R (act s E q j) (through x y j z)
  have hf : parts R s E q x y z j*profile R s E q j=cellProfile R s E q x y z j :=
    wt_expand R (sd.sound j).positive _
  grind

theorem SliceData.pair_unique (sd : SliceData s E q role x y Z)
    (hz : z∈Z) (he : e∈E) (hne : j≠k)
    (hj : through x y j z (slot q j e)) (hk : through x y k z (slot q k e)) :
    lineAt q x y e=z :=
  block_packs sd.pattern y Z hne _ ((sd.lines _).mpr ⟨e,he,rfl⟩) _ hz
    _ (sd.act_cell he j) ((mem_choose _ _).mpr ⟨slot_act sd.pattern.family he j,hj⟩)
    _ (sd.act_cell he k) ((mem_choose _ _).mpr ⟨slot_act sd.pattern.family he k,hk⟩)

theorem SliceData.pair_loss (sd : SliceData s E q role x y Z) (hz : z∈Z) :
    vol R E-vol R (row E q x y z)≤
      vol R (misses s E q x y z .A)*vol R (misses s E q x y z .B)+
      vol R (misses s E q x y z .C)*vol R (misses s E q x y z .D) := by
  let out := choose E (fun e => lineAt q x y e≠z)
  have sub : out.Sublist E := sub_choose _ _
  let ok := fun e j => through x y j z (slot q j e)
  let P := fun e => ¬ok e .A ∧ ¬ok e .B
  have miss (i : I) (hi : i∈out) (j : Role) (hj : ¬ok i j) :
      slot q j i∈misses s E q x y z j :=
    (mem_choose _ _).mpr ⟨slot_act sd.pattern.family (sub.subset hi) j,hj⟩
  have last (i : I) (hi : i∈choose out (fun e => ¬P e)) (j : Role) (ha : Role.A≠j)
      (hb : Role.B≠j) : slot q j i∈misses s E q x y z j := by
    obtain ⟨ho,hn⟩ := (mem_choose _ _).mp hi
    apply miss i ho j
    intro hj
    obtain ⟨he,ne⟩ := (mem_choose _ _).mp ho
    exact hn ⟨fun h => ne (sd.pair_unique hz he ha h hj),fun h => ne (sd.pair_unique hz he hb h hj)⟩
  have h₁ := pair_alloc (R:=R) sd.pattern ((sub_choose out P).trans sub) (j:=.A) (k:=.B)
    (by decide) (fun i hi => miss i ((mem_choose _ _).mp hi).1 _ ((mem_choose _ _).mp hi).2.1)
    (fun i hi => miss i ((mem_choose _ _).mp hi).1 _ ((mem_choose _ _).mp hi).2.2)
  have h₂ := pair_alloc (R:=R) sd.pattern ((sub_choose out (fun e => ¬P e)).trans sub)
    (j:=.C) (k:=.D) (by decide) (fun i hi => last i hi _ (by decide) (by decide))
    (fun i hi => last i hi _ (by decide) (by decide))
  have he : vol R (row E q x y z)+vol R out=vol R E :=
    vol_partition R E (fun e => lineAt q x y e=z)
  have hm := vol_partition R out P
  grind


theorem Frame.loss_unit (hf : Frame s E q role x y Z G d wC) (hz : z∈Z)
    (j : Role) : 1-parts R s E q x y z j≤2*(1-wC z) := by
  have hp := hf.part_ge hz j
  have hs := CapRank101.sq_nonneg (1-wC z)
  grind

theorem Frame.pair_charge (hf : Frame s E q role x y Z G d wC) (hz : z∈Z)
    (j k : Role) (hn : 1-10*p<parts R s E q x y z j)
    (hq : d*(profile R s E q j*profile R s E q k)≤G) :
    d*(vol R (misses s E q x y z j)*vol R (misses s E q x y z k))≤20*p*(1-wC z)*G := by
  rw [hf.missing,hf.missing]
  have hu := hf.loss_unit hz k
  have hj := (hf.unit_parts hz j).2
  have hk := (hf.unit_parts hz k).2
  have he := mul_both (show 0≤1-parts R s E q x y z j by grind)
    (show 0≤1-parts R s E q x y z k by grind)
    (show 1-parts R s E q x y z j≤10*p by grind) hu
  have h₁ := mul_nonneg (show 0≤1-parts R s E q x y z j by grind)
    (show 0≤1-parts R s E q x y z k by grind)
  have h₂ := mul_pos hf.gauge.dense (mul_pos (hf.gauge.toScale.live j) (hf.gauge.toScale.live k))
  have hu' := mul_both h₁ (Std.le_of_lt h₂) he hq
  grind

theorem Frame.step_down (hf : Frame s E q role x y Z G d wC)
    (root : PositiveRoots R) {π : Plane F R} {c : R × R} (rect : Rect π c E q x)
    (full : Full Z wC t) (hp : 0<p) (sm : 5*p≤1) (ht : 128*t=p*p)
    (tiny : 80*p≤d*d) :
    ∃ z∈Z, ∃ G' d', Gauge (vol R (row E q x y z)) (profile R s (row E q x y z) q) G' d' ∧
      d≤d' ∧ vol R E*d≤vol R (row E q x y z)*d' := by
  obtain ⟨z,hz,hg⟩ := hf.dominates root rect full hp sm ht
  obtain ⟨G',d',h',hl⟩ := hf.child root hz
  refine ⟨z,hz,G',d',h',hf.gauge.descend h' (hf.unit hz) hl ?_⟩
  have h₁ := hf.pair_charge hz .A .B (hg .A) hf.gauge.upper_AB
  have h₂ := hf.pair_charge hz .C .D (hg .C) hf.gauge.upper_CD
  have h₃ := mul_le_mul_of_nonneg_left (hf.pair_loss (R:=R) hz) (Std.le_of_lt hf.gauge.dense)
  have h₄ := mul_le_mul_of_nonneg_right tiny
    (mul_nonneg (show 0≤1-wC z by have := hf.unit hz; grind) (Std.le_of_lt hf.gauge.pos))
  apply cancel_left hf.gauge.dense
  have h₅ : d*d*((1-wC z)*G)=d*(1-wC z)*vol R E := by rw [←hf.gauge.eqn]; grind
  rw [h₅] at h₄
  grind

end
end CapPacking101
#print axioms CapPacking101.Frame.ratio
#print axioms CapPacking101.Frame.dominates
#print axioms CapPacking101.SliceData.pair_loss
#print axioms CapPacking101.Frame.step_down
