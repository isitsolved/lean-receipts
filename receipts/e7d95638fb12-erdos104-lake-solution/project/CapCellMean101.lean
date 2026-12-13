import CapFollows101

/-!
# Actual empirical tests and averaging on a normalized descendant tile

Root normalization is performed once; every smaller cell uses the same
coordinates. This supplies CapTest101.Regular for Lipschitz tests and
the finite quadrature needed in CapStrip101.thin.
-/
namespace CapCellMean101
open Lean.Grind CapChart101 CapRoles101 CapRank101 CapBinary101 CapWide101
  CapAnchors101 CapProjection101 CapGaps101 CapRecords101 CapTrace101
  CapShell101 CapRich101 CapPairs101 CapCDF101 CapShift101 CapPlaced101
  CapSupport101 CapSplit101 CapSupply101 CapBarrier101 CapFuture101
  CapRoot101 CapRound101 CapUI101 CapTest101 CapProduct101 CapSlice101
  CapSlide101 CapJet101 CapHats101 CapPhysical101 CapApproach101
  CapAverage101 CapStrip101 CapRows101
noncomputable section
open Classical
set_option maxHeartbeats 1000000
variable {V I R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R] {η A δ : R} {D d m m₀ k : Nat}
  {v : View V I R η A D d m₀} {p : Prepared v}
  {a b root : Tag} {C E B J r : R} {f g : Fn R} {μ Z : State R}

open CapBoxArea101
variable {T U : Tile R} {z w : R×R}
def embed (U : Tile R) (x y : R) : R×R :=
  (U.lo.1+U.side*x,U.lo.2+U.side*y)

def read (T : Tile R) (f : Fn R) (z : R×R) :=
  f (norm T z).1 (norm T z).2

def pixel (T U : Tile R) (f : Fn R) (x y : R) :=
  read T f (embed U x y)

def applyAt (p : Prepared v) (root : Tag) (f : Fn R) (z : V×V) :=
  read (tile p.J 0 root) f (v.pt z)

def avg (μ : State R) (p : Prepared v) (root : Tag) (f : Fn R) (a : Tag) :=
  μ (pixel (tile p.J 0 root) (tile p.J 0 a) f)

theorem embed_mem (hu : 0<U.side) {x y : R} (h : CapApproach101.unit x y) :
    Closed U (embed U x y) := by
  have h' : 0≤U.side := by grind
  have := OrderedRing.mul_nonneg h' h.1
  have := OrderedRing.mul_nonneg h' h.2.2.1
  have := OrderedRing.mul_le_mul_of_nonneg_left h.2.1 h'
  have := OrderedRing.mul_le_mul_of_nonneg_left h.2.2.2 h'
  unfold Closed embed
  grind

theorem child_embed (U : Tile R) (i : Digit) (x y : R) :
    embed (U.child i) x y=embed U (edge R i.1+x/2) (edge R i.2+y/2) := by
  have := halve U.side
  have := halve (1:R)
  have := halve x
  have := halve y
  unfold embed Tile.child move edge
  rcases i with ⟨i,j⟩
  cases i <;> cases j <;> simp only [Bool.false_eq_true,if_true,if_false] <;> grind

theorem pixel_self (ht : 0<T.side) (f : Fn R) : pixel T T f=f := by
  funext x y
  obtain ⟨hx,hy⟩ := norm_id ht (embed T x y)
  have hu : (norm T (embed T x y)).1=x := by
    have := Field.mul_inv_cancel (by grind : T.side≠0)
    have hw : (embed T x y).1=T.lo.1+T.side*x := rfl
    grind
  have hv : (norm T (embed T x y)).2=y := by
    have := Field.mul_inv_cancel (by grind : T.side≠0)
    have hw : (embed T x y).2=T.lo.2+T.side*y := rfl
    grind
  unfold pixel read
  rw [hu,hv]

theorem pixel_child (T U : Tile R) (f : Fn R) (i : Digit) :
    pixel T (U.child i) f=CapBoxArea101.quarter i (pixel T U f) := by
  funext x y
  unfold CapBoxArea101.quarter pixel
  rw [child_embed]

theorem read_lip (hf : Lip C f) (ht : 0<T.side)
    (hx : Box E (z.1-w.1)) (hy : Box E (z.2-w.2)) :
    Box (C*T.side⁻¹*E) (read T f z-read T f w) := by
  obtain ⟨h₁,h₂⟩ := norm_id ht z
  obtain ⟨h₃,h₄⟩ := norm_id ht w
  have h₅ := Field.mul_inv_cancel (by grind : T.side≠0)
  have h₆ : T.side*(T.side⁻¹*E)=E := by grind
  have hw : Box (T.side⁻¹*E) ((norm T z).1-(norm T w).1) ∧
      Box (T.side⁻¹*E) ((norm T z).2-(norm T w).2) := by
    unfold Box at *
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> apply le_mul_cancel ht <;> grind
  have := hf.2 _ _ _ _ _ hw.1 hw.2
  unfold read
  unfold Box at *
  grind

theorem embed_diff (hu : 0<U.side) {x y u v : R}
    (hx : Box E (x-u)) (hy : Box E (y-v)) :
    Box (U.side*E) ((embed U x y).1-(embed U u v).1) ∧
    Box (U.side*E) ((embed U x y).2-(embed U u v).2) := by
  have h : Box U.side U.side := by unfold Box;grind
  have := box_mul h hx
  have := box_mul h hy
  unfold embed
  unfold Box at *
  grind

theorem pixel_lip (hf : Lip C f) (ht : 0<T.side) (hu : 0<U.side) :
    Lip (C*T.side⁻¹*U.side) (pixel T U f) := by
  have he := Field.mul_inv_cancel (by grind : T.side≠0)
  have h₁ : 0≤T.side⁻¹ := by
    apply le_mul_cancel ht
    grind
  refine ⟨OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hf.1 h₁) (by grind),?_⟩
  intro x y p q ε hx hy
  obtain ⟨hx',hy'⟩ := embed_diff hu hx hy
  have := read_lip (z:=embed U x y) (w:=embed U p q) hf ht hx' hy'
  unfold pixel
  unfold Box at *
  grind

theorem avg_root (μ : State R) (p : Prepared v) (root : Tag) (f : Fn R) :
    avg μ p root f root=μ f := by
  unfold avg
  rw [pixel_self (tile_pos p.gauge.pos _ _)]

theorem avg_step (hm : Law μ) (p : Prepared v) (root a : Tag) (hf : Lip C f) :
    follow (avg μ p root f) a=4*avg μ p root f a := by
  have he := hm.split (pixel_lip hf (tile_pos p.gauge.pos 0 root) (tile_pos p.gauge.pos 0 a))
  unfold follow avg children mass
  rw [List.map_map]
  simp only [Function.comp_def,tile_extend,pixel_child]
  exact he

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem exact_sum {F : Tag → R} (k : Nat) (root : Tag)
    (h : ∀ a, Nest root a → follow F a=4*F a) :
    mass (rows k root) F=cnt R (4^k)*F root := by
  induction k with
  | zero =>
    rw [rows,mass_cons,mass_nil,Nat.pow_zero,cnt_succ,cnt_zero]
    grind
  | succ k ih =>
    have hh (a : Tag) (ha : a∈rows k root) :
        mass (children a) F=4*F a := h a (nest ha).1
    rw [rows_next,flat_mass,mass_congr _ hh,mass_mul,ih,four_succ]
    grind

theorem avg_sum (hm : Law μ) (p : Prepared v) (root : Tag) (k : Nat) (hf : Lip C f) :
    mass (rows k root) (avg μ p root f)=cnt R (4^k)*μ f := by
  rw [exact_sum k root (fun a _ => avg_step hm p root a hf), avg_root]

theorem root_error (hm : Law μ) (ht : 0<T.side) (hu : 0<U.side)
    (hf : Lip C f) (hz : Closed U z) :
    Box (C*T.side⁻¹*U.side) (read T f z-μ (pixel T U f)) := by
  have hh := hm.bounds (pixel_lip hf ht hu)
    (a:=read T f z-C*T.side⁻¹*U.side) (b:=read T f z+C*T.side⁻¹*U.side) (by
      intro x y hxy
      obtain ⟨hx,hy⟩ := closed_distance hz (embed_mem hu hxy)
      have hg := read_lip (z:=z) (w:=embed U x y) hf ht hx hy
      unfold pixel
      unfold Box at *
      grind)
  unfold Box
  grind

theorem avg_child (hm : Law μ) (p : Prepared v) (root : Tag)
    (hf : Lip C f) (hb : b∈children a) :
    Box (size p (C*(tile p.J 0 root).side⁻¹) a)
      (avg μ p root f b-avg μ p root f a) := by
  have h₁ := tile_pos p.gauge.pos 0 root
  have h₂ := tile_pos p.gauge.pos 0 a
  have h₃ := tile_pos p.gauge.pos 0 b
  have hn := children_nest hb
  have hh := hm.bounds (pixel_lip hf h₁ h₃)
    (a:=avg μ p root f a-size p (C*(tile p.J 0 root).side⁻¹) a)
    (b:=avg μ p root f a+size p (C*(tile p.J 0 root).side⁻¹) a) (by
      intro x y hxy
      have hg := root_error hm h₁ h₂ hf (hn.closed p.gauge.pos (embed_mem h₃ hxy))
      unfold avg size
      unfold pixel at *
      unfold Box at *
      grind)
  unfold avg size Box at *
  grind

theorem regular (hm : Law μ) (p : Prepared v) (root a : Tag) (hf : Lip C f) :
    CapTest101.Regular p a (C*(tile p.J 0 root).side⁻¹)
      (applyAt p root f) (avg μ p root f) := by
  intro b _
  refine ⟨avg_step hm p root b hf, fun _ hb => avg_child hm p root hf hb,?_⟩
  intro z hz
  exact root_error hm (tile_pos p.gauge.pos 0 root) (tile_pos p.gauge.pos 0 b)
    hf (mem_atTag.mp hz).2.closed

theorem size_id (p : Prepared v) (ha : a∈rows k root) (C : R) :
    size p (C*(tile p.J 0 root).side⁻¹) a=C*width 1 k := by
  obtain ⟨_,_,hg⟩ := grid p.J ha
  have := tile_pos p.gauge.pos 0 root
  have := Field.mul_inv_cancel (by grind : (tile p.J 0 root).side≠0)
  unfold size
  rw [hg.side]
  grind

theorem avg_box (hm : Law μ) (p : Prepared v) (root a : Tag)
    (hf : Lip C f) (hb : ∀ z, Closed (tile p.J 0 a) z →
      Box B (read (tile p.J 0 root) f z)) :
    Box B (avg μ p root f a) :=
  hm.bounds (pixel_lip hf (tile_pos p.gauge.pos 0 root) (tile_pos p.gauge.pos 0 a))
    (fun _ _ hxy => hb _ (embed_mem (tile_pos p.gauge.pos 0 a) hxy))

theorem tested (hm : Law μ) (p : Prepared v) (ha : a∈rows k root)
    (hf : Lip C f) (hs : C*width 1 k≤B)
    (hb : ∀ z, Closed (tile p.J 0 a) z → Box B (read (tile p.J 0 root) f z)) :
    CellTest p (applyAt p root f) (avg μ p root f) B a := by
  have hp := OrderedRing.mul_nonneg hf.1 (by have := width_pos (by grind : (0:R)<1) k;grind :
    0≤width (1:R) k)
  refine ⟨avg_box hm p root a hf hb,_,regular hm p root a hf,?_⟩
  rw [size_id p ha]
  exact mul_le hp hp hs hs

theorem inactive (hm : Law μ) (p : Prepared v) (root a : Tag)
    (hf : Lip C f) (t : R)
    (hz : ∀ z, Closed (tile p.J 0 a) z → read (tile p.J 0 root) f z=0) :
    cell p (applyAt p root f) (avg μ p root f) t a=0 := by
  have hc : avg μ p root f a=0 := by
    have hh := avg_box hm p root a hf (B:=0) (fun z h => by rw [hz z h];unfold Box;grind)
    unfold Box at *
    grind
  have hv (z : V×V) (h : z∈tileAtoms p a) : applyAt p root f z=0 :=
    hz _ (mem_atTag.mp h).2.closed
  unfold cell
  rw [mass_congr _ hv,mass_zero,hc]
  grind

theorem batch_id (P : Batch V I R η A D m m₀) (f : Fn R) :
    counts P.p P.root * sample P f =
      mass (tileAtoms P.p P.root) (applyAt P.p P.root f) :=
  expand_mean _ _

end
end CapCellMean101

#print axioms CapCellMean101.regular
#print axioms CapCellMean101.tested
#print axioms CapCellMean101.inactive
