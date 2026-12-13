import CapOwners101
import CapRows101
/-!
# Exact dyadic assignment as integer sites

With magnification $2^k$, the half-open depth-k assignments of the carrier
pairs coincide with integer floors.  No point, including a point on a
horizontal or vertical grid line, is discarded or counted twice.
-/
namespace CapPixel101
open Lean.Grind CapChart101 CapRoles101 CapRank101 CapBinary101 CapWide101
  CapAnchors101 CapProjection101 CapGaps101 CapRecords101 CapTrace101
  CapShell101 CapRich101 CapPairs101 CapCDF101 CapShift101 CapPlaced101
  CapSupport101 CapSplit101 CapSupply101 CapBarrier101 CapFuture101
  CapRoot101 CapRound101 CapUI101 CapProduct101
  CapSquare101 CapSite101 CapInteger101
noncomputable section
open Classical
set_option maxHeartbeats 950000
variable {V I R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R] {η A : R} {D d m m₀ k : Nat}
  {v : View V I R η A D d m₀} {p : Prepared v} {e : Entry V I R}
  {a b root : Tag} {T U : Tile R} {x : V} {z : Site} {i j : Role}

open CapOwners101 CapRows101
variable {u u' : R×R} {i₀ j₀ : Nat} {J : R}

theorem ruler (R : Type) [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
    [Std.LawfulOrderLT R] [OrderedRing R] (k : Nat) :
    cnt R (2^k)*CapShift101.width 1 k=1 := by
  induction k with
  | zero =>
    rw [Nat.pow_zero,cnt_succ,cnt_zero,CapShift101.width]
    grind
  | succ k ih =>
    rw [Nat.pow_succ,cnt_mul,CapShift101.width]
    have h₂ : cnt R 2=2 := by rw [cnt_succ,cnt_succ,cnt_zero];grind
    rw [h₂]
    have := congrArg (fun q:R => q*cnt R (2^k)) (halve (CapShift101.width (1:R) k))
    grind

theorem place_iff (ha : Accumulates R) {x t y L q : R} {i : Nat}
    (ht : 0<t) (hx : q+t*x=y) (he : L=q+cnt R i*t) :
    CapInteger101.index x=i ↔ L≤y ∧ y<L+t := by
  rw [assigned_iff ha,UnitAt,emb_nat]
  have hp : 0≤t := by grind
  constructor
  · rintro ⟨hl,hu⟩
    have := OrderedRing.mul_le_mul_of_nonneg_left hl hp
    have := OrderedRing.mul_pos ht (show 0<cnt R i+1-x by grind)
    grind
  rintro ⟨hl,hu⟩
  refine ⟨le_mul_cancel ht (by grind),?_⟩
  apply Classical.byContradiction
  intro hn
  have := OrderedRing.mul_le_mul_of_nonneg_left (by grind : cnt R i+1≤x) hp
  grind

theorem pixel_iff (ha : Accumulates R) (ht : 0<T.side)
    (hg : Grid T U k i₀ j₀) :
    pixel (amplify T k u)=((i₀:Int),(j₀:Int)) ↔ Half U u := by
  have h₁ := hg.side
  have h₂ := hg.x
  have h₃ := hg.y
  have h₄ := ruler R k
  have h₅ : 0<U.side := by
    rw [h₁]
    exact OrderedRing.mul_pos ht (width_pos (by grind : (0:R)<1) k)
  obtain ⟨hx,hy⟩ := norm_id ht u
  have h₆ := congrArg (fun q:R => q*T.side*(norm T u).1) h₄
  have h₇ := congrArg (fun q:R => q*T.side*(norm T u).2) h₄
  have h₈ : T.lo.1+U.side*(amplify T k u).1=u.1 := by
    rw [h₁]
    dsimp only [amplify]
    grind
  have h₉ : T.lo.2+U.side*(amplify T k u).2=u.2 := by
    rw [h₁]
    dsimp only [amplify]
    grind
  exact (Prod.mk.injEq _ _ _ _).to_iff.trans (and_congr
    (place_iff ha h₅ h₈ (i:=i₀) (L:=U.lo.1) (by rw [h₁];grind))
    (place_iff ha h₅ h₉ (i:=j₀) (L:=U.lo.2) (by rw [h₁];grind)))

theorem locate (hu : Half (tile J 0 root) u) (k : Nat) :
    ∃ a∈rows k root, Half (tile J 0 a) u := by
  induction k generalizing root with
  | zero => exact ⟨root,List.mem_singleton.mpr rfl,hu⟩
  | succ k ih =>
    obtain ⟨d,hd⟩ := child_at hu
    rw [←tile_extend] at hd
    obtain ⟨a,ha,ht⟩ := ih hd
    rw [rows]
    exact ⟨a,List.mem_flatMap.mpr
      ⟨extend root d,List.mem_map.mpr ⟨d,digits_all d,rfl⟩,ha⟩,ht⟩

def Covers (J : R) (root : Tag) (k : Nat) (a : Tag) (z : Site) :=
  ∃ u, Half (tile J 0 a) u ∧ pixel (amplify (tile J 0 root) k u)=z

theorem attached (ha : Accumulates R) (hJ : 0<J) (hb : a∈rows k root)
    (hc : Covers J root k a z) (u : R×R) :
    pixel (amplify (tile J 0 root) k u)=z ↔ Half (tile J 0 a) u := by
  obtain ⟨i₀,j₀,hg⟩ := grid J hb
  obtain ⟨u',hh,rfl⟩ := hc
  rw [(pixel_iff ha (tile_pos hJ 0 root) hg).mpr hh]
  exact pixel_iff ha (tile_pos hJ 0 root) hg

theorem exclusive (ha : Accumulates R) (hJ : 0<J) (hb : a∈rows k root)
    {z' : Site} (hc : Covers J root k a z) (hc' : Covers J root k a z') :
    z=z' := by
  obtain ⟨u',hh,rfl⟩ := hc'
  exact ((attached ha hJ hb hc _).mpr hh).symm

theorem marks_cap (ha : Accumulates R) (he : p.Admissible m e)
    (hb : a∈rows k e.2) (hc : Covers p.J e.2 k a z) :
    ((board p e k).marksAt z).length ≤ p.H a := by
  have hs : ((board p e k).marksAt z).Sublist v.l :=
    (sub_choose _ _).trans (he.ready.data.inner.trans he.ready.records)
  have hp := v.frame.lower (i:=.A) (j:=.B) (B:=Half (tile p.J 0 a)) trivial hs (by
    intro f hf
    have hu := (Board.mem_marksAt.mp hf).2
    exact (attached ha p.gauge.pos hb hc _).mp hu)
  exact Nat.le_trans hp (sub_choose _ _).length_le

theorem site_cover (he : p.Admissible m e)
    (hz : 0<((board p e k).marksAt z).length) :
    ∃ a∈rows k e.2, Covers p.J e.2 k a z := by
  obtain ⟨f,hf⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hz)
  obtain ⟨hh,ht⟩ := Board.mem_marksAt.mp hf
  obtain ⟨a,ha,hb⟩ := locate (inner_root he hh) k
  exact ⟨a,ha,v.w f,hb,ht⟩

end
end CapPixel101
