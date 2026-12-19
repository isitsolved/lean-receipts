import CapInteger101
import CapProduct101
/-!
# Keeping complete line identities with the active root

The mark set consists of the inner packet.  The carriers are the chamber
carriers in one of the four roles, not just the sublist of lines used by
marks.  Each inter-role pair is retained even outside the selected square.
-/
namespace CapOwners101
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

def amplify (T : Tile R) (k : Nat) (u : R×R) : R×R :=
  (cnt R (2^k)*(norm T u).1,cnt R (2^k)*(norm T u).2)

def ordinate (T : Tile R) (k : Nat) (X Y : V → R) (x : V) :=
  cnt R (2^k)*moved T X Y x

def tagged (v : View V I R η A D d m₀) (x : V) :=
  ∃ i, Band η v.z v.X i x

def ownerRole (v : View V I R η A D d m₀) (x : V) :=
  if h : tagged v x then Classical.choose h else Role.A

def board (p : Prepared v) (e : Entry V I R) (k : Nat) : Board V I where
  lines := choose e.1.lines (tagged v)
  marks := e.1.inner
  role := ownerRole v
  quad := v.q
  tick x := CapInteger101.tick (v.X x) (ordinate (tile p.J 0 e.2) k v.X v.Y x)
  mark h := pixel (amplify (tile p.J 0 e.2) k (v.w h))
  cross u := pixel (amplify (tile p.J 0 e.2) k (v.pt u))

theorem active {k : Nat} (hx : x∈(board p e k).lines) :
    x∈e.1.lines ∧ Band η v.z v.X ((board p e k).role x) x := by
  obtain ⟨hl,hb⟩ := (mem_choose e.1.lines (tagged v)).mp hx
  refine ⟨hl,?_⟩
  change Band η v.z v.X (ownerRole v x) x
  rw [ownerRole,dif_pos hb]
  exact Classical.choose_spec hb

theorem across {u : V×V} {k : Nat} (h : u∈(board p e k).pairs) :
    Cross η v.z v.X u := by
  obtain ⟨ha,hb,hi⟩ := Board.mem_pairs.mp h
  exact ⟨_,_,hi,(active ha).2,(active hb).2⟩

theorem pair_all (he : p.Admissible m e) {u : V×V} {k : Nat}
    (h : u∈(board p e k).pairs) : u∈v.all := by
  obtain ⟨ha,hb,_⟩ := Board.mem_pairs.mp h
  exact atoms_mem.mpr ⟨he.ready.carriers.subset (active ha).1,
    he.ready.carriers.subset (active hb).1,across h⟩

theorem scaled_touch (X Y : V → R) (ht : 0<T.side) (k : Nat)
    {u : R×R} (hu : Touch X Y u x) :
    Touch X (ordinate T k X Y) (amplify T k u) x := by
  have hx := (moved_touch X Y x ht u).mpr hu
  have := congrArg (fun z:R => cnt R (2^k)*z) hx
  unfold Touch ordinate amplify
  dsimp only
  grind

theorem mark_mem (he : p.Admissible m e) {h : I}
    (hh : h∈e.1.inner) : h∈v.l :=
  he.ready.records.subset (he.ready.data.inner.subset hh)

theorem inner_root (he : p.Admissible m e) {h : I}
    (hh : h∈e.1.inner) : Half (tile p.J 0 e.2) (v.w h) :=
  (he.placement.inner h hh).half (tile_pos p.gauge.pos _ _)

theorem retains (he : p.Admissible m e) {h : I} (hh : h∈e.1.inner)
    (i : Role) (k : Nat) : slot i (v.q h)∈(board p e k).lines := by
  have hu := mark_mem he hh
  apply (mem_choose _ _).mpr
  refine ⟨?_,i,v.frame.band_slot hu i⟩
  have hv : slot i (v.q h) ∈ v.input.s := by
    have hg := v.frame.data.members h hu
    cases i
    · exact hg.1
    · exact hg.2.1
    · exact hg.2.2.1
    · exact hg.2.2.2
  exact he.ready.meets _ (he.ready.inside h (he.ready.data.inner.subset hh)) _ hv
    ((v.frame.physical.exactHits h hu _ hv).mpr (used i _))

theorem owner_bounds (ha : Accumulates R) {u : V×V} {k : Nat}
    (h : u∈(board p e k).pairs) :
    let B := board p e k
    B.tick u.1 (B.cross u).1 ∈ CapSquare101.square (B.cross u) 2 ∧
    B.tick u.2 (B.cross u).1 ∈ CapSquare101.square (B.cross u) 2 := by
  obtain ⟨hu,hv,_⟩ := Board.mem_pairs.mp h
  have hs := point_hits (Y:=v.Y) (slope_ne v.frame.apart v.frame.width (across h))
  have ht := tile_pos p.gauge.pos 0 e.2
  exact ⟨owns ha (active hu).2.1 (scaled_touch _ _ ht k hs.1),
    owns ha (active hv).2.1 (scaled_touch _ _ ht k hs.2)⟩

theorem valid (ha : Accumulates R) (he : p.Admissible m e) (k : Nat) :
    (board p e k).Valid := by
  have hl := he.ready.data.inner.trans he.ready.records
  refine ⟨(sub_choose _ _).nodup (he.ready.carriers.nodup v.frame.data.vertices),
    hl.nodup v.frame.data.edges,fun h hh i => retains he hh i k,?_,
    fun _ _ hb => v.frame.mark_ids hb hl,fun _ _ _ => rfl,
    fun x hx j => CapInteger101.next ha (active hx).2.1 _ j,
    fun u hu => owner_bounds ha hu,?_⟩
  · intro h hh i
    exact band_unique v.frame.apart v.frame.width (active (retains he hh i k)).2
      (v.frame.band_slot (mark_mem he hh) i)
  intro h hh i j hb
  have hx := (v.frame.mark_point hb (mark_mem he hh)).2
  change pixel (amplify (tile p.J 0 e.2) k (point v.X v.Y (markPair v.q i j h))) =
    pixel (amplify (tile p.J 0 e.2) k (v.w h))
  rw [hx]

theorem line_bound (he : p.Admissible m e) (k : Nat) :
    (board p e k).lines.length ≤ 16*m :=
  Nat.le_trans (sub_choose _ _).length_le he.ready.conflict

theorem marks_bound (he : p.Admissible m e) (k : Nat) :
    p.H e.2 ≤ 3072*D*d*(board p e k).marks.length := he.bounds.cores.1

theorem window (ht : 0<T.side) (k : Nat) {u : R×R} (hu : Half T u) :
    (0≤(amplify T k u).1 ∧ (amplify T k u).1<cnt R (2^k)) ∧
    (0≤(amplify T k u).2 ∧ (amplify T k u).2<cnt R (2^k)) := by
  have hq := (norm_half ht u).mpr hu
  unfold Half CapProduct101.unit at hq
  dsimp only at hq
  have hp := cnt_pos (R:=R) (Nat.pow_pos (n:=k) (by decide : 0<2))
  have h₁ := OrderedRing.mul_nonneg (by grind : 0≤cnt R (2^k)) hq.1.1
  have h₂ := OrderedRing.mul_nonneg (by grind : 0≤cnt R (2^k)) hq.2.1
  have h₃ := OrderedRing.mul_pos hp (by grind : 0<1-(norm T u).1)
  have h₄ := OrderedRing.mul_pos hp (by grind : 0<1-(norm T u).2)
  unfold amplify
  dsimp only
  grind

theorem mark_site (ha : Accumulates R) (he : p.Admissible m e) (k : Nat)
    {h : I} (hh : h∈(board p e k).marks) :
    let z := (board p e k).mark h
    (0≤z.1 ∧ z.1<((2^k:Nat):Int)) ∧ (0≤z.2 ∧ z.2<((2^k:Nat):Int)) := by
  have hq := window (tile_pos p.gauge.pos 0 e.2) k (inner_root he hh)
  exact ⟨index_range ha hq.1.1 hq.1.2,index_range ha hq.2.1 hq.2.2⟩

end
end CapOwners101
