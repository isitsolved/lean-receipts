import CapOwners101
/-!
# Exact common witness at the stated integer magnification

Each site record is witnessed together with every other record, including
off-window crossings.  Affine normalization changes neither incidence nor
the no-five property.  In particular vertical pencils are covered as well.
-/
namespace CapGeometry101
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

open CapOwners101 CapPlane101
variable {u : R×R} {L : List V} {X Y : V→R} {K : R} {y : V}

theorem cancel {a b c : R} (hc : c≠0) (h : a*c=b*c) : a=b := by
  have h₁ := Field.mul_inv_cancel hc
  have h₂ := congrArg (fun x => x*c⁻¹) h
  have h₃ := congrArg (fun x => a*x) h₁
  have h₄ := congrArg (fun x => b*x) h₁
  grind

theorem source_no_five (v : View V I R η A D d m₀) : NoFive v.input.s v.X v.Y := by
  intro U hu hl ℓ ho
  unfold On at ho
  by_cases hb : ℓ.B=0
  · obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil U (List.ne_nil_of_length_pos (by omega))
    have ha : ℓ.A≠0 := by have := ℓ.proper;grind
    apply v.input.raw.cap U hu hl
    refine ⟨shear v.input.x v.input.y v.t x,0,-v.t,1,?_⟩
    intro y hy
    have hxy : v.X y=v.X x := cancel ha (by have := ho x hx;have := ho y hy;grind)
    have he := v.chart.injective (hu.subset hy) (hu.subset hx) hxy
    refine ⟨v.input.y y,?_,?_⟩
    · unfold shear at *
      grind
    grind
  obtain ⟨s,hs,hv⟩ := v.frame.data.cap (-ℓ.A/ℓ.B) (ℓ.K/ℓ.B)
  have hsub : U ⊆ s := by
    intro x hx
    apply hv x (hu.subset hx)
    have h₁ := Field.div_mul_cancel (x:= -ℓ.A) hb
    have h₂ := Field.div_mul_cancel (x:=ℓ.K) hb
    have h₃ := congrArg (fun z:R => z*v.X x) h₁
    have h₄ := ho x hx
    exact cancel hb (by grind)
  have := (hu.nodup v.frame.data.vertices).length_le_of_subset hsub
  omega

theorem ordinate_id (ht : 0<T.side) (k : Nat) (X Y : V → R) (x : V) :
    ordinate T k X Y x*T.side=cnt R (2^k)*(Y x-T.lo.1*X x-T.lo.2) := by
  have hx := Field.div_mul_cancel (x:=Y x-T.lo.1*X x-T.lo.2) (by grind : T.side≠0)
  have := congrArg (fun z:R => cnt R (2^k)*z) hx
  unfold ordinate moved
  grind

theorem ordinate_point (ht : 0<T.side) (k : Nat) (hp : Points L X Y) :
    Points L X (ordinate T k X Y) := by
  intro x hx y hy hxy hy'
  apply hp x hx y hy hxy
  have hn := cnt_pos (R:=R) (Nat.pow_pos (n:=k) (by decide : 0<2))
  have h₁ := ordinate_id ht k X Y x
  have h₂ := ordinate_id ht k X Y y
  exact cancel (by grind : cnt R (2^k)≠0) (by grind)

theorem ordinate_cap (ht : 0<T.side) (k : Nat) (hp : NoFive L X Y) :
    NoFive L X (ordinate T k X Y) := by
  intro U hu hl ℓ ho
  let H := cnt R (2^k)
  have hn : 0<H := cnt_pos (Nat.pow_pos (n:=k) (by decide : 0<2))
  let a := ℓ.A*T.side-ℓ.B*H*T.lo.1
  let b := ℓ.B*H
  let c := ℓ.K*T.side+ℓ.B*H*T.lo.2
  have hab : a≠0 ∨ b≠0 := by
    by_cases h : ℓ.B=0
    · left
      unfold a
      intro hn'
      have ha : ℓ.A≠0 := by have := ℓ.proper;grind
      exact ha (cancel (by grind : T.side≠0) (by grind))
    right
    intro hb
    unfold b at hb
    exact h (cancel (by grind : H≠0) (by grind))
  apply hp U hu hl ⟨a,b,c,hab⟩
  intro x hx
  have h₁ := congrArg (fun z:R => z*T.side) (ho x hx)
  have h₂ := congrArg (fun z:R => ℓ.B*z) (ordinate_id ht k X Y x)
  unfold On a b c H
  dsimp only
  grind

theorem amplify_inj (ht : 0<T.side) {w : R×R}
    (he : amplify T k u=amplify T k w) : u=w := by
  have hn := cnt_pos (R:=R) (Nat.pow_pos (n:=k) (by decide : 0<2))
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  dsimp only [amplify] at h₁ h₂
  have h₃ : (norm T u).1=(norm T w).1 := cancel (by grind : cnt R (2^k)≠0) (by grind)
  have h₄ : (norm T u).2=(norm T w).2 := cancel (by grind : cnt R (2^k)≠0) (by grind)
  have := norm_id ht u
  have := norm_id ht w
  exact Prod.ext (by grind) (by grind)

theorem scaled_iff (ht : 0<T.side) (k : Nat) (X Y : V→R) (x : V) (u : R×R) :
    Touch X (ordinate T k X Y) (amplify T k u) x ↔ Touch X Y u x := by
  refine ⟨?_,scaled_touch X Y ht k⟩
  intro hh
  apply (moved_touch X Y x ht u).mp
  have hn := cnt_pos (R:=R) (Nat.pow_pos (n:=k) (by decide : 0<2))
  unfold Touch at *
  dsimp only [ordinate,amplify] at hh
  exact cancel (by grind : cnt R (2^k)≠0) (by grind)

structure Faithful (η : R) (B : Board V I) (X Y : V→R) (W : I→R×R) : Prop where
  cap : NoFive B.lines X Y
  points : Points B.lines X Y
  bounded : ∀ x∈B.lines, Box 1 (X x)
  separated : ∀ x∈B.lines,∀ y∈B.lines, B.role x≠B.role y → ¬Box (4*η) (X x-X y)
  exactHits : ∀ e∈B.marks,∀ v∈B.lines, Touch X Y (W e) v ↔ (B.quad e).Uses v
  mark_ids : ∀ e∈B.marks,∀ f∈B.marks,W e=W f → e=f
  unique : PairUnique B.marks B.quad
  ticks : ∀ v∈B.lines,∀ x, B.tick v x=CapInteger101.tick (X v) (Y v) x
  marks : ∀ e∈B.marks, B.mark e=pixel (W e)
  pairs : ∀ p∈B.pairs, B.cross p=pixel (point X Y p)

theorem faithful (he : p.Admissible m e) (k : Nat) :
    Faithful η (board p e k) v.X (ordinate (tile p.J 0 e.2) k v.X v.Y)
      (fun h => amplify (tile p.J 0 e.2) k (v.w h)) := by
  have ht := tile_pos p.gauge.pos 0 e.2
  have hs : (board p e k).lines.Sublist v.input.s :=
    (sub_choose _ _).trans he.ready.carriers
  have hp : Points (board p e k).lines v.X v.Y :=
    fun x hx y hy => v.frame.physical.points x (hs.subset hx) y (hs.subset hy)
  refine ⟨ordinate_cap ht k ((source_no_five v).restrict hs),
    ordinate_point ht k hp,fun _ hx => (active hx).2.1,
    fun _ hx _ hy => band_sep v.frame.apart v.frame.width (active hx).2 (active hy).2,
    ?_,?_,?_,fun _ _ _ => rfl,fun _ _ => rfl,?_⟩
  · intro a ha x hx
    rw [scaled_iff ht k]
    exact v.frame.physical.exactHits a (mark_mem he ha) x (hs.subset hx)
  · intro a ha b hb h
    exact v.frame.physical.ids a (mark_mem he ha) b (mark_mem he hb) (amplify_inj ht h)
  · intro a ha b hb
    exact v.frame.data.uniq a (mark_mem he ha) b (mark_mem he hb)
  intro q hq
  have hs := slope_ne v.frame.apart v.frame.width (across hq)
  have hm := point_hits (Y:=v.Y) hs
  have hx := point_unique hs (scaled_touch _ _ ht k hm.1) (scaled_touch _ _ ht k hm.2)
  rw [hx]
  rfl

end
end CapGeometry101
