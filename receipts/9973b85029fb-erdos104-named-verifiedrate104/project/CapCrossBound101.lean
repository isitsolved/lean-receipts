import CapSignal101
/-!
# Inter-role crossings are recorded within a fixed multiple of the window

Unlike a displacement argument along measured marks, this applies also to
carriers with no *common* mark. It only uses two observed ticks.
-/
namespace CapCrossBound101
open Lean.Grind CapChart101 CapRoles101 CapRank101 CapWide101 CapProjection101
  CapRecords101 CapRound101 CapSquare101 CapSite101 CapNormal101 CapPairs101
  CapGeometry101 CapFoot101 CapBits101 CapSignal101
noncomputable section
set_option maxHeartbeats 700000
variable {V I R:Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
  {η x y t s u v k A:R} {d D:Nat} {i j:Int} {o:Site} {B:Board V I}
  {X Y:V→R} {W:I→R×R} {p:V×V} {a b r:Ref} {T:Tests I}

theorem big (hD:1≤D) : 1≤cnt R D := by
  have hi := cnt_mono (R:=R) hD
  rw [cnt_succ,cnt_zero] at hi;grind

theorem ample (hd:Rate η d) (hη:0<η) : 1≤η*cnt R d := by
  have hk := big (R:=R) (by have := hd.1;omega : 1≤d)
  by_cases hh:1≤η
  · have := OrderedRing.mul_le_mul_of_nonneg_right hh (cnt_nonneg (R:=R) d)
    grind
  have hx := OrderedRing.mul_nonneg (by grind : 0≤η) (cnt_nonneg (R:=R) d)
  have := OrderedRing.mul_le_mul_of_nonneg_right (by grind : η≤1) hx
  have := hd.2
  grind

theorem tick_charge (ha:Accumulates R) (ht:Box 1 t) (hD:1≤D)
    (hz:delta D (rel o (CapInteger101.tick t y i))) :
    Box (3*cnt R D) (offset o t y) := by
  have hu := (real_delta (R:=R) _ _).mp hz
  let v := CapInteger101.emb R (rel o (CapInteger101.tick t y i)).2
  change tx R o i*tx R o i+v*v≤cnt R D*cnt R D at hu
  have hv : Box 1 (ty o t y i - v) := tick_y ha o t y i
  have hl := cnt_nonneg (R:=R) D
  have h₁ := within hl (by have := sq_nonneg v;grind : tx R o i*tx R o i ≤ cnt R D*cnt R D)
  have h₂ := within hl (by have := sq_nonneg (tx R o i);grind : v*v ≤ cnt R D*cnt R D)
  have hx := box_mul h₁ ht
  have he := line o t y i
  rw [center,foot_eq] at he
  have := big (R:=R) hD
  unfold Box at *
  grind

theorem meet_bound (hη:0<η) (hh:1≤η*k) (hk:1≤k) (hA:1≤A)
    (ht:Box 1 t) (hs:¬Box (4*η) (t-s))
    (h₁:Box (3*A) (x*t+y)) (h₂:Box (3*A) (x*s+y)) :
    Box (2*k*A) x ∧ Box (5*k*A) y := by
  have hi : Box (6*A) (x*(t-s)) := by unfold Box at *;grind
  have hu := CapTrace101.shrink hi hs (by grind)
  have hv := box_mul hu (by unfold Box;grind : Box k k)
  have he : Box (6*A*k) ((4*x)*(η*k)) := by unfold Box at *;grind
  have hx : Box (2*k*A) x := by
    have := unbox he (.inl hh)
    have := OrderedRing.mul_nonneg (by grind:0≤k) (by grind:0≤A)
    unfold Box at *;grind
  refine ⟨hx,?_⟩
  have := box_mul hx ht
  have := OrderedRing.mul_le_mul_of_nonneg_right hk (by grind:0≤A)
  unfold Box at *;grind

theorem cell_bound (hη:0<η) (hd:Rate η d) (hD:1≤D)
    (ht:Box 1 t) (hs:¬Box (4*η) (t-s))
    (h₁:Box (3*cnt R D) (x*t+y)) (h₂:Box (3*cnt R D) (x*s+y))
    (hu:Box 1 (x-u)) (hv:Box 1 (y-v)) :
    u*u+v*v≤(12*cnt R d*cnt R D)*(12*cnt R d*cnt R D) := by
  have hk := big (R:=R) (by have := hd.1;omega : 1≤d)
  have ha := big (R:=R) hD
  obtain ⟨hx,hy⟩ := meet_bound hη (ample hd hη) hk ha ht hs h₁ h₂
  have hq := OrderedRing.mul_le_mul_of_nonneg_right hk (cnt_nonneg (R:=R) D)
  have hp : Box (6*cnt R d*cnt R D) u := by unfold Box at *;grind
  have hw : Box (6*cnt R d*cnt R D) v := by unfold Box at *;grind
  have := squared hp
  have := squared hw
  have := sq_nonneg (cnt R d*cnt R D)
  grind

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem count12 : cnt R 12=12 := by
  rw [show 12=2*2*3 by decide,cnt_mul,cnt_mul,count2,cnt_succ,count2]
  grind

theorem real_bound (ha:Accumulates R) (hη:0<η) (hd:Rate η d) (hD:1≤D)
    (f:Faithful η B X Y W) (hp:p∈B.pairs)
    (hz:delta D (rel o (B.tick p.1 i))) (hw:delta D (rel o (B.tick p.2 j))) :
    delta (12*d*D) (rel o (B.cross p)) := by
  obtain ⟨ha',hb',h₀⟩ := Board.mem_pairs.mp hp
  have ht := f.bounded p.1 ha'
  have hs := f.bounded p.2 hb'
  have he := f.separated p.1 ha' p.2 hb' (distinct h₀)
  have hne : X p.1 ≠ X p.2 := by intro h;apply he;unfold Box;grind
  have ⟨h₁,h₂⟩ := point_hits (Y:=Y) (p:=p) hne
  rw [f.ticks _ ha'] at hz
  rw [f.ticks _ hb'] at hw
  have hx := tick_charge ha ht hD hz
  have hy := tick_charge ha hs hD hw
  have h₃ := touch_line (t:=X p.1) (p:=point X Y p) o h₁
  have h₄ := touch_line (t:=X p.2) (p:=point X Y p) o h₂
  rw [center,foot_eq] at h₃ h₄
  rw [h₃] at hx;rw [h₄] at hy
  rw [f.pairs p hp,real_delta (R:=R),cnt_mul,cnt_mul,count12]
  exact cell_bound hη hd hD ht he hx hy (near_assigned ha _ _) (near_assigned ha _ _)

theorem pair_ref (o:Site) (hp:p∈B.pairs) :
    ∃ r:Ref, pair B o r=some p ∧ r.1=rel o (B.cross p) := by
  have hm : p∈B.pairsAt (B.cross p) := Board.mem_pairsAt.mpr ⟨hp,rfl⟩
  obtain ⟨l,hl⟩ := List.mem_iff_getElem?.mp hm
  exact ⟨(rel o (B.cross p),l),by simp only [pair,sum_rel];exact hl,rfl⟩

theorem finite_before {x y:V} (ha:Accumulates R) (hη:0<η) (hd:Rate η d) (hD:1≤D)
    (f:Faithful η B X Y W) (T:Tests I)
    (hx:tick B o a=some x) (hy:tick B o b=some y)
    (h:Before (B.role x) (B.role y)) (hz:delta D a.1) (hw:delta D b.1) :
    ∃ r:Ref,crosses (shift o (encode B T)) a r ∧ crosses (shift o (encode B T)) b r ∧
      delta (12*d*D) r.1 := by
  obtain ⟨ha',ht⟩ := ref_tick hx
  obtain ⟨hb',hs⟩ := ref_tick hy
  have hp : (x,y)∈B.pairs := Board.mem_pairs.mpr ⟨ha',hb',h⟩
  obtain ⟨r,hr,hi⟩ := pair_ref o hp
  refine ⟨r,(crosses_eq _ _ _ _ _).mpr ⟨x,(x,y),hx,hr,.inl rfl⟩,
    (crosses_eq _ _ _ _ _).mpr ⟨y,(x,y),hy,hr,.inr rfl⟩,?_⟩
  rw [hi]
  apply real_bound (i:=o.1+a.1.1) (j:=o.1+b.1.1) ha hη hd hD f hp
  · change delta D (rel o (B.tick x _))
    rwa [ht,rel_sum]
  change delta D (rel o (B.tick y _))
  rwa [hs,rel_sum]

theorem finite_cross {k l:Role} (ha:Accumulates R) (hη:0<η) (hd:Rate η d) (hD:1≤D)
    (f:Faithful η B X Y W) (h₁:role (shift o (encode B T)) a k)
    (h₂:role (shift o (encode B T)) b l) (hne:k≠l)
    (hz:delta D a.1) (hw:delta D b.1) :
    ∃ r:Ref,crosses (shift o (encode B T)) a r ∧ crosses (shift o (encode B T)) b r ∧
      delta (12*d*D) r.1 := by
  obtain ⟨x,hx,rfl⟩ := (role_eq _ _ _ _ _).mp h₁
  obtain ⟨y,hy,rfl⟩ := (role_eq _ _ _ _ _).mp h₂
  have he : Before (B.role x) (B.role y) ∨ Before (B.role y) (B.role x) := by
    revert hne
    cases B.role x <;> cases B.role y <;> simp [Before]
  rcases he with h|h
  · exact finite_before ha hη hd hD f T hx hy h hz hw
  obtain ⟨r,hr,hr',hd'⟩ := finite_before ha hη hd hD f T hy hx h hw hz
  exact ⟨r,hr',hr,hd'⟩

end
end CapCrossBound101

