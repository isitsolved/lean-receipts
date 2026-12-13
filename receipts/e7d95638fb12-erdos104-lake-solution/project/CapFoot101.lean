import CapNormal101
import CapGeometry101
/-!
# Finite metric supply for the contraction step

The offset of the observation window is arbitrary and integer-valued.
There is no limiting real chart or simultaneous realization assumption.
-/
namespace CapFoot101
open Lean.Grind CapChart101 CapRoles101 CapRank101 CapBinary101 CapWide101
  CapProjection101 CapRecords101 CapRound101 CapSquare101 CapSite101
  CapInteger101 CapGeometry101 CapNormal101 CapPairs101
noncomputable section
set_option maxHeartbeats 800000
variable {V I R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
  {η t y g x : R} {c j i : Int} {D m d : Nat} {o z : Site}
  {B : Board V I} {X Y:V→R} {W : I→R×R} {v w : V} {e:I}

def delta (D:Nat) (z:Site) := z.1*z.1+z.2*z.2 ≤ (D:Int)*(D:Int)
def rel (o z:Site) : Site := (z.1-o.1,z.2-o.2)

theorem axis_sq (i:Int) : 0≤i*i := by
  by_cases h : 0≤i
  · exact Int.mul_nonneg h h
  have := Int.mul_nonneg (by omega : 0≤ -i) (by omega : 0≤ -i)
  grind

theorem axis_le (h : i*i≤(D:Int)*D) : -(D:Int)≤i ∧ i≤(D:Int) := by
  by_cases h₁ : i>D
  · have := Int.mul_pos (by omega : 0<i-D) (by omega : 0<i+D)
    grind
  by_cases h₂ : i< -(D:Int)
  · have := Int.mul_pos (by omega : 0< -i-D) (by omega : 0< -i+D)
    grind
  omega

theorem delta_square (h : delta D (rel o z)) : z∈square o D := by
  rw [mem_square]
  have h₁ := axis_sq (rel o z).1
  have h₂ := axis_sq (rel o z).2
  unfold delta at h
  have hi := axis_le (by omega : (rel o z).1*(rel o z).1≤(D:Int)*D)
  have hj := axis_le (by omega : (rel o z).2*(rel o z).2≤(D:Int)*D)
  unfold rel at *
  omega

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem emb_sub (i j:Int) : emb R (i-j)=emb R i-emb R j := by
  have h := emb_add (R:=R) (i-j) j
  rw [show i-j+j=i by omega] at h
  grind

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem emb_mul (i j:Int) : emb R (i*j)=emb R i*emb R j := by
  have nr (x:Int) (n:Nat) : emb R (x*n)=emb R x*cnt R n := by
    induction n with
    | zero => rw [cnt_zero,show x*(0:Nat)=(0:Nat) by omega,emb_nat,cnt_zero];grind
    | succ n ih =>
      rw [show x*(n+1:Nat)=x*n+x by grind,emb_add,ih,cnt_succ];grind
  have hx : i*j=i*(j.toNat:Int)-i*((-j).toNat:Int) := by
    rw [←Int.mul_sub,show (j.toNat:Int)-((-j).toNat:Int)=j by omega]
  rw [hx,emb_sub,nr,nr]
  unfold emb
  grind

theorem real_delta (D:Nat) (z:Site) :
    delta D z ↔ emb R z.1*emb R z.1+emb R z.2*emb R z.2 ≤ cnt R D*cnt R D := by
  unfold delta
  rw [← emb_le (R:=R),emb_add,emb_mul,emb_mul,emb_mul,emb_nat]

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem count2 : cnt R 2 = 2 := by rw [cnt_succ,cnt_succ,cnt_zero];grind

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem count1024 : cnt R 1024 = 1024 := by
  rw [show 1024=2*2*(16*16) by decide,cnt_mul,cnt_mul,cnt_mul,count2,cnt_constants.1]
  grind

def Rate (η:R) (d:Nat) := 1024≤d ∧ 1024≤η*η*cnt R d

theorem choose_rate (ha : Accumulates R) (hη:0<η) : ∃ d:Nat, Rate η d := by
  have hp := OrderedRing.mul_pos hη hη
  obtain ⟨n,hn⟩ := exists_upper ha (1024/(η*η))
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_right hn (by grind : 0≤η*η)
  rw [Field.div_mul_cancel (by grind : η*η≠0)] at h₁
  refine ⟨1024+n,by omega,?_⟩
  have h₂ := cnt_mono (R:=R) (by omega : n≤1024+n)
  have := OrderedRing.mul_le_mul_of_nonneg_right h₂ (by grind : 0≤η*η)
  grind

structure Terms (η:R) (D m:Nat) : Prop where
  large : 1024≤D
  small : m≤D
  pay : Scale (cnt R D) (cnt R m)
  gain : 1024*cnt R m ≤ η*η*cnt R D

theorem terms (hd : Rate η d) (hD:d≤D) : Terms η D (D/d) := by
  obtain ⟨hn,hq⟩ := hd
  have h₁ := cnt_mono (R:=R) (Nat.mul_div_le D d)
  rw [cnt_mul] at h₁
  have h₂ := cnt_mono (R:=R) (by omega : 1024≤d)
  rw [count1024] at h₂
  have h₃ := cnt_nonneg (R:=R) (D/d)
  have h₄ := OrderedRing.mul_le_mul_of_nonneg_right h₂ h₃
  refine ⟨by omega,Nat.div_le_self D d,⟨?_,by grind⟩,?_⟩
  · have hi := cnt_mono (R:=R) (Nat.div_pos hD (by omega : 0<d))
    rw [cnt_succ,cnt_zero] at hi;grind
  have := OrderedRing.mul_le_mul_of_nonneg_right hq h₃
  have := OrderedRing.mul_le_mul_of_nonneg_left h₁ (sq_nonneg η)
  grind

theorem shrunk {a b:Int} (h : Terms η D m)
    (hs : emb R a*emb R a+emb R b*emb R b≤
     (cnt R D-cnt R m)*(cnt R D-cnt R m)) : delta (D-m) (a,b) := by
  have hh := congrArg (cnt R) (Nat.sub_add_cancel h.small)
  rw [cnt_add] at hh
  rw [real_delta (R:=R),show cnt R (D-m)=cnt R D-cnt R m by grind]
  exact hs

theorem extended {a b:Int} (hs : emb R a*emb R a+emb R b*emb R b ≤
     2*cnt R D*(2*cnt R D)) : delta (2*D) (a,b) := by
  rw [real_delta (R:=R),cnt_mul,count2]; exact hs

def offset (o:Site) (t y:R) := y-emb R o.1*t-emb R o.2
def center (o:Site) (t y:R) := foot t (offset o t y)
def start (o:Site) (t y:R) := index (t*center o t y)
def Segment (c:Int) (m:Nat) (i:Int) := c≤i ∧ i≤c+2*(m:Int)

theorem start_close (ha:Accumulates R) (o:Site) (t y:R) :
    Box 1 (emb R (start o t y) - t*center o t y) := by
  have := assigned ha (t*center o t y)
  unfold UnitAt at this
  unfold Box start
  grind

theorem on_piece (ha : Accumulates R) (hm:1≤cnt R m)
    (hi : Segment (start o t y) m i) (hx : Box 1 (x-emb R i)) :
    Box (3*cnt R m) (x-t*center o t y) := by
  have hl := (emb_le (R:=R)).mpr hi.1
  have hh := (emb_le (R:=R)).mpr hi.2
  rw [emb_add,show (2:Int)*m=((2*m:Nat):Int) by omega,emb_nat,cnt_mul,count2] at hh
  have hc : UnitAt (start o t y) (t*center o t y) := assigned ha _
  unfold UnitAt at hc
  unfold Box at *
  grind

theorem near_assigned (ha:Accumulates R) (x:R) (i:Int) :
    Box 1 ((x-emb R i)-emb R (index x-i)) := by
  rw [emb_sub]
  have hi := assigned ha x
  unfold UnitAt at hi
  unfold Box
  grind

def tx (R:Type) [Field R] (o:Site) (j:Int) := emb R (j-o.1)
def ty (o:Site) (t y:R) (j:Int) := (y-emb R j*t)-emb R o.2

theorem line (o:Site) (t y:R) (j:Int) :
    height t (center o t y) = tx R o j*t+ty o t y j := by
  unfold center
  rw [foot_eq]
  unfold tx ty offset
  rw [emb_sub]
  grind

theorem tick_y (ha:Accumulates R) (o:Site) (t y:R) (j:Int) :
    Box 1 (ty o t y j - emb R (rel o (tick t y j)).2) :=
  near_assigned ha _ _

theorem touch_line {p:R×R} (o:Site) (hp : y=p.1*t+p.2) :
    height t (center o t y) = (p.1-emb R o.1)*t+(p.2-emb R o.2) := by
  unfold center
  rw [foot_eq]
  unfold offset
  grind

theorem initial_cost (ha:Accumulates R) (h:Terms η D m)
    (hz:delta D (rel o (tick t y j))) :
    cost t (center o t y) ≤ cnt R D*cnt R D + 3*cnt R m*cnt R D :=
  initial h.pay (line o t y j) (tick_y ha o t y j) ((real_delta (R:=R) _ _).mp hz)

theorem source_tick (ha:Accumulates R) (h:Terms η D m) (ht : Box 1 t)
    (hg:cost t (center o t y) ≤ cnt R D*cnt R D+3*cnt R m*cnt R D)
    (hi:Segment (start o t y) m (i-o.1)) : delta (2*D) (rel o (tick t y i)) := by
  have he : Box 1 (tx R o i-emb R (i-o.1)) := by unfold Box tx;grind
  exact extended (local_pixel h.pay hg ht (line o t y i)
    (on_piece ha h.pay.thick hi he) he (tick_y ha o t y i))

theorem source_mark {p:R×R} (ha:Accumulates R) (h:Terms η D m) (ht : Box 1 t)
    (hg:cost t (center o t y) ≤ cnt R D*cnt R D+3*cnt R m*cnt R D)
    (hp : y=p.1*t+p.2) (hi:Segment (start o t y) m ((pixel p).1-o.1)) :
    delta (2*D) (rel o (pixel p)) :=
  extended (local_pixel h.pay hg ht (touch_line o hp)
    (on_piece ha h.pay.thick hi (near_assigned ha p.1 o.1))
    (near_assigned ha p.1 o.1) (near_assigned ha p.2 o.2))

theorem recipient {p:R×R} {s q:R} (ha:Accumulates R) (h:Terms η D m) (hη:0<η)
    (ht : Box 1 t) (hs : Box 1 s) (hsep : ¬ Box (4*η) (t-s))
    (hg:cost t (center o t y) ≤ cnt R D*cnt R D+3*cnt R m*cnt R D)
    (hp : y=p.1*t+p.2) (hq : q=p.1*s+p.2)
    (hi:Segment (start o t y) m ((pixel p).1-o.1)) :
    delta (D-m) (rel o (tick s q (start o s q+o.1))) := by
  have hh := advance h.pay hg hs ht hsep h.gain hη
    (on_piece ha h.pay.thick hi (near_assigned ha p.1 o.1))
    (touch_line o hp) (touch_line o hq)
  have hx : Box 1 (tx R o (start o s q+o.1)-s*center o s q) := by
    rw [tx,show start o s q+o.1-o.1=start o s q by omega]
    exact start_close ha o s q
  exact shrunk h (foot_pixel h.pay hh hs (line o s q (start o s q+o.1))
      hx (tick_y ha o s q (start o s q+o.1)))

theorem axis_bound {a b:Int} (ha : -b≤a) (hb : a≤b) : a*a≤b*b := by
  have := Int.mul_nonneg (by omega : 0≤b-a) (by omega : 0≤b+a)
  grind

theorem owner_inside {u:Site} (hD : 4≤D) (hz : delta (2*D) (rel o z)) (hu : u∈square z 2) :
    delta (4*D) (rel o u) := by
  have hz' := delta_square hz
  rw [mem_square] at hu hz'
  have hx := axis_bound (a:=u.1-o.1) (b:=2*(D:Int)+2) (by omega) (by omega)
  have hy := axis_bound (a:=u.2-o.2) (b:=2*(D:Int)+2) (by omega) (by omega)
  have hh := Int.mul_le_mul_of_nonneg_right (by omega : 4≤(D:Int)) (by omega : 0≤(D:Int))
  unfold delta rel
  dsimp only
  grind

theorem slot_of_uses {q:Quad V} (h:q.Uses v) : ∃ r, slot r q=v := by
  rcases h with h|h|h|h
  · exact ⟨.A,h.symm⟩
  · exact ⟨.B,h.symm⟩
  · exact ⟨.C,h.symm⟩
  · exact ⟨.D,h.symm⟩

theorem uses_role (hb:B.Valid) (he:e∈B.marks) (h:(B.quad e).Uses v) :
    v∈B.lines ∧ slot (B.role v) (B.quad e)=v := by
  obtain ⟨r,rfl⟩ := slot_of_uses h
  rw [hb.roles e he r]
  exact ⟨hb.uses e he r,rfl⟩

/-- Columns in the output are relative to the observation site. A
recipient's witnessing tick and its mark-owning tick need not coincide. -/
structure Ticket (B:Board V I) (o:Site) (v:V) (D m:Nat) (c:Int) : Prop where
  donors : ∀ j:Int, Segment c m (j-o.1) → delta (2*D) (rel o (B.tick v j))
  marks : ∀ e∈B.marks, (B.quad e).Uses v → Segment c m ((B.mark e).1-o.1) →
    delta (2*D) (rel o (B.mark e)) ∧
      ∀ w, (B.quad e).Uses w → delta (4*D) (rel o (B.tick w (B.mark e).1)) ∧
        (w≠v → ∃ j:Int, delta (D-m) (rel o (B.tick w j)))

theorem supply (ha:Accumulates R) (hη:0<η) (h:Terms η D m)
    (hb:B.Valid) (f:Faithful η B X Y W) (hv:v∈B.lines)
    (hz:delta D (rel o (B.tick v j))) :
    Ticket B o v D m (start o (X v) (Y v)) := by
  rw [f.ticks v hv] at hz
  have hg := initial_cost ha h hz
  have ht := f.bounded v hv
  constructor
  · intro i hi
    rw [f.ticks v hv]
    exact source_tick ha h ht hg hi
  intro e he hve hi
  have hp := (f.exactHits e he v hv).mpr hve
  rw [f.marks e he] at hi
  have hm := source_mark ha h ht hg hp hi
  rw [←f.marks e he] at hm
  refine ⟨hm,?_⟩
  intro w hwe
  obtain ⟨hw,hws⟩ := uses_role hb he hwe
  constructor
  · have ho := hb.owner he (B.role w)
    rw [hws] at ho
    exact owner_inside (by have := h.large;omega) hm ho
  intro hne
  have hsep : B.role v≠B.role w := by
    intro hh
    have hv' := (uses_role hb he hve).2
    rw [hh,hws] at hv'
    exact hne hv'
  have hq := (f.exactHits e he w hw).mpr hwe
  refine ⟨start o (X w) (Y w)+o.1,?_⟩
  rw [f.ticks w hw]
  exact recipient ha h hη ht (f.bounded w hw) (f.separated v hv w hw hsep) hg hp hq hi

theorem uniform (ha:Accumulates R) (hη:0<η) :
    ∃ d:Nat, 1024≤d ∧ ∀ D:Nat,d≤D→
      ∀ (B:Board V I) (X Y:V→R) (W:I→R×R), B.Valid → Faithful η B X Y W →
      ∀ o:Site,∀ v∈B.lines,∀ j:Int, delta D (rel o (B.tick v j)) →
        ∃ c:Int, Ticket B o v D (D/d) c := by
  obtain ⟨d,hd⟩ := choose_rate ha hη
  exact ⟨d,hd.1,fun _ hD _ _ _ _ hb f _ _ hv _ hz =>
    ⟨_,supply ha hη (terms hd hD) hb f hv hz⟩⟩

end
end CapFoot101

