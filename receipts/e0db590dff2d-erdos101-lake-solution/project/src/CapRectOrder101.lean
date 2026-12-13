import CapRectPair101

/- The same rank observable is used for both opposing slope groups.
No asymptotic passage or moment assumption is needed. -/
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

variable {G : H → Prop} {P : V → Prop} {r : R}


def vote (R : Type) [Field R] (P : V → Prop) (x : V) : R := ind R (P x)

def Tags (L : List H) (D : Slice H V) (P : V → Prop) (G : H → Prop) :=
  ∀ z∈L, ∀ x∈D.cell z, P x ↔ G z

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem Tags.matching (h : Tags L D P G) (z : H) (hz : z∈L) (x : V) (hx : x∈D.cell z) :
    vote R P x=ind R (G z) := by unfold vote; rw [h z hz x hx]

theorem Tags.compare (h : Tags L D P G) (ad : Regular L w t A D)
    (bd : Regular L w t B D) (hf : ∀ y, 0≤f y ∧ f y≤1) :
    let P₀ := avg D.pool (vote R P)
    let lhs := mass L (fun z => w z*(avg (B.cell z) f*ind R (G z))) -
        mass L (fun z => w z*(avg (A.cell z) f*ind R (G z)))
    let rhs := (avg B.pool f-avg A.pool f)*P₀
    lhs≤rhs+3*t ∧ rhs≤lhs+3*t := by
  have rng : ∀ x, 0≤vote R P x ∧ vote R P x≤1 := fun _ => ind_unit _
  have a₀ := ad.indicator hf rng h.matching
  have b₀ := bd.indicator hf rng h.matching
  dsimp
  grind

theorem Tags.bound (h : Tags L D P G) (ad : Regular L w t A D)
    (ab : Regular L w t A B) (bd : Regular L w t B D)
    (norm : cnt R A.pool.length*(r*r)=1) (hr : 0≤r)
    (ord : ∀ z∈L, G z → ∀ x∈A.cell z, ∀ y∈B.cell z, f x<f y)
    (hk : 0≤κ) :
    let T := rank A.pool (fun _ => r) f
    let P₀ := avg D.pool (vote R P)
    κ*(P₀-3*t-κ) ≤ (avg B.pool T-avg A.pool T)*P₀+3*t := by
  let T := rank A.pool (fun _ => r) f
  let N := fun q : V × V => ind R (Near A.pool (fun _ => r) f κ q.1 q.2)
  let F := fun z => pair (A.cell z) (B.cell z) N
  have unit : UnitWeight A.pool (fun _ => r) :=
    ⟨fun _ => hr,by rw [mass_const]; exact norm⟩
  have near : mass L (fun z => w z*F z) ≤ κ+t :=
    Std.le_trans (ab.test (f:=N) (fun _ => ind_unit _)).1 (by
      have hu : pair A.pool B.pool N≤κ :=
        rank_near ab.left.positive ab.right.positive norm hk f
      grind)
  have one (z : H) (hz : z∈L) :
      κ*(w z*ind R (G z)-w z*F z) ≤
       w z*(avg (B.cell z) T*ind R (G z))-w z*(avg (A.cell z) T*ind R (G z)) := by
    have hw : 0≤w z := by have := ab.positive _ hz; grind
    have ha := ab.left.live z hz
    have hb := ab.right.live z hz
    by_cases hg : G z
    · have gap : κ*(1-F z) ≤ avg (B.cell z) T-avg (A.cell z) T :=
        gap_strict ha hb (ord z hz hg) _
      have hm := mul_le_mul_of_nonneg_left gap hw
      rw [show ind R (G z)=1 by simp [ind,hg]]
      grind
    have hn : 0≤F z := (pair_range ha hb (f:=N) (fun _ => ind_unit _)).1
    have hg' := mul_nonneg hk (mul_nonneg hw hn)
    rw [show ind R (G z)=0 by simp [ind,hg]]
    grind
  have all := mass_le L (f:=fun z => κ*(w z*ind R (G z)-w z*F z))
    (g:=fun z => w z*(avg (B.cell z) T*ind R (G z))-w z*(avg (A.cell z) T*ind R (G z))) one
  rw [mass_mul,mass_sub,mass_sub] at all
  have read := (ad.read (g:=vote R P) (fun _ => ind_unit _) h.matching).2
  have co := (h.compare ad bd (f:=T) (rank_unit unit f)).1
  have l : avg D.pool (vote R P)-3*t-κ ≤
      mass L (fun z => w z*ind R (G z))-mass L (fun z => w z*F z) := by grind
  exact Std.le_trans (mul_le_mul_of_nonneg_left l hk) (Std.le_trans all co)

theorem Tags.reverse (h : Tags L D P G) (ad : Regular L w t A D)
    (bd : Regular L w t B D) (norm : cnt R A.pool.length*(r*r)=1) (hr : 0≤r)
    (ord : ∀ z∈L, G z → ∀ x∈A.cell z, ∀ y∈B.cell z, f y≤f x) :
    let T := rank A.pool (fun _ => r) f
    (avg B.pool T-avg A.pool T)*avg D.pool (vote R P)≤3*t := by
  let T := rank A.pool (fun _ => r) f
  have unit : UnitWeight A.pool (fun _ => r) :=
    ⟨fun _ => hr,by rw [mass_const]; exact norm⟩
  have all := mass_le L (f:=fun z => w z*(avg (B.cell z) T*ind R (G z)))
    (g:=fun z => w z*(avg (A.cell z) T*ind R (G z))) (by
      intro z hz
      by_cases hg : G z
      · have gap : avg (B.cell z) T≤avg (A.cell z) T :=
          gap_reverse (ad.left.live z hz) (bd.left.live z hz) (ord z hz hg) _ r
        have hm := mul_le_mul_of_nonneg_left gap (show 0≤w z by have := ad.positive _ hz; grind)
        rw [show ind R (G z)=1 by simp [ind,hg]]
        grind
      rw [show ind R (G z)=0 by simp [ind,hg]]
      grind)
  have co := (h.compare ad bd (f:=T) (rank_unit unit f)).2
  change (avg B.pool T-avg A.pool T)*avg D.pool (vote R P)≤3*t
  grind


theorem gap_arith {u v x : R} (hp : 0<p) (small : p≤1)
    (ht : 128*t=p*p) (hk : 2*κ=p)
    (hu : 0≤u ∧ u≤1) (hv : 1≤4*v)
    (h : κ*(u-3*t-κ)≤x*u+3*t) (h' : x*v≤3*t) :
    u<p := by
  have tpos : 0<t := by have := mul_pos hp hp; grind
  have head : x≤12*t := by
    by_cases hx : x≤0
    · grind
    have := mul_le_mul_of_nonneg_left hv (show 0≤x by grind)
    grind
  have up := mul_le_mul_of_nonneg_right head hu.1
  have up' := mul_le_mul_of_nonneg_left hu.2 (show 0≤t by grind)
  apply Classical.byContradiction; intro hn
  have lo := mul_le_mul_of_nonneg_left (show p≤u by grind) (show 0≤p by grind)
  have lo' := mul_le_mul_of_nonneg_right small (show 0≤t by grind)
  have hk' : κ*(u-3*t-κ)+κ*(u-3*t-κ)=p*(u-3*t)-64*t := by grind
  grind

theorem vote_bound (hs : 0<a.length) {P Q : V → Prop}
    (h : CapAD101.pop a P ≤ 4*CapAD101.pop a Q) :
    avg a (vote R P) ≤ 4*avg a (vote R Q) := by
  have ht := cnt_mono (R:=R) h
  have four : cnt R 4 = 4 := by rw [cnt_succ,cnt_succ,cnt_succ,cnt_succ,cnt_zero]; grind
  rw [cnt_mul,four] at ht
  have hp := inv_pos (vol_pos (R:=R) hs)
  have := mul_le_mul_of_nonneg_right ht (show 0≤(vol R a)⁻¹ by grind)
  unfold vote avg
  rw [ind_count,ind_count]
  grind

theorem vote_quarter (hs : 0<a.length) {P : V → Prop}
    (h : a.length ≤ 4*CapAD101.pop a P) :
    1≤4*avg a (vote R P) := by
  have ht := cnt_mono (R:=R) h
  have four : cnt R 4=4 := by rw [cnt_succ,cnt_succ,cnt_succ,cnt_succ,cnt_zero]; grind
  rw [cnt_mul,four] at ht
  change vol R a≤_ at ht
  have hp := vol_pos (R:=R) hs
  have hh := Field.mul_inv_cancel (show vol R a≠0 by grind)
  have hv := inv_pos hp
  have := mul_le_mul_of_nonneg_right ht (show 0≤(vol R a)⁻¹ by grind)
  unfold vote avg
  rw [ind_count]
  grind

open CapSlopeOrder101 (Major Back median_turn test increasing decreasing)
open CapSector101 (Plane sector)

theorem slope_concentrate (root : PositiveRoots R)
    (ab : Regular L w t A B) (ad : Regular L w t A D) (bd : Regular L w t B D)
    (hp : 0<p) (small : p≤1) (ht : 128*t=p*p)
    (e : Plane F R) (d : R × R) (x y : V → F) (m : H → F)
    (narrow : ∀ z∈L, ∀ a∈A.cell z, ∀ b∈B.cell z, sector e d (x a) (x b))
    (mark : ∀ z∈L, ∀ a∈A.cell z, ∀ b∈B.cell z, y b-y a=m z*(x b-x a))
    (slope : ∀ z∈L, ∀ a∈D.cell z, y a=m z) :
    ∃ o : R × R, avg D.pool (vote R (fun a => (e.re (y a),e.im (y a))≠o)) < 4*p := by
  obtain ⟨o,h,r,hg,hh⟩ := median_turn e D.pool ad.right.positive y
  obtain ⟨u,hu,he⟩ := uniform_exists root ad.left.positive
  let f := fun a => test e d o h r (x a) (y a)
  let T := rank A.pool (fun _ => u) f
  let G := fun z => Major e o h (m z)
  let H' := fun z => Back e o h r (m z)
  let P := fun a => Major e o h (y a)
  let Q := fun a => Back e o h r (y a)
  have g₀ : Tags L D P G := fun z hz a ha => by unfold P G; rw [slope z hz a ha]
  have h₀ : Tags L D Q H' := fun z hz a ha => by unfold Q H'; rw [slope z hz a ha]
  have up : ∀ z∈L, G z → ∀ a∈A.cell z, ∀ b∈B.cell z, f a<f b :=
    fun z hz hG a ha b hb => increasing (narrow z hz a ha b hb) hG (mark z hz a ha b hb)
  have low : ∀ z∈L, H' z → ∀ a∈A.cell z, ∀ b∈B.cell z, f b≤f a :=
    fun z hz hG a ha b hb => decreasing (narrow z hz a ha b hb) hG (mark z hz a ha b hb)
  have hu' : 0≤u := by grind
  let κ := p/2
  have hk : 2*κ=p := by unfold κ; have := Field.div_mul_cancel (x:=p) (show (2:R)≠0 by grind); grind
  have g := g₀.bound ad ab bd he hu' up (show 0≤κ by grind)
  have v := h₀.reverse ad bd he hu' low
  have med := vote_quarter (R:=R) ad.right.positive hh
  have ps := avg_range ad.right.positive (f:=vote R P) (fun _ => ind_unit _)
  have few := gap_arith (x:=avg B.pool T-avg A.pool T) hp small ht hk ps med g v
  have all := vote_bound (R:=R) ad.right.positive hg
  refine ⟨o,?_⟩
  unfold P at few
  grind

end
end CapPacking101
#print axioms CapPacking101.Tags.bound
#print axioms CapPacking101.Tags.reverse
#print axioms CapPacking101.gap_arith
#print axioms CapPacking101.slope_concentrate
