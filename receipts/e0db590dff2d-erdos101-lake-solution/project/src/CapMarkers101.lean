import CapDisk101

namespace CapMarkers101
open CapDisk101 CapProbe101
noncomputable section
open Classical Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000

structure Marker where
  c:ℂ
  r:ℝ
  pos:0<r

structure Good (A L T B:ℝ) : Prop where
  one:1≤A
  small:2*A≤L
  recenter:2*(2*A+A*(2*A+1))≤L
  merge:2*L≤T
  clear:2*T≤B
  big:A*T<B
  scale:1≤B

theorem setup (A:ℝ) (a:2<A) : ∃L T B:ℝ,Good A L T B:=by
  let L:=2*(2*A+A*(2*A+1))
  have li:2*A≤L:=by unfold L;nlinarith
  refine ⟨L,2*L,(A+1)*(2*L),by linarith,li,le_rfl,le_rfl,?_,?_,?_⟩ <;> nlinarith

def Safe (B:ℝ) (M:Finset Marker) (S:Finset ℂ) :=
  ∀x∈S,∀y∈M,B*y.r < ‖x-y.c‖
def Avoid (A T:ℝ) (U:Band) (y:Marker) := ∀z,U.halo A z → T*y.r < ‖z-y.c‖
def near (L:ℝ) (m y:Marker) := ‖m.c-y.c‖≤L*m.r
def merge (L:ℝ) (M:Finset Marker) (m:Marker) := insert m (M.filter (fun y=>¬near L m y))
def small (A:ℝ) (m y:Marker) := ‖m.c-y.c‖≤2*A*m.r

variable {A L T B:ℝ} {M:Finset Marker} {S:Finset ℂ}
  {m y:Marker} {U:Band} {z:ℂ} {k:ℕ}

theorem tri (x y z:ℂ) : ‖x-z‖≤‖x-y‖+‖y-z‖:=by
  simpa only [dist_eq_norm_sub] using dist_triangle x y z

theorem core_halo (h:1≤A) (hz:U.core z) : U.halo A z:=by
  exact ⟨hz.1.trans (le_mul_of_one_le_left (norm_nonneg _) h),
    hz.2.trans (le_mul_of_one_le_left (U.pos.le.trans U.ord) h)⟩

theorem away (g:Good A L T B) (safe:Safe B M S) (hm:m.c∈S) (hy:y∈M)
    (hz:2*‖z-m.c‖≤‖m.c-y.c‖) : T*y.r<‖z-y.c‖:=by
  have t:=tri m.c z y.c
  rw [norm_sub_rev m.c z] at t
  linarith only [hz,t,safe m.c hm y hy,mul_le_mul_of_nonneg_right g.clear y.pos.le]

theorem inherit_old (g:Good A L T B) (safe:Safe B M S) (hm:m.c∈S)
    (h:∀y∈merge L M m,Avoid A T U y) : ∀y∈M,Avoid A T U y:=by
  intro y hy
  by_cases he:near L m y
  · intro z hz
    have t:=tri z y.c m.c
    rw [norm_sub_rev y.c m.c] at t
    have t' := h m (mem_insert_self _ _) z hz
    unfold near at he
    linarith only [t,t',he,norm_nonneg (m.c-y.c),safe m.c hm y hy,mul_le_mul_of_nonneg_right g.clear y.pos.le,
      mul_le_mul_of_nonneg_right g.merge m.pos.le]
  exact h y (mem_insert_of_mem (mem_filter.mpr ⟨hy,he⟩))

theorem cost (L:ℝ) (M:Finset Marker) (m:Marker) :
    (merge L M m).card + (M.filter (near L m)).card ≤ M.card+1:=by
  have a:=card_insert_le m (M.filter (fun y=>¬near L m y))
  have b:=card_filter_add_card_filter_not (s:=M) (near L m)
  unfold merge
  omega
theorem productive (g:Good A L T B) (safe:Safe B M S) (hm:m.c∈S)
    (amount:k<(close S m.c m.r).card) (hk:0<k) (ok:(M.filter (near L m)).card≤1) :
    ∃U:Band,k≤(S.filter U.core).card ∧ (∀y∈M,Avoid A T U y) ∧
      (∀z,U.halo A z → ‖z-m.c‖≤T*m.r):=by
  have tin:=mul_le_mul_of_nonneg_right g.merge m.pos.le
  have ts:=mul_le_mul_of_nonneg_right g.small m.pos.le
  by_cases nh:∃y∈M,small A m y
  · obtain ⟨y,hy,closey⟩:=nh
    unfold small at closey
    have yn:near L m y:=closey.trans ts
    have a:=g.one
    have ap:0<A:=by linarith
    have ht:=(safe m.c hm y hy).trans_le closey
    have ord:B*y.r≤(2*A+1)*m.r:=by linarith only [ht,m.pos]
    let U:Band:=⟨y.c,B*y.r,(2*A+1)*m.r,
      mul_pos (lt_of_lt_of_le zero_lt_one g.scale) y.pos,ord⟩
    have size:∀z,U.halo A z → 2*‖z-m.c‖≤L*m.r:=by
      intro z hz
      have t:=tri z y.c m.c
      rw [norm_sub_rev y.c m.c] at t
      have hh:‖z-y.c‖≤A*((2*A+1)*m.r):=hz.2
      linarith only [t,hh,closey,mul_le_mul_of_nonneg_right g.recenter m.pos.le]
    refine ⟨U,amount.le.trans (card_le_card ?_),?_,?_⟩
    · intro z hz
      obtain ⟨inS,bd⟩:=mem_filter.mp hz
      refine mem_filter.mpr ⟨inS,(safe z inS y hy).le,?_⟩
      change ‖z-y.c‖≤(2*A+1)*m.r
      linarith only [bd,closey,tri z m.c y.c]
    · intro w hw z hz
      by_cases e:near L m w
      · have wy:=card_le_one.mp ok w (mem_filter.mpr ⟨hw,e⟩) y (mem_filter.mpr ⟨hy,yn⟩)
        subst w
        have hl:B*y.r≤A*‖z-y.c‖:=hz.1
        apply lt_of_mul_lt_mul_left _ ap.le
        linarith only [hl,mul_lt_mul_of_pos_right g.big y.pos]
      exact away g safe hm hw ((size z hz).trans (not_le.mp e).le)
    · intro z hz
      linarith only [size z hz,tin,norm_nonneg (z-m.c)]
  push Not at nh
  let R:=(close S m.c m.r).erase m.c
  have hc:m.c∈close S m.c m.r:=mem_filter.mpr ⟨hm,by simpa only [sub_self,norm_zero] using m.pos.le⟩
  have hR:k≤R.card:=by
    unfold R
    rw [card_erase_of_mem hc]
    omega
  obtain ⟨w,hw,wmin⟩:=R.exists_min_image (fun z:ℂ=>‖z-m.c‖) (card_pos.mp (hk.trans_le hR))
  obtain ⟨ne,hit⟩:=mem_erase.mp hw
  let U:Band:=⟨m.c,‖w-m.c‖,m.r,norm_pos_iff.mpr (sub_ne_zero.mpr ne),(mem_filter.mp hit).2⟩
  refine ⟨U,hR.trans (card_le_card ?_),?_,?_⟩
  · intro z hz
    obtain ⟨inS,bd⟩:=mem_filter.mp (mem_erase.mp hz).2
    exact mem_filter.mpr ⟨inS,wmin z hz,bd⟩
  · intro y hy z hz
    have d:2*A*m.r<‖m.c-y.c‖:=not_le.mp (nh y hy)
    apply away g safe hm hy
    have hi:‖z-m.c‖≤A*m.r:=hz.2
    linarith only [d,hi]
  intro z hz
  have hi:‖z-m.c‖≤A*m.r:=hz.2
  linarith only [tin,ts,hi,norm_nonneg (z-m.c)]
end
end CapMarkers101
#print axioms CapMarkers101.setup
#print axioms CapMarkers101.away
#print axioms CapMarkers101.inherit_old
#print axioms CapMarkers101.cost
#print axioms CapMarkers101.productive
