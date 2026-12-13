import CapBandCount101
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.Complex.Basic

namespace CapDisk101
open CapBandCount101 CapProbe101
noncomputable section
open Classical Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {m k:ℕ} {S:Finset ℂ} {x y z:ℂ} {r B:ℝ}

def close (S:Finset ℂ) (x:ℂ) (r:ℝ) := S.filter (fun y=>‖y-x‖≤r)
def strict (S:Finset ℂ) (x:ℂ) (r:ℝ) := S.filter (fun y=>‖y-x‖<r)
def Medium (B:ℝ) (k:ℕ) :=
  ∀(S:Finset ℂ) (x:ℂ) (r:ℝ) (m:ℕ), 0<r →
    (∀z∈S,(strict S z r).card≤m) → (close S x (B*r)).card≤k*m
theorem medium (B:ℝ) : ∃k:ℕ,0<k ∧ Medium B k := by
  obtain ⟨T,_,fin,cover⟩:=(isCompact_closedBall (0:ℂ) B).finite_cover_balls (by norm_num : (0:ℝ)<1/2)
  refine ⟨fin.toFinset.card+1,by omega,?_⟩
  intro S x r m hr h
  let f:=fun z:ℂ=>(z-x)/(r:ℂ)
  let P:=fun c=>S.filter (fun z=>dist (f z) c<1/2)
  have sub:close S x (B*r) ⊆ fin.toFinset.biUnion P:=by
    intro z hz
    obtain ⟨inS,bd⟩:=mem_filter.mp hz
    have hin:f z∈Metric.closedBall (0:ℂ) B:=by
      rw [Metric.mem_closedBall,dist_zero_right]
      unfold f
      rw [norm_div,Complex.norm_of_nonneg hr.le]
      exact (div_le_iff₀ hr).mpr bd
    obtain ⟨c,hc⟩:=Set.mem_iUnion.mp (cover hin)
    obtain ⟨ht,hh⟩:=Set.mem_iUnion.mp hc
    exact mem_biUnion.mpr ⟨c,fin.mem_toFinset.mpr ht,mem_filter.mpr ⟨inS,Metric.mem_ball.mp hh⟩⟩
  apply (card_le_card sub).trans
  apply union_le (Nat.le_succ _)
  intro c _
  by_cases e:(P c).Nonempty
  · obtain ⟨z,hz⟩:=e
    obtain ⟨zs,zn⟩:=mem_filter.mp hz
    apply le_trans _ (h z zs)
    apply card_le_card
    intro y hy
    obtain ⟨ys,yn⟩:=mem_filter.mp hy
    refine mem_filter.mpr ⟨ys,?_⟩
    change dist (f z) c < 1/2 at zn
    change dist (f y) c < 1/2 at yn
    have close':dist (f y) (f z)<1:=by linarith [dist_triangle_right (f y) (f z) c]
    have eq:f y-f z=(y-z)/(r:ℂ):=by unfold f;ring
    rw [dist_eq_norm_sub,eq,norm_div,Complex.norm_of_nonneg hr.le,div_lt_iff₀ hr,one_mul] at close'
    exact close'
  rw [not_nonempty_iff_eq_empty.mp e,card_empty]
  omega

theorem least (hm:0<m) (large:m<S.card) :
    ∃x∈S,∃r:ℝ,0<r ∧ m<(close S x r).card ∧ ∀z∈S,(strict S z r).card≤m:=by
  let C:=(S×ˢS).filter (fun a=>m<(close S a.1 ‖a.2-a.1‖).card)
  have nz:C.Nonempty:=by
    obtain ⟨x,hx⟩:=card_pos.mp (Nat.zero_lt_of_lt large)
    obtain ⟨y,hy,t⟩:=S.exists_max_image (fun y:ℂ=>‖y-x‖) ⟨x,hx⟩
    refine ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,large.trans_le (card_le_card ?_)⟩⟩
    exact fun z hz=>mem_filter.mpr ⟨hz,t z hz⟩
  obtain ⟨⟨x,y⟩,mem,minimal⟩:=C.exists_min_image (fun a=>‖a.2-a.1‖) nz
  obtain ⟨pair,ok⟩:=mem_filter.mp mem
  change m<(close S x ‖y-x‖).card at ok
  refine ⟨x,(mem_product.mp pair).1,‖y-x‖,?_,ok,?_⟩
  · by_contra! neg
    have one:(close S x ‖y-x‖).card≤1:=by
      apply card_le_one.mpr
      intro a ha b hb
      have ha':=norm_le_zero_iff.mp ((mem_filter.mp ha).2.trans neg)
      have hb':=norm_le_zero_iff.mp ((mem_filter.mp hb).2.trans neg)
      exact (sub_eq_zero.mp ha').trans (sub_eq_zero.mp hb').symm
    omega
  intro z hz
  by_contra! bad
  obtain ⟨a,ha,mx⟩:=(strict S z ‖y-x‖).exists_max_image (fun a:ℂ=>‖a-z‖)
    (card_pos.mp (Nat.zero_lt_of_lt bad))
  have sub:strict S z ‖y-x‖⊆close S z ‖a-z‖:=fun b hb=>
    mem_filter.mpr ⟨(mem_filter.mp hb).1,mx b hb⟩
  have less:=(mem_filter.mp ha).2
  exact not_lt.mpr (minimal (z,a) (mem_filter.mpr
    ⟨mem_product.mpr ⟨hz,(mem_filter.mp ha).1⟩,bad.trans_le (card_le_card sub)⟩)) less
end
end CapDisk101
#print axioms CapDisk101.medium
#print axioms CapDisk101.least
