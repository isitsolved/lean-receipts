module
public import H1Reserve_v001
public import H1Dual_v001
@[expose] public section
/- Appendix G. Adapted from Yao Xu, cadamcat/anderson-ac-lean4,
   27247591f6ccabad193e530c2babcffe4fc7fd96, Apache-2.0. See source notices. -/
open MeasureTheory Filter AndersonAC.AgentS78 AndersonAC.S78
open AndersonAC.S2 (RandomSources sourcesLaw)
open scoped ENNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

namespace IV
variable {d m : ℕ}

theorem frame_pos (F : Factors) : 0 < F.low ∧ 0 < F.high ∧ 0 < F.lo ∧ 0 < F.hi := by
  have hp := F.hp
  have hP := F.hp.trans_le F.hP
  have hl := F.hl
  have hL := F.hL
  have hU := F.hU
  unfold Factors.low Factors.high Factors.lo Factors.hi
  exact ⟨div_pos (lt_min hl (by positivity)) (by norm_num),
    hU.trans_le (le_max_left _ _),div_pos (lt_min hl (by positivity)) (by norm_num),
    mul_pos (by norm_num) (hL.trans_le (le_max_right _ _))⟩

def Reserve (F : Factors) (P : TilePlan d m) (x z : RunRecord d m) : Prop :=
  let t := stageScale P.u m m
  let h := OAI.Anderson.scaleHeight m P.u
  IsDampedEndpoint z.endpoint x.r h ∧ z.endpoint.active = x.endpoint.active ∧
  ∀ y, neutral x.endpoint.active y →
    let target := stageTarget x.endpoint x.r t h x.endpoint.active y
    (1 - F.A * t ^ (0.10 * delta)) * target ≤ Xof z.endpoint x.r h y ∧
      Xof z.endpoint x.r h y ≤ (1 + F.A * t ^ (0.10 * delta)) * target

theorem last_of_reserve {F : Factors} {P : TilePlan d m} (hm : 0 < m)
    (hu : P.u ∈ Set.Ioc (1/4:ℝ) 1) (x z : RunRecord d m)
    (hs : stageModel F P m x) (hr : z.r = x.r) (hb : Reserve F P x z)
    (he : F.A * stageScale P.u m m ^ (0.10 * delta) ≤ 1/2) : lastForm F P x z := by
  let h := OAI.Anderson.scaleHeight m P.u
  have ht := stageScale_pos' hu m m
  have hh : h = stageScale P.u m m / 2 := by
    rw [show h = _ from (finalSweep_height P.u m).symm, sweepScale_final,sweepTheta_final]
    ring
  have hθ : h / stageScale P.u m m = 1/2 := by rw [hh];field_simp
  have hp : 0 < h := by rw [hh];positivity
  have ha := F.hA
  obtain ⟨hD,hact,haff⟩ := hb
  obtain ⟨hk,hw,hv⟩ := finalSpatial (Cb := F.A) hm hu F.hp F.hl F.hL.le F.hU.le h hp
    x.endpoint z.endpoint x.r hs.1 ⟨hact,haff⟩ hD (by rw [hθ];norm_num)
    (by rw [hθ];norm_num) (by positivity) he
  refine ⟨hh,he,hact,hr,hD,hk,?_,hw,hv⟩
  intro y hy
  have ht' := haff y hy
  dsimp only [stageTarget] at ht'
  unfold h at hθ
  rw [hθ,show (1:ℝ) - 1/2 = 1/2 by norm_num] at ht'
  exact ht'

theorem stage_of_bounds {F : Factors} {P : TilePlan d m} (hu : P.u ∈ Set.Ioc (1/4:ℝ) 1)
    (k : ℕ) (x : RunRecord d m)
    (h : StageBounds d m P.n₀ k P.u F.p F.P F.l F.L F.U x.endpoint x.r)
    (hd : IsDampedEndpoint x.endpoint x.r (stageScale P.u k m)) : stageModel F P k x := by
  exact ⟨h,hd,stageDual hu x.endpoint x.r hd (active_nonempty_of_count x.endpoint h.2.2.2.2.1)
    F.hp F.hl F.hL.le F.hU h⟩
#print axioms last_of_reserve
end IV
