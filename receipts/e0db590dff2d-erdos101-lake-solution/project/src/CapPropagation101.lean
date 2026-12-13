import CapPhysical101

/-!
# Propagating a local law by dyadic segments

A radius may shrink arbitrarily fast as the distance to the physical
boundary tends to zero. Only one positive radius for each fixed smaller
square is used. No support data on its boundary are required.
-/
namespace CapPropagation101
open Lean.Grind CapChart101 CapBinary101 CapWide101 CapProjection101
  CapShift101 CapSupport101 CapSlide101 CapJet101
noncomputable section
open Classical
set_option maxHeartbeats 950000
variable {R : Type} [Field R] [LE R] [LT R]
  [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]

open CapHats101 CapSlice101 CapPhysical101 CapScalar101
variable {D I : (R → R → R) → R} {p q : R×R}
  {δ ρ β ε k j : R}

def Spot (D : (R → R → R) → R) (p : R×R) :=
  ∀ h : R, 0<h → 0<D (xy p.1 h p.2 h)

def Full (I : (R → R → R) → R) :=
  ∀ {p : R×R} {δ : R}, Inside δ p → Spot I p

def Positive (D : (R → R → R) → R) :=
  ∀ {C E : R} {f g}, Lip C f → Lip E g →
    (∀ x y, f x y≤g x y) → D f≤D g

def Covered (D I : (R → R → R) → R) (k : R) :=
  ∀ δ : R, 0<δ → ∃ ρ : R, 0<ρ ∧ ∀ p, Inside δ p → Here D I p ρ k

def Plain (D I : (R → R → R) → R) :=
  ∀ δ : R, 0<δ → ∃ ρ : R, 0<ρ ∧ ∀ p, Inside δ p → ∃ j, Here D I p ρ j

def Trigger (D I : (R → R → R) → R) :=
  ∀ δ : R, 0<δ → ∃ ρ ε : R, 0<ρ ∧ 0<ε ∧
    ∀ p q, Inside δ p → Inside δ q → p≠q → Near ε p q →
      Spot D p → Spot D q → ∃ j, Here D I p ρ j

theorem inside_smaller (h : Inside δ p) (h₁ : 0<ε) (h₂ : ε≤δ) :
    Inside ε p := by
  unfold Inside at *
  grind

theorem near_flip (h : Near ε p q) : Near ε q p := by
  unfold Near Box at *
  grind

theorem near_widen (h : Near ε p q) (h' : ε≤ρ) : Near ρ p q := by
  unfold Near Box at *
  grind

theorem common {a b : R} (h : 0<a) (h' : 0<b) : ∃ t, 0<t ∧ t≤a ∧ t≤b := by
  by_cases he : a≤b
  · exact ⟨a,h,by grind,he⟩
  · exact ⟨b,h',by grind,by grind⟩

theorem segment (ha : Accumulates R) (hε : 0<ε)
    {Q : R×R → Prop} (hp : Inside δ p) (hq : Inside δ q)
    (hlt : ∀ u v, Inside δ u → Inside δ v → Near ε v u → Q u → Q v)
    (h₀ : Q p) : Q q := by
  have step (n : Nat) : ∀ u v : R×R, Inside δ u → Inside δ v →
      Near ε ((width (v.1-u.1) n),(width (v.2-u.2) n)) (0,0) → Q u → Q v := by
    induction n with
    | zero =>
      intro u v hu hv h hq'
      apply hlt u v hu hv _ hq'
      unfold Near Box at *
      simp only [CapShift101.width] at h
      grind
    | succ n ih =>
      intro u v hu hv h hq'
      let m := ((u.1+v.1)/2,(u.2+v.2)/2)
      have h₁ := halve (u.1+v.1)
      have h₂ := halve (u.2+v.2)
      have h₃ := halve (v.1-u.1)
      have h₄ := halve (v.2-u.2)
      have hm : Inside δ m := by
        unfold Inside at *
        unfold m
        grind
      have h₅ := ih u m hu hm (by
        rw [show m.1-u.1=(v.1-u.1)/2 by unfold m;grind,
            show m.2-u.2=(v.2-u.2)/2 by unfold m;grind,width_shift,width_shift]
        exact h) hq'
      apply ih m v hm hv _ h₅
      rw [show v.1-m.1=(v.1-u.1)/2 by unfold m;grind,
          show v.2-m.2=(v.2-u.2)/2 by unfold m;grind,width_shift,width_shift]
      exact h
  obtain ⟨n,hn⟩ := shrink (s:=1) ha hε
  have wbox (x : R) (hx : Box 1 x) (j : Nat) : Box (width 1 j) (width x j) := by
    induction j with
    | zero => exact hx
    | succ j ih =>
      rw [CapShift101.width,CapShift101.width]
      have := halve (width 1 j : R)
      have := halve (width x j)
      unfold Box at *
      grind
  apply step n p q hp hq _ h₀
  have h₁ := wbox (q.1-p.1) (by unfold Inside at *;unfold Box;grind) n
  have h₂ := wbox (q.2-p.2) (by unfold Inside at *;unfold Box;grind) n
  unfold Near Box at *
  grind

theorem patch_move {f : R → R → R} (hf : Patch q ε f)
    (hn : Near β q p) (h : ε+β≤ρ) : Patch p ρ f := by
  intro x y hx
  have := hf x y hx
  unfold Near Box at *
  grind

theorem hat_here (p : R×R) (h : R) : Patch p h (xy p.1 h p.2 h) := by
  intro x y hn
  unfold xy at hn
  exact ⟨tent_mem (by grind),tent_mem (by grind)⟩

theorem same (hi : Full I) (hp : Inside δ p) (hρ : 0<ρ) (hβ : 0<β)
    (hk : Here D I p ρ k) (hj : Here D I p β j) : k=j := by
  obtain ⟨t,ht,ht₁,ht₂⟩ := common hρ hβ
  have ht' : 0≤t := by grind
  have h₁ := hk (lip_xy ht' ht' _ _) ((hat_here p t).weaken ht₁)
  have h₂ := hj (lip_xy ht' ht' _ _) ((hat_here p t).weaken ht₂)
  have h₃ := hi hp t ht
  apply Classical.byContradiction
  intro hne
  have := Field.mul_inv_cancel (by grind : I (xy p.1 t p.2 t)≠0)
  grind

theorem extend (hρ : 2*ε≤ρ) (h : Near ε q p)
    (hk : Here D I p ρ k) : Here D I q ε k :=
  fun hf hl => hk hf (patch_move hl h (by grind))

theorem tent_increase (h : ε≤ρ) (s x : R) : tent s ε x≤tent s ρ x := by
  unfold tent
  grind

theorem spot_of_law (hi : Full I) (hd : Positive D) (hp : Inside δ p)
    (hρ : 0<ρ) (hk : 0<k) (hl : Here D I p ρ k) : Spot D p := by
  intro h hh
  obtain ⟨u,hu,hu',hu''⟩ := common hρ hh
  have h₁ := lip_xy (by grind : 0≤u) (by grind : 0≤u) p.1 p.2
  have h₂ := lip_xy (by grind : 0≤h) (by grind : 0≤h) p.1 p.2
  have h₃ := hd h₁ h₂ (fun x y => mul_le
    (tent_bounds (by grind : 0≤u) p.1 x).1 (tent_bounds (by grind : 0≤u) p.2 y).1
    (tent_increase hu'' _ _) (tent_increase hu'' _ _))
  rw [hl h₁ ((hat_here p u).weaken hu')] at h₃
  have := OrderedRing.mul_pos hk (hi hp u hu)
  grind

theorem positive_here (hi : Full I) (hp : Inside δ p) (hs : Spot D p)
    (hρ : 0<ρ) (hl : Here D I p ρ k) : 0<k := by
  have h₁ := hs ρ hρ
  rw [hl (lip_xy (by grind : 0≤ρ) (by grind) _ _) (hat_here p ρ)] at h₁
  have h₂ := hi hp ρ hρ
  apply Classical.byContradiction
  intro hn
  have := OrderedRing.mul_le_mul_of_nonneg_right (by grind : k≤0)
    (by grind : 0≤I (xy p.1 ρ p.2 ρ))
  grind

theorem chain (ha : Accumulates R) (hi : Full I)
    (hp : Inside δ p) (hρ : 0<ρ) (hε : 0<ε) (h₀ : 2*ε≤ρ)
    (h₁ : Here D I p ρ k)
    (h₂ : ∀ u v, Inside δ u → Inside δ v → u≠v → Near ε v u →
      Here D I u ρ k → Here D I v ε k → ∃ j, Here D I v ρ j) :
    ∀ v, Inside δ v → Here D I v ρ k := by
  intro q hq
  refine segment ha hε (Q:=fun v => Here D I v ρ k) hp hq ?_ h₁
  intro u v hu hv hn h
  by_cases he : u=v
  · exact he ▸ h
  have h₃ : Here D I v ε k := extend h₀ hn h
  obtain ⟨j,hj⟩ := h₂ u v hu hv he hn h h₃
  rw [same hi hv hε hρ h₃ hj]
  exact hj

theorem plain (ha : Accumulates R) (hi : Full I) (h : Plain D I) :
    ∃ k, Covered D I k := by
  let c : R×R := (1/2,1/2)
  have hh := halve (1:R)
  have hc : Inside (1/2) c := by unfold c Inside;grind
  obtain ⟨β,hβ,hb⟩ := h _ hc.1
  obtain ⟨k,hk⟩ := hb c hc
  refine ⟨k,?_⟩
  intro δ hδ
  obtain ⟨t,ht,ht₁,ht₂⟩ := common hc.1 hδ
  obtain ⟨s,hs,h₁⟩ := h t ht
  obtain ⟨ρ,hρ,hρ₁,hρ₂⟩ := common hβ hs
  have he := halve ρ
  have h₂ : ∀ v, Inside t v → Here D I v ρ k := by
    refine chain ha hi (inside_smaller hc ht ht₁) hρ
      (by grind : 0<ρ/2) (by grind) (hk.weaken hρ₁) ?_
    intro u v _ hv _ _ _ _
    obtain ⟨j,hj⟩ := h₁ v hv
    exact ⟨j,hj.weaken hρ₂⟩
  exact ⟨ρ,hρ,fun v hv => h₂ v (inside_smaller hv ht ht₂)⟩

theorem from_seed (ha : Accumulates R) (hi : Full I) (hd : Positive D)
    (h : Trigger D I) (hp : Inside δ p) (hβ : 0<β) (hk : 0<k)
    (h₀ : Here D I p β k) : Covered D I k := by
  intro δ' hδ'
  obtain ⟨t,ht,ht₁,ht₂⟩ := common hp.1 hδ'
  obtain ⟨s,e,hs,he,h₁⟩ := h t ht
  obtain ⟨ρ,hρ,hρ₁,hρ₂⟩ := common hβ hs
  have h₃ := halve ρ
  obtain ⟨ε,hε,hε₁,hε₂⟩ := common he (by grind : 0<ρ/2)
  have h₂ : ∀ v, Inside t v → Here D I v ρ k := by
    refine chain ha hi (inside_smaller hp ht ht₁) hρ hε (by grind) (h₀.weaken hρ₁) ?_
    intro u v hu hv hne hn h₄ h₅
    obtain ⟨j,hj⟩ := h₁ v u hv hu (Ne.symm hne) (near_widen hn hε₁)
      (spot_of_law hi hd hv hε hk h₅) (spot_of_law hi hd hu hρ hk h₄)
    exact ⟨j,hj.weaken hρ₂⟩
  exact ⟨ρ,hρ,fun v hv => h₂ v (inside_smaller hv ht ht₂)⟩

theorem start (ha : Accumulates R) (hi : Full I) (hd : Positive D)
    (h : Trigger D I) (hp : Inside δ p) (hs : Spot D p)
    (hβ : 0<β) (h₀ : ∃ k, Here D I p β k) : ∃ k, 0<k ∧ Covered D I k := by
  obtain ⟨k,hk⟩ := h₀
  have hk' := positive_here hi hp hs hβ hk
  exact ⟨k,hk',from_seed ha hi hd h hp hβ hk' hk⟩

theorem covered_spot (hi : Full I) (hd : Positive D) (hk : 0<k)
    (h : Covered D I k) (hp : Inside δ p) : Spot D p := by
  obtain ⟨ρ,hρ,hs⟩ := h δ hp.1
  exact spot_of_law hi hd hp hρ hk (hs p hp)

end
end CapPropagation101

#print axioms CapPropagation101.plain
#print axioms CapPropagation101.start
#print axioms CapPropagation101.covered_spot
