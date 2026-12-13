import CapRectHigh101

/- Terminating density descent for 3+1. The outer argument
counts possible fixed density increments; the inner one decreases
the actual number of marked records. The terminal incidence cap
is an explicit assumption, not an axiom or an asserted theorem. -/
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

open CapChart101 (Role)
open CapBall101 (Four Family)
open CapBinary101 (choose sub_choose mem_choose)
open CapAffineProject101 (Pattern)
variable {s : List V} {E r : List I} {q : I → Four V} {j k : Role}
  {role : V → Role} {x y : V → F} {e : I}

variable {m n α β d d' G G' : R} {X Y : Role → R}

open CapProjectionIX101 (mul_both cancel_left)
open CapSector101 (Plane Rect hereditary)
open CapBinary101 (mass_partition)
variable {Z : List (F × F)} {z : F × F} {wC : F × F → R}

variable {S K : R}

open CapLabels101 (slack)
open CapWide101 (Accumulates mul_cnt)
variable {cap : R → R → R} {π : Plane F R} {c : R × R}


def stage (α β : R) (cap : R → R → R) : Nat → R
  | 0 => 1
  | n+1 =>
    let u := cap β (fibreCap (stage α β cap n) α)*β⁻¹
    α⁻¹+1+u*u

theorem stage_pos (ha : 0<α) (β : R) (cap : R → R → R) (n : Nat) :
    0<stage α β cap n := by
  cases n with
  | zero => rw [stage]; grind
  | succ n =>
    rw [stage]
    have := inv_pos ha
    have := sq_nonneg (cap β (fibreCap (stage α β cap n) α)*β⁻¹)
    grind

theorem stage_low (h : Gauge m X G d) (ha : 0<α) (hd : α≤d) (tiny : m*d*d≤1)
    (β : R) (cap : R → R → R) (n : Nat) : m*d≤stage α β cap (n+1) := by
  have hm := mul_le_mul_of_nonneg_left hd (Std.le_of_lt (mul_pos h.live h.dense))
  have hb : m*d≤α⁻¹ := by
    apply cancel_left ha
    rw [show α*α⁻¹=1 by grind]
    grind
  rw [stage]
  have := sq_nonneg (cap β (fibreCap (stage α β cap n) α)*β⁻¹)
  grind

theorem stage_high (ha : 0<α) (hb : 0<β) (n : Nat)
    (hm : β*m≤cap β (fibreCap (stage α β cap n) α)) :
    m≤stage α β cap (n+1) := by
  let u := cap β (fibreCap (stage α β cap n) α)*β⁻¹
  have h : m≤u := by
    apply cancel_left hb
    rw [show β*u=cap β (fibreCap (stage α β cap n) α) by unfold u; grind]
    exact hm
  have hs := sq_nonneg (u-1)
  have ht := sq_nonneg u
  have hp := inv_pos ha
  change m≤α⁻¹+1+u*u
  grind

omit [LE R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem rect_sub {l : List I} (h : Rect π c E q x) (hl : l.Sublist E) : Rect π c l q x :=
  fun i hi j hj => h i (hl.subset hi) j (hl.subset hj)

theorem Gauge.nonempty (h : Gauge (vol R E) X G d) : E≠[] := by
  intro he
  have hp := h.live
  rw [he,vol,List.length_nil,cnt_zero] at hp
  grind


theorem stages (root : PositiveRoots R) (hs : s.Nodup) (h : Params α p t β)
    (n : Nat) (pat : Pattern s E q role x) (rect : Rect π c E q x)
    (term : TerminalAt cap s E q x) (hg : Gauge (vol R E) (profile R s E q) G d)
    (hd : α≤d) (left : 1<d+slack β n) : vol R E*d≤stage α β cap n := by
  induction n generalizing E G d with
  | zero =>
    rw [slack] at left
    have := hg.unit
    grind
  | succ n ih =>
    rw [slack] at left
    suffices ∀ N : Nat, E.length≤N → vol R E*d≤stage α β cap (n+1) from
      this E.length (Nat.le_refl _)
    intro N
    induction N generalizing E G d with
    | zero =>
      intro hz
      exact False.elim (hg.nonempty (List.eq_nil_of_length_eq_zero (by omega)))
    | succ N down =>
      intro hN
      by_cases tiny : vol R E*d*d≤1
      · exact stage_low hg h.pos hd tiny β cap n
      obtain ⟨y,Z,sd⟩ := choose_slice hs pat hg.nonempty hg (by grind)
      obtain ⟨wC,hf⟩ := make_frame root sd hg
      by_cases full : Full Z wC t
      · have hsmall := Std.le_trans h.near
          (mul_both (Std.le_of_lt h.pos) (Std.le_of_lt h.pos) hd hd)
        obtain ⟨z,_,g',d',h',hd',hw⟩ := hf.step_down root rect full h.ppos h.psmall h.order hsmall
        have sub : (row E q x y z).Sublist E := sub_choose _ _
        have hl := sd.row_strict z
        exact Std.le_trans hw (down (hereditary pat sub) (rect_sub rect sub)
          (term.restrict sub) h' (Std.le_trans hd hd') (by grind) (by omega))
      apply stage_high h.pos h.step n
      apply hf.arise root term h hd full (stage_pos h.pos β cap n)
      intro z _ g' d' h' gain
      have sub : (row E q x y z).Sublist E := sub_choose _ _
      have hp := h.step
      exact ih (hereditary pat sub) (rect_sub rect sub)
        (term.restrict sub) h' (by grind) (by grind)

theorem rectangle_potential (root : PositiveRoots R) (acc : Accumulates R)
    (cap : R → R → R) (ha : 0<α) (hu : α≤1) :
    ∃ S : R, 0<S ∧ ∀ {F V I : Type} [Field F] {s : List V} {E : List I} {q : I → Four V}
      {role : V → Role} {x : V → F} {π : Plane F R} {c : R × R} {G d : R},
      s.Nodup → Pattern s E q role x → Rect π c E q x → TerminalAt cap s E q x →
      Gauge (vol R E) (profile R s E q) G d → α≤d → vol R E*d≤S := by
  obtain ⟨p,t,b,h⟩ := params ha hu
  obtain ⟨n,hn⟩ := acc b h.step
  refine ⟨stage α b cap n,stage_pos ha _ _ _,?_⟩
  intro F V I inst s E q role x π c G d hs pat rect term hg hd
  exact stages root hs h n pat rect term hg hd (by grind)


theorem volume_large (acc : Accumulates R) {C : R} (hc : 0<C) :
    ∃ N : Nat, 0<N ∧ ∀ n, N≤n → C<cnt R n*cnt R n := by
  obtain ⟨k,hk⟩ := acc C⁻¹ (inv_pos hc)
  rw [←mul_cnt] at hk
  have he := mul_le_mul_of_nonneg_left hk (Std.le_of_lt hc)
  have hm : C*(C⁻¹*cnt R k)=cnt R k := by grind
  rw [hm] at he
  refine ⟨k+1,by omega,?_⟩
  intro n hn
  have h1 := cnt_mono (R:=R) hn
  rw [cnt_succ] at h1
  have h2 := cnt_mono (R:=R) (show 1≤n by omega)
  rw [cnt_succ,cnt_zero] at h2
  have h3 := mul_le_mul_of_nonneg_left (show 1≤cnt R n by grind)
    (show 0≤cnt R n by grind)
  grind

theorem scale_upper (hs : 0<s.length) (h : Gauge (vol R E) (profile R s E q) G d) :
    G≤vol R s*vol R s := by
  have hm := h.toScale.mono (Y:=fun _ => vol R s)
    (G':=vol R s*vol R s)
    ⟨fun _ => unit_vol hs,mul_pos (vol_pos hs) (vol_pos hs),by unfold prod4; grind⟩
    (fun _ => cnt_mono (sub_choose _ _).length_le)
  exact hm

theorem inverse_unit (h : 1≤α) : α⁻¹≤1 := by
  have hp : 0<α := by grind
  apply cancel_left hp
  rw [show α*α⁻¹=1 by grind]
  grind

theorem dense_contra (h : Gauge m X G d) (ha : 0<α) (lg : S*(α*α)<n)
    (hG : G≤n) (hn : n≤α*m) (bound : α⁻¹≤d → m*d≤S) : False := by
  have hm : α⁻¹≤d := by
    apply cancel_left h.pos
    apply cancel_left ha
    have hh : α*(G*α⁻¹)=G := by grind
    have he : G*d=m := by have := h.eqn; grind
    rw [hh,he]
    exact Std.le_trans hG hn
  have h₁ := mul_le_mul_of_nonneg_left hm (Std.le_of_lt h.live)
  have h₂ := mul_le_mul_of_nonneg_right (Std.le_trans h₁ (bound hm))
    (Std.le_of_lt (mul_pos ha ha))
  have he : m*α⁻¹*(α*α)=α*m := by grind
  rw [he] at h₂
  grind

theorem rectangle_small (root : PositiveRoots R) (acc : Accumulates R)
    (cap : R → R → R) {B : Nat} (hb : 0<B) :
    ∃ N : Nat, 0<N ∧ ∀ {F V I : Type} [Field F] {s : List V} {E : List I} {q : I → Four V}
      {role : V → Role} {x : V → F} {π : Plane F R} {c : R × R},
      s.Nodup → N≤s.length → Pattern s E q role x → Rect π c E q x →
      TerminalAt cap s E q x → B*E.length<s.length^2 := by
  have hb' := cnt_pos (R:=R) hb
  have hu := cnt_mono (R:=R) (show 1≤B from hb)
  rw [cnt_succ,cnt_zero] at hu
  obtain ⟨S,hS,cost⟩ := rectangle_potential root acc cap (inv_pos hb') (inverse_unit (by grind))
  obtain ⟨N,hN,large⟩ := volume_large acc (mul_pos hS (mul_pos hb' hb'))
  refine ⟨N,hN,?_⟩
  intro F V I inst s E q role x π c hs hn pat rect term
  have hsn : 0<s.length := by omega
  by_cases he : E=[]
  · rw [he,List.length_nil,Nat.mul_zero]
    exact Nat.pow_pos hsn
  obtain ⟨G,d,hg⟩ := make_gauge root pat he
  apply Nat.lt_of_not_ge
  intro h
  have hc := cnt_mono (R:=R) h
  rw [Nat.pow_two,cnt_mul,cnt_mul] at hc
  exact dense_contra hg hb' (large _ hn) (scale_upper hsn hg) hc (cost hs pat rect term hg)


theorem pattern_small (root : PositiveRoots R) (acc : Accumulates R)
    (cap : R → R → R) {B : Nat} (hb : 0<B) :
    ∃ N : Nat, 0<N ∧ ∀ {F V I : Type} [Field F] {s : List V} {E : List I} {q : I → Four V}
      {role : V → Role} {x : V → F}, Plane F R →
      s.Nodup → N≤s.length → Pattern s E q role x →
      TerminalAt cap s E q x → B*E.length<s.length^2 := by
  have hb' : 0<B^4*(16^4*8) := Nat.mul_pos (Nat.pow_pos hb) (by decide)
  obtain ⟨N,hN,bd⟩ := rectangle_small root acc cap hb'
  refine ⟨N,hN,?_⟩
  intro F V I inst s E q role x π hs hn pat term
  have hsn : 0<s.length := by omega
  obtain ⟨c,r,sub,hsz,hp,rect⟩ := CapSector101.rectangle π pat hs hsn
  have h := bd hs hn hp rect (term.restrict sub)
  have hm := Nat.mul_lt_mul_of_pos_right h (Nat.pow_pos hsn : 0<s.length^6)
  have hl := Nat.mul_le_mul_left (B^4) hsz
  apply Nat.lt_of_not_ge
  intro high
  have hh := Nat.pow_le_pow_left high 4
  rw [Nat.mul_pow] at hh
  grind

end
end CapPacking101
#print axioms CapPacking101.stages
#print axioms CapPacking101.rectangle_potential
#print axioms CapPacking101.rectangle_small
#print axioms CapPacking101.pattern_small
