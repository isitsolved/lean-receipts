import CapRectFrame101

/- If total gauge is not almost saturated, many marks belong
to higher-density rows. A previous potential bound on these rows
gives a uniform label-fibre bound on their whole union. -/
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

structure Params (a p t b : R) : Prop where
  pos : 0<a
  small : a≤1
  ppos : 0<p
  psmall : 5*p≤1
  near : 80*p≤a*a
  tpos : 0<t
  tsmall : t≤1
  order : 128*t=p*p
  step : 0<b
  gain : 4*b=a*(t*t)

theorem params (ha : 0<α) (hs : α≤1) : ∃ p t b, Params α p t b := by
  let p := α*α*(128:R)⁻¹
  let t := p*p*(128:R)⁻¹
  let b := α*(t*t)*(4:R)⁻¹
  have hp : 0<p := mul_pos (mul_pos ha ha) (inv_pos (by grind))
  have ht : 0<t := mul_pos (mul_pos hp hp) (inv_pos (by grind))
  have hb : 0<b := mul_pos (mul_pos ha (mul_pos ht ht)) (inv_pos (by grind))
  have hα := mul_le_mul_of_nonneg_left hs (Std.le_of_lt ha)
  have ep : 128*p=α*α := by unfold p; grind
  have et : 128*t=p*p := by unfold t; grind
  have hpt := mul_le_mul_of_nonneg_left (show p≤1 by grind) (Std.le_of_lt hp)
  exact ⟨p,t,b,ha,hs,hp,by grind,by grind,ht,by grind,et,hb,by unfold b; grind⟩

theorem Params.residual (h : Params α p t β) {T : R} (hd : α≤d)
    (hT : 2*T+t*t≤2) : (d+β)*T≤d-β := by
  have ha := h.pos
  have hb := h.step
  have hh := mul_le_mul_of_nonneg_left hT (show 0≤d+β by grind)
  have h₁ := mul_le_mul_of_nonneg_right (show α≤d+β by grind) (sq_nonneg t)
  have := h.gain
  grind

def price (R : Type) [Field R] (E : List I) (q : I → Four V) (x y : V → F) (z : F × F) :=
  vol R (row E q x y z)

def High (E : List I) (q : I → Four V) (x y : V → F)
    (G d β : R) (wC : F × F → R) (z : F × F) :=
  (d+β)*(wC z*G)≤price R E q x y z

def selected (E : List I) (q : I → Four V) (x y : V → F) (Z : List (F × F))
    (G d β : R) (wC : F × F → R) :=
  choose E (fun i => lineAt q x y i∈choose Z (High E q x y G d β wC))

theorem vol_nonneg (R : Type) [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
    [Std.LawfulOrderLT R] [OrderedRing R] (l : List I) : 0≤vol R l := by
  have h := cnt_mono (R:=R) (Nat.zero_le l.length)
  rwa [cnt_zero] at h


theorem Frame.selected_dense (hf : Frame s E q role x y Z G d wC)
    (h : Params α p t β) (hd : α≤d) (lose : ¬Full Z wC t) :
    β*G≤vol R (selected E q x y Z G d β wC) := by
  let P := High E q x y G d β wC
  let hi := choose Z P
  let lo := choose Z (fun z => ¬P z)
  have part : mass hi (price R E q x y)+mass lo (price R E q x y)=vol R E :=
    (mass_partition Z P _).trans (hf.weight R)
  have hi_eq : mass hi (price R E q x y)=vol R (selected E q x y Z G d β wC) :=
    row_vol R hi E (lineAt q x y) (hf.lineND.sublist (sub_choose _ _)) hf.pattern.family.ids
  have lo_bd := mass_le lo (f:=price R E q x y) (g:=fun z => (d+β)*(wC z*G))
    (fun z hz => by
      have hh : ¬(d+β)*(wC z*G)≤price R E q x y z := ((mem_choose _ _).mp hz).2
      grind)
  rw [mass_mul,mass_mul_right] at lo_bd
  have h₁ : 0≤mass hi wC :=
    mass_nonneg hi (fun z hz => (hf.unit ((mem_choose _ _).mp hz).1).1)
  have h₂ : mass hi wC+mass lo wC=mass Z wC := mass_partition Z P _
  have h₃ : ¬2≤2*mass Z wC+t*t := fun hh => lose ⟨h.tpos,h.tsmall,hh⟩
  have low := h.residual (T:=mass lo wC) hd (by grind)
  have h₄ := mul_le_mul_of_nonneg_right low (Std.le_of_lt hf.gauge.pos)
  have he := hf.gauge.eqn
  grind

theorem Frame.high_cell (hf : Frame s E q role x y Z G d wC)
    (root : PositiveRoots R) (h : Params α p t β) (hd : α≤d) {B : R}
    (bound : ∀ z∈Z, ∀ G' d',
      Gauge (vol R (row E q x y z)) (profile R s (row E q x y z) q) G' d' →
      d+β≤d' → vol R (row E q x y z)*d'≤S)
    (hb : S≤α*α*B)
    (hz : z∈Z) (high : High E q x y G d β wC z) (j : Role) :
    cellProfile R s E q x y z j≤B*B := by
  obtain ⟨G',d',hg,hg'⟩ := hf.child root hz
  have ha := h.pos
  have hp := h.step
  have nonneg : 0≤d+β := by grind
  have hu := mul_le_mul_of_nonneg_left hg' nonneg
  change (d+β)*(wC z*G)≤vol R (row E q x y z) at high
  have hd' : d+β≤d' := by
    apply cancel_left hg.pos
    have := hg.eqn
    grind
  have hm := bound z hz G' d' hg hd'
  have hg₁ := (hf.cells z hz).pos
  have h₁ := mul_le_mul_of_nonneg_right (show α≤d+β by grind) (Std.le_of_lt hg₁)
  have h₂ := mul_both (Std.le_of_lt (mul_pos ha hg₁)) (Std.le_of_lt ha)
    (show α*(wC z*G)≤vol R (row E q x y z) by grind) (show α≤d' by grind)
  have hl : wC z*G≤B := by apply cancel_left (mul_pos ha ha); grind
  exact Std.le_trans ((hf.cells _ hz).slot j)
    (mul_both (Std.le_of_lt hg₁) (Std.le_of_lt hg₁) hl hl)


def label (x y : V → F) (j : Role) (a : V) : F × F :=
  if j=.D then (0,y a) else (x a,y a)

def boundedFibres (s : List V) (E : List I) (q : I → Four V) (x y : V → F) (K : R) :=
  ∀ j, ∀ a∈act s E q j,
    vol R (choose (act s E q j) (fun b => label x y j b=label x y j a))≤K

theorem same_label {a b : V} (ha : through x y j z a)
    (eq : label x y j b=label x y j a) : through x y j z b := by
  by_cases hj : j=.D
  · rw [label,if_pos hj,label,if_pos hj] at eq
    rw [through,if_pos hj] at ha ⊢
    exact (Prod.mk.inj eq).2.trans ha
  rw [label,if_neg hj,label,if_neg hj] at eq
  obtain ⟨hx,hy⟩ := Prod.mk.inj eq
  rw [through,if_neg hj] at ha ⊢
  rwa [hx,hy]

theorem Frame.fibres (hf : Frame s E q role x y Z G d wC)
    (cost : ∀ z∈Z, High E q x y G d β wC z → ∀ j, cellProfile R s E q x y z j≤K) :
    boundedFibres s (selected E q x y Z G d β wC) q x y K := by
  intro j a ha
  obtain ⟨i,hi,rfl⟩ := act_slot ha
  obtain ⟨he,hz⟩ := (mem_choose _ _).mp hi
  obtain ⟨hz,hhigh⟩ := (mem_choose _ _).mp hz
  apply Std.le_trans _ (cost _ hz hhigh j)
  apply cnt_mono
  apply CapAD101.length_sub ((hf.nd.sublist (sub_choose _ _)).sublist (sub_choose _ _))
  intro b hb
  obtain ⟨hb,eq⟩ := (mem_choose _ _).mp hb
  exact (mem_choose _ _).mpr ⟨restrict_act (sub_choose _ _) _ _ _ hb,
    same_label (passes (hf.split.incident _ he) j) eq⟩

def TerminalAt (cap : R → R → R) (s : List V) (E : List I) (q : I → Four V) (x : V → F) :=
  ∀ {r : List I}, r.Sublist E → ∀ {y : V → F} {g d K b : R},
    (∀ i∈r, CapAffineSplit101.Incides x y (q i)) →
    boundedFibres s r q x y K → Gauge (vol R r) (profile R s r q) g d →
    0<K → 0<b → b≤d → vol R r≤cap b K

variable {cap : R → R → R}

omit [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem TerminalAt.restrict (h : TerminalAt cap s E q x) (sub : r.Sublist E) :
    TerminalAt cap s r q x := by
  intro u ht
  exact @h u (ht.trans sub)

theorem Frame.terminal (hf : Frame s E q role x y Z G d wC)
    (root : PositiveRoots R) (term : TerminalAt cap s E q x)
    (hp : 0<β) (hk : 0<K)
    (dense : β*G≤vol R (selected E q x y Z G d β wC))
    (fib : boundedFibres s (selected E q x y Z G d β wC) q x y K) :
    β*G≤cap β K := by
  let r := selected E q x y Z G d β wC
  have sub : r.Sublist E := sub_choose _ _
  have ne : r≠[] := by
    intro he
    have hh := mul_pos hp hf.gauge.pos
    have hm : β*G≤vol R r := dense
    rw [he,vol,List.length_nil,cnt_zero] at hm
    grind
  obtain ⟨G',d',hg⟩ := make_gauge root (hereditary hf.pattern sub) ne
  have hl := hg.toScale.mono hf.gauge.toScale (restrict_profile R hf.nd sub q)
  have hμ := mul_le_mul_of_nonneg_left hl (Std.le_of_lt hp)
  have he : β≤d' := by
    apply cancel_left hg.pos
    have hp' := hg.eqn
    have hm : β*G≤vol R r := dense
    grind
  exact Std.le_trans dense (term sub (fun _ hi => hf.split.incident _ (sub.subset hi))
    fib hg hk hp he)


def fibreCap (S α : R) := (S*(α*α)⁻¹)*(S*(α*α)⁻¹)

theorem Frame.arise (hf : Frame s E q role x y Z G d wC)
    (root : PositiveRoots R) (term : TerminalAt cap s E q x)
    (h : Params α p t β) (hd : α≤d) (lose : ¬Full Z wC t) (hs : 0<S)
    (bound : ∀ z∈Z, ∀ G' d',
      Gauge (vol R (row E q x y z)) (profile R s (row E q x y z) q) G' d' →
      d+β≤d' → vol R (row E q x y z)*d'≤S) :
    β*(vol R E*d)≤cap β (fibreCap S α) := by
  have ha := mul_pos h.pos h.pos
  have hp := mul_pos hs (inv_pos ha)
  have he : S≤α*α*(S*(α*α)⁻¹) := by
    have hne : α*α≠0 := by grind
    have heq : S=α*α*(S*(α*α)⁻¹) := by grind
    exact Std.le_of_eq heq
  exact Std.le_trans (mul_le_mul_of_nonneg_left hf.gauge.within (Std.le_of_lt h.step))
    (hf.terminal root term h.step (mul_pos hp hp) (hf.selected_dense h hd lose)
      (hf.fibres (fun _ hz high => hf.high_cell root h hd bound he hz high)))

end
end CapPacking101
#print axioms CapPacking101.Frame.selected_dense
#print axioms CapPacking101.Frame.high_cell
#print axioms CapPacking101.Frame.fibres
#print axioms CapPacking101.Frame.arise
