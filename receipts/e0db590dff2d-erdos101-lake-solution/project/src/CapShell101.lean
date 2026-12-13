import CapTrace101

/-!
# Two separated buffered populations, without counting dyadic shells

The radius is chosen among distances between actual marks. On the far
population, at least three carrier residuals have size comparable to
the mark distance. A one-pivot argument and a fixed mesh select a rich
shell. At no point is there a bound on the number of occupied scales.
-/

namespace CapShell101
open Lean.Grind CapChart101 CapRoles101 CapRank101 CapBinary101 CapWide101
  CapAnchors101 CapProjection101 CapGaps101 CapRecords101 CapTrace101

variable {R V I : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
  {s : List V} {l : List I} {q : I → Quad V}
  {X Y : V → R} {w : I → R×R} {η k B : R}

noncomputable def mag (x : R) : R := by
  classical
  exact if 0 ≤ x then x else -x

noncomputable def dist (x y : R×R) : R := by
  classical
  exact if mag (x.1-y.1) ≤ mag (x.2-y.2) then mag (x.2-y.2) else mag (x.1-y.1)

theorem mag_le (r x : R) : mag x ≤ r ↔ Box r x := by
  unfold mag Box
  split <;> grind

theorem dist_le (r : R) (x y : R×R) : dist x y ≤ r ↔ square r x y := by
  unfold square
  rw [← mag_le,← mag_le]
  unfold dist
  split <;> grind

theorem dist_pos (x y : R×R) : 0 ≤ dist x y := by
  have h : square (dist x y) x y := (dist_le _ _ _).mp (by grind)
  unfold square Box at *
  grind

theorem dist_zero {x y : R×R} (h : dist x y ≤ 0) : x=y := by
  have := (dist_le _ _ _).mp h
  unfold square Box at *
  exact Prod.ext (by grind) (by grind)

theorem triangle (x y z : R×R) : dist x z ≤ dist x y + dist y z := by
  have h₁ := (dist_le (dist x y) x y).mp (by grind)
  have h₂ := (dist_le (dist y z) y z).mp (by grind)
  apply (dist_le _ _ _).mpr
  unfold square Box at *
  grind

theorem symm (x y : R×R) : dist x y=dist y x := by
  have h₁ := (dist_le (dist x y) x y).mp (by grind)
  have h₂ := (dist_le (dist y x) y x).mp (by grind)
  have h₃ : dist x y ≤ dist y x := by apply (dist_le _ _ _).mpr; unfold square Box at *; grind
  have h₄ : dist y x ≤ dist x y := by apply (dist_le _ _ _).mpr; unfold square Box at *; grind
  grind

omit [Field R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem cart_members {p : I×I} (h : p ∈ cart l l) : p.1 ∈ l ∧ p.2 ∈ l := by
  obtain ⟨v,hv,hh⟩ := List.mem_flatMap.mp h
  obtain ⟨u,hu,he⟩ := List.mem_map.mp hh
  cases he
  exact ⟨hu,hv⟩

noncomputable def inside (l : List I) (w : I → R×R) (x : I) (r : R) : R :=
  tally R l (fun e => dist (w e) (w x) ≤ r)

theorem inside_farthest {x : I} {r : R} (ht : 0 < inside l w x r) :
    ∃ b ∈ l, dist (w b) (w x) ≤ r ∧
      inside l w x r ≤ inside l w x (dist (w b) (w x)) := by
  let P := fun e => dist (w e) (w x) ≤ r
  have hn : ∃ e ∈ l, P e := by
    apply Classical.byContradiction
    intro h
    have hh : inside l w x r ≤ tally R l (fun _ => False) :=
      tally_le l (P := P) (fun e he hp => h ⟨e,he,hp⟩)
    unfold tally at hh
    simp only [mask_false (show ¬False from id),mass_zero] at hh
    grind
  obtain ⟨b,hb,hp,hmax⟩ := last_of_list l (fun e => dist (w e) (w x)) P hn
  exact ⟨b,hb,hp,tally_le l (fun e he hv => hmax e he hv)⟩

theorem half_radius (h : Patch s l q X Y w η) (hl : 3 ≤ l.length) :
    ∃ a ∈ l, ∃ r : R, 0 < r ∧ cnt R l.length ≤ 2*inside l w a r ∧
      ∀ x ∈ l, ∀ t : R, t < r → 2*inside l w x t < cnt R l.length := by
  let f := fun p : I×I => dist (w p.2) (w p.1)
  let P := fun p : I×I => cnt R l.length ≤ 2*inside l w p.1 (f p)
  have h₁ := cnt_mono (R := R) hl
  rw [cnt_succ,cnt_succ,cnt_succ,cnt_zero] at h₁
  have hh : ∃ p ∈ cart l l, P p := by
    obtain ⟨a,ha⟩ := List.exists_mem_of_length_pos (by omega : 0 < l.length)
    obtain ⟨b,hb,_,hmax⟩ := last_of_list l (fun e => dist (w e) (w a)) (fun _ => True)
      ⟨a,ha,True.intro⟩
    have ht : cnt R l.length ≤ inside l w a (dist (w b) (w a)) := by
      rw [← tally_all]
      exact tally_le l hmax
    exact ⟨(a,b),cart_mem ha hb,by change cnt R l.length ≤ 2*inside l w a (dist (w b) (w a)); grind⟩
  obtain ⟨p,hp,hgood,hmin⟩ := last_of_list (cart l l) (fun z => -f z) P hh
  obtain ⟨ha,hb⟩ := cart_members hp
  have hr : 0 < f p := by
    apply Classical.byContradiction
    intro hn
    let Q := fun e => dist (w e) (w p.1) ≤ f p
    have hsub : choose l Q ⊆ [p.1] := by
      intro e he
      obtain ⟨he',hf⟩ := (mem_choose l Q).mp he
      have h₃ : w e=w p.1 := dist_zero (by unfold Q at hf; grind)
      have h₄ := h.marks e he' p.1 ha h₃
      simp [h₄]
    have h₅ : (choose l Q).length ≤ 1 := (h.ids.sublist (sub_choose _ _)).length_le_of_subset hsub
    have h₆ := cnt_mono (R := R) h₅
    change cnt R l.length ≤ 2*tally R l Q at hgood
    rw [tally_cnt] at hgood
    rw [cnt_succ,cnt_zero] at h₆
    grind
  refine ⟨p.1,ha,f p,hr,hgood,?_⟩
  intro x hx t ht
  apply Classical.byContradiction
  intro hn
  obtain ⟨b,hb,h₃,h₄⟩ := inside_farthest (w := w) (by grind : 0 < inside l w x t)
  have hg : P (x,b) := by change cnt R l.length ≤ 2*inside l w x (dist (w b) (w x)); grind
  have h₅ := hmin (x,b) (cart_mem hx hb) hg
  change -dist (w b) (w x) ≤ -f p at h₅
  grind

variable {Z : List R} {h : R}

theorem inner_capture (hx : Patch s l q X Y w η) (hl : 3 ≤ l.length)
    (hz : 0 < Z.length) (hc : ∀ a, Box 1 a → ∃ u ∈ Z, Box h (a-u))
    (hsmall : 16*h ≤ 1) :
    ∃ r : R, 0 < r ∧ ∃ a b : List I, a.Sublist l ∧ b.Sublist l ∧
    cnt R l.length ≤ 2*(cnt R Z.length*cnt R Z.length)*cnt R a.length ∧
    cnt R l.length ≤ 2*cnt R b.length ∧
    ∃ x ∈ a, (∀ e ∈ a, 8*dist (w e) (w x) ≤ r) ∧ (∀ e ∈ b, r < 2*dist (w e) (w x)) := by
  obtain ⟨z,hz',r,hr,hn,hmin⟩ := half_radius hx hl
  let P := fun e => dist (w e) (w z) ≤ r
  let f := fun e => ((w e).1-(w z).1,(w e).2-(w z).2)
  have hp : ∀ e ∈ choose l P, Box r (f e).1 ∧ Box r (f e).2 :=
    fun _ he => (dist_le _ _ _).mp ((mem_choose l P).mp he).2
  obtain ⟨a,ha,hcnt,hm⟩ := mesh_capture hc hz _ f hr hp
  change cnt R l.length ≤ 2*tally R l P at hn
  rw [tally_cnt] at hn
  have h₁ : cnt R l.length ≤ 2*(cnt R Z.length*cnt R Z.length)*cnt R a.length := by grind
  have ha' : 0 < a.length := by
    by_cases hh : a.length=0
    · rw [hh,cnt_zero] at h₁
      have := cnt_pos (R := R) (by omega : 0 < l.length)
      grind
    · omega
  obtain ⟨x,hx'⟩ := List.exists_mem_of_length_pos ha'
  have hL := ha.trans (sub_choose l P)
  let Q := fun e => dist (w e) (w x) ≤ r/2
  let b := choose l (fun e => ¬Q e)
  have h₂ : r/2*2=r := Field.div_mul_cancel (by grind)
  have h₃ : 2*tally R l Q < cnt R l.length := hmin x (hL.subset hx') _ (by grind)
  have h₄ : cnt R l.length ≤ 2*cnt R b.length := by
    have ht := tally_parts (R := R) l Q
    rw [tally_cnt (P := fun e => ¬Q e)] at ht
    unfold b
    grind
  refine ⟨r,hr,a,b,hL,sub_choose _ _,h₁,h₄,x,hx',?_,?_⟩
  · intro e he
    have hh := hm e he x hx'
    have ht : dist (w e) (w x) ≤ 2*h*r := by
      apply (dist_le _ _ _).mpr
      unfold f square Box at hh
      simp only at hh
      unfold square Box
      grind
    have := OrderedRing.mul_le_mul_of_nonneg_right hsmall (by grind : 0 ≤ r)
    grind
  · intro e he
    have hh := ((mem_choose l (fun e => ¬Q e)).mp he).2
    unfold Q at hh
    grind

noncomputable def residual (X Y : V → R) (c : R×R) (v : V) :=
  mag (Y v-X v*c.1-c.2)

theorem residual_bound {z c : R×R} {v : V} (hv : Box 1 (X v)) (ht : Touch X Y z v) :
    residual X Y c v ≤ 2*dist z c := by
  have hh := (dist_le (dist z c) z c).mp (by grind)
  have hp := box_mul hv hh.1
  have hb := hh.2
  unfold residual
  rw [mag_le]
  unfold Touch at ht
  unfold Box at *
  grind

theorem residual_unique {z c : R×R} {a b : V}
    (ha : Touch X Y z a) (hb : Touch X Y z b)
    (hx : Box 1 (X a)) (hgap : ¬Box (8*η) (X a-X b))
    (hη : 0 < η) (hsmall : 4*η ≤ 1) (hd : 0 < dist z c)
    (h₁ : ¬ η*dist z c ≤ residual X Y c a)
    (h₂ : ¬ η*dist z c ≤ residual X Y c b) : False := by
  have h₃ : residual X Y c a ≤ η*dist z c := by grind
  have h₄ : residual X Y c b ≤ η*dist z c := by grind
  unfold residual at h₃ h₄
  rw [mag_le] at h₃ h₄
  unfold Touch at ha hb
  have h₅ : Box (2*η*dist z c) ((z.1-c.1)*(X a-X b)) := by
    unfold Box at *
    grind
  have ht := shrink h₅ hgap (by grind)
  have h₆ : Box (dist z c) (4*(z.1-c.1)) := by
    unfold Box at ht ⊢
    constructor <;> apply le_mul_cancel hη <;> grind
  have h₇ := box_mul hx h₆
  have h₈ := OrderedRing.mul_le_mul_of_nonneg_right hsmall (by grind : 0 ≤ dist z c)
  have h₉ : dist z c ≤ η*dist z c+dist z c/4 := by
    have h₀ : dist z c/4*4=dist z c := Field.div_mul_cancel (by grind)
    apply (dist_le _ _ _).mpr
    have := OrderedRing.mul_pos hη hd
    unfold square Box at *
    grind
  have := Field.div_mul_cancel (x := dist z c) (by grind : (4:R) ≠ 0)
  grind

theorem two_residuals (hx : Patch s l q X Y w η) (hη : 0 < η) (hsmall : 4*η ≤ 1)
    (c : R×R) {e : I} (he : e ∈ l) (hd : 0 < dist (w e) c) :
    ∃ p : V×V, (q e).Uses p.1 ∧ (q e).Uses p.2 ∧ p.1 ≠ p.2 ∧
      η*dist (w e) c ≤ residual X Y c p.1 ∧
      residual X Y c p.1 ≤ residual X Y c p.2 ∧ residual X Y c p.2 ≤ 2*dist (w e) c := by
  let P := fun v => η*dist (w e) c ≤ residual X Y c v
  have hv := (hx.sep e he).1
  have hg := (hx.sep e he).2
  have ht := hx.hits e he
  obtain ⟨a,b,_,ha,hb,_,hne,_⟩ := three (P := P) (hx.distinct e he)
    (fun a b h₁ h₂ hn => residual_unique (ht a h₁) (ht b h₂) (hv a h₁)
      (hg a b h₁ h₂ hn) hη hsmall hd)
  by_cases h : residual X Y c a ≤ residual X Y c b
  · exact ⟨(a,b),ha.1,hb.1,hne,ha.2,h,residual_bound (hv b hb.1) (ht b hb.1)⟩
  · exact ⟨(b,a),hb.1,ha.1,Ne.symm hne,hb.2,(by simp only; grind),
      residual_bound (hv a ha.1) (ht a ha.1)⟩

theorem residual_pivot (hx : Patch s l q X Y w η) (hη : 0 < η) (hsmall : 4*η ≤ 1)
    (c : R×R) (hs : 0 < s.length) (hk : 0 < k)
    (hcnt : 2*k*(cnt R s.length*cnt R s.length) ≤ cnt R l.length)
    (hd : ∀ e ∈ l, 0 < dist (w e) c) :
    ∃ z : R, 0 < z ∧ ∃ l' : List I, l'.Sublist l ∧
      k*k*(cnt R s.length*cnt R s.length) ≤ cnt R l'.length ∧
      ∀ e ∈ l', η*dist (w e) c ≤ z ∧ z ≤ 2*dist (w e) c := by
  classical
  let f := fun e (he : e ∈ l) => two_residuals hx hη hsmall c he (hd e he)
  obtain ⟨v,_⟩ := List.exists_mem_of_length_pos hs
  let p := fun e => if he : e ∈ l then Classical.choose (f e he) else (v,v)
  let A := fun e => (p e).1
  let B := fun e => (p e).2
  have hp (e : I) (he : e ∈ l) : (q e).Uses (A e) ∧ (q e).Uses (B e) ∧ A e ≠ B e ∧
      η*dist (w e) c ≤ residual X Y c (A e) ∧ residual X Y c (A e) ≤ residual X Y c (B e) ∧
      residual X Y c (B e) ≤ 2*dist (w e) c := by
    simp only [A,B,p,dif_pos he]
    exact Classical.choose_spec (f e he)
  have hu := hx.simple (fun e he => (hp e he).1) (fun e he => (hp e he).2.1)
    (fun e he => (hp e he).2.2.1)
  obtain ⟨z,_,l',hl,hc,ht⟩ := pivot hu hk hs hcnt (x := residual X Y c)
    (fun e he => (hp e he).2.2.2.2.1)
  have hh (e : I) (he : e ∈ l') :
      η*dist (w e) c ≤ residual X Y c z ∧ residual X Y c z ≤ 2*dist (w e) c := by
    have h₁ := hp e (hl.subset he)
    have h₂ := ht e he
    unfold Between at h₂
    grind
  have hn : l' ≠ [] := by
    have h₁ := cnt_pos (R := R) hs
    have := OrderedRing.mul_pos (OrderedRing.mul_pos hk hk) (OrderedRing.mul_pos h₁ h₁)
    intro he
    rw [he,List.length_nil,cnt_zero] at hc
    grind
  obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil l' hn
  have h₁ := (hh e he).1
  have h₂ := OrderedRing.mul_pos hη (hd e (hl.subset he))
  exact ⟨_,by grind,l',hl,hc,hh⟩

theorem narrow_shell (hx : Patch s l q X Y w η) (hη : 0 < η) (hsmall : 4*η ≤ 1)
    (c : R×R) (hs : 0 < s.length) (hk : 0 < k)
    (hcnt : 2*k*(cnt R s.length*cnt R s.length) ≤ cnt R l.length)
    (hd : ∀ e ∈ l, 0 < dist (w e) c)
    (hz : 0 < Z.length) (hc : ∀ a, Box 1 a → ∃ u ∈ Z, Box h (a-u))
    (hgrid : 16*h ≤ η) :
    ∃ L : List I, L.Sublist l ∧
      k*k*(cnt R s.length*cnt R s.length) ≤ cnt R Z.length*cnt R Z.length*cnt R L.length ∧
      ∃ j ∈ L, ∀ e ∈ L, dist (w j) c ≤ dist (w e) c ∧ dist (w e) c ≤ 2*dist (w j) c := by
  obtain ⟨z,hz',l',hl,hm,hh⟩ := residual_pivot hx hη hsmall c hs hk hcnt hd
  let f := fun e => (η*dist (w e) c,(0:R))
  have hp (e : I) (he : e ∈ l') : Box z (f e).1 ∧ Box z (f e).2 := by
    have := OrderedRing.mul_pos hη (hd e (hl.subset he))
    have := (hh e he).1
    unfold f Box
    simp only
    grind
  obtain ⟨L,hL,ht,hclose⟩ := mesh_capture hc hz l' f hz' hp
  have hm' := Std.IsPreorder.le_trans _ _ _ hm ht
  have hn : L ≠ [] := by
    have h₁ := cnt_pos (R := R) hs
    have := OrderedRing.mul_pos (OrderedRing.mul_pos hk hk) (OrderedRing.mul_pos h₁ h₁)
    intro he
    rw [he,List.length_nil,cnt_zero] at hm'
    grind
  obtain ⟨x,hx'⟩ := List.exists_mem_of_ne_nil L hn
  obtain ⟨j,hj,_,hmin⟩ := last_of_list L (fun e => -dist (w e) c) (fun _ => True)
    ⟨x,hx',True.intro⟩
  refine ⟨L,hL.trans hl,hm',j,hj,?_⟩
  intro e he
  have h₁ := hmin e he True.intro
  have h₂ := (hclose e he j hj).1
  unfold Box f at h₂
  simp only at h₂
  have h₃ := OrderedRing.mul_le_mul_of_nonneg_right hgrid (by grind : 0 ≤ z)
  have h₄ := OrderedRing.mul_le_mul_of_nonneg_left (hh j (hL.subset hj)).2 (by grind : 0 ≤ η)
  have h₅ := OrderedRing.mul_pos hη hz'
  exact ⟨by grind,le_mul_cancel hη (by grind)⟩

structure Populations (l : List I) (w : I → R×R) (x : I) (a b : List I) (ρ : R) : Prop where
  inner : a.Sublist l
  outer : b.Sublist l
  center : x ∈ a
  pos : 0 < ρ
  near : ∀ e ∈ a, 4*dist (w e) (w x) ≤ ρ
  far : ∀ f ∈ b, ρ ≤ dist (w f) (w x) ∧ dist (w f) (w x) ≤ 2*ρ
  gap : ∀ e ∈ a, ∀ f ∈ b, 3*ρ ≤ 4*dist (w e) (w f)

theorem shell (hx : Patch s l q X Y w η) (hη : 0 < η) (hsmall : 4*η ≤ 1)
    (hs : 0 < s.length) (hk : 0 < k) (hk' : k ≤ 1)
    (hl : 3 ≤ l.length) (hm : 4*k*(cnt R s.length*cnt R s.length) ≤ cnt R l.length)
    (hz : 0 < Z.length) (hc : ∀ a, Box 1 a → ∃ u ∈ Z, Box h (a-u))
    (hgrid : 16*h ≤ η) (hB : ∀ e ∈ l, ∀ f ∈ l, square B (w e) (w f)) :
    ∃ (x : I) (a b : List I) (ρ : R), Populations l w x a b ρ ∧ ρ ≤ B ∧
      k*k*(cnt R s.length*cnt R s.length) ≤ cnt R Z.length*cnt R Z.length*cnt R a.length ∧
      k*k*(cnt R s.length*cnt R s.length) ≤ cnt R Z.length*cnt R Z.length*cnt R b.length := by
  obtain ⟨r,hr,a,L,ha,hL,ma,mL,x,hx',hnear,hfar⟩ := inner_capture hx hl hz hc (by grind)
  have hL' : 2*k*(cnt R s.length*cnt R s.length) ≤ cnt R L.length := by grind
  have hD (e : I) (he : e ∈ L) : 0 < dist (w e) (w x) := by
    have := hfar e he
    grind
  obtain ⟨b,hb,mb,j,hj,hfar'⟩ :=
    narrow_shell (hx.sub hL) hη hsmall (w x) hs hk hL' hD hz hc hgrid
  let ρ := dist (w j) (w x)
  have hρ : 0 < ρ := hD j (hb.subset hj)
  have hρ' : r < 2*ρ := hfar j (hb.subset hj)
  have h₁ : ∀ e ∈ a, 4*dist (w e) (w x) ≤ ρ := by
    intro e he
    have := hnear e he
    grind
  have h₂ (e : I) (he : e ∈ a) (f : I) (hf : f ∈ b) :
      3*ρ ≤ 4*dist (w e) (w f) := by
    have h₃ := h₁ e he
    have h₄ : ρ ≤ dist (w f) (w x) := (hfar' f hf).1
    have h₅ := triangle (w f) (w e) (w x)
    rw [symm (w f) (w e)] at h₅
    grind
  have h₃ := (dist_le _ _ _).mpr (hB j (hL.subset (hb.subset hj)) x (ha.subset hx'))
  refine ⟨x,a,b,ρ,⟨ha,hb.trans hL,hx',hρ,h₁,hfar',h₂⟩,h₃,?_,mb⟩
  have h₄ := cnt_pos (R := R) hs
  have h₅ := OrderedRing.mul_pos h₄ h₄
  have h₆ := OrderedRing.mul_le_mul_of_nonneg_right hk'
    (by have := OrderedRing.mul_pos hk h₅; grind : 0 ≤ k*(cnt R s.length*cnt R s.length))
  have := OrderedRing.mul_pos hk h₅
  grind

theorem patch_count (hx : Patch s l q X Y w η) :
    cnt R l.length ≤ cnt R s.length * cnt R s.length := by
  have h := hx.simple (A := fun e => (q e).a) (B := fun e => (q e).b)
    (fun _ _ => .inl rfl) (fun _ _ => .inr (.inl rfl)) (fun e he => (hx.distinct e he).1)
  rw [← tally_all]
  exact h.charge (fun _ _ => ⟨fun _ => True,by rw [tally_all]; grind,fun _ _ _ _ => True.intro⟩)

theorem guard {F ρ : R} (g : Wall R) {u c : R×R} (hF : 0 < F) (hr : 0 < ρ)
    (hb : ρ ≤ B) (hm : 16*F*B ≤ g.depth c) (hu : square (F*ρ) u c) :
    0 < g.depth u := by
  have h₁ := box_mul g.ha hu.1
  have h₂ := box_mul g.hb hu.2
  have h₃ := OrderedRing.mul_le_mul_of_nonneg_left hb (by grind : 0 ≤ F)
  have h₄ := OrderedRing.mul_pos hF hr
  unfold Wall.depth at hm ⊢
  unfold Box at h₁ h₂
  grind

structure Buffered (l : List I) (w : I → R×R) (F δ : R) (C : R×R → Prop)
    (x : I) (a b : List I) (ρ : R) : Prop extends Populations l w x a b ρ where
  massA : δ*cnt R l.length ≤ cnt R a.length
  massB : δ*cnt R l.length ≤ cnt R b.length
  safe : ∀ u, square (F*ρ) u (w x) → C u

theorem choose_rate {p z : R} (hp : 0 < p) (hp' : p ≤ 1) (hz : 1 ≤ z) :
    ∃ d : R, 0 < d ∧ d ≤ 1 ∧ z*z*d=p := by
  let d := p/(z*z)
  have hh : 1 ≤ z*z := by
    have := mul_le (by grind : (0:R) ≤ 1) (by grind : (0:R) ≤ 1) hz hz
    grind
  have he : d*(z*z)=p := Field.div_mul_cancel (by grind)
  have hd : 0 < d := by
    apply Classical.byContradiction
    intro hn
    have := OrderedRing.mul_le_mul_of_nonneg_right (by grind : d ≤ 0) (by grind : 0 ≤ z*z)
    grind
  have := OrderedRing.mul_le_mul_of_nonneg_right hh (by grind : 0 ≤ d)
  exact ⟨d,hd,by grind,by grind⟩

theorem unit_square {d : R} (hd : 0 < d) (hd' : d ≤ 1) :
    d*d ≤ 1 := by
  have := OrderedRing.mul_le_mul_of_nonneg_left hd' (by grind : 0 ≤ d)
  grind

theorem cells_rate (hk : 0 < k) (hk' : k ≤ 1) (hz : 0 < Z.length) :
    ∃ d : R, 0 < d ∧ d ≤ 1 ∧ cnt R Z.length*cnt R Z.length*(4*d)=k*k*k := by
  have hh := cnt_mono (R := R) (by omega : 1 ≤ Z.length)
  rw [cnt_succ,cnt_zero] at hh
  have hp := OrderedRing.mul_pos (OrderedRing.mul_pos hk hk) hk
  have hp' := OrderedRing.mul_le_mul_of_nonneg_right (unit_square hk hk') (by grind : 0 ≤ k)
  obtain ⟨p,hp₁,hp₂,he⟩ := choose_rate hp (by grind) (by grind : 1 ≤ cnt R Z.length)
  have hq : p/4*4=p := Field.div_mul_cancel (by grind)
  exact ⟨p/4,by grind,by grind,by grind⟩

theorem buffered_cell {F d δ h' : R} {U : List R} {walls : List (Wall R)}
    (hη : 0 < η) (hsmall : 4*η ≤ 1) (hF : 0 < F) (hh : 1024*F*h=η*η*η)
    (hZ : 0 < Z.length) (hc : ∀ a, Box 1 a → ∃ u ∈ Z, Box h (a-u))
    (hU : 0 < U.length) (hc' : ∀ a, Box 1 a → ∃ u ∈ U, Box h' (a-u))
    (hgrid : 16*h' ≤ η) (hk : 0 < k)
    (hd : 0 < d) (hd' : d ≤ 1) (h₃ : cnt R Z.length*cnt R Z.length*(4*d)=k*k*k)
    (h₄ : cnt R U.length*cnt R U.length*δ=d*d)
    (hx : Patch s l q X Y w η)
    (hm : 32*k*(cnt R s.length*cnt R s.length) ≤ cnt R l.length)
    (hsize : 3 ≤ 4*d*cnt R l.length)
    (h₁ : 0 < walls.length) (h₂ : walls.length ≤ 4)
    (hpos : ∀ e ∈ l, ∀ g ∈ walls, 0 < g.depth (w e)) :
    ∃ x a b ρ, Buffered l w F δ (fun u => ∀ g ∈ walls, 0 < g.depth u) x a b ρ := by
  have hs' := patch_count hx
  have h₅ := OrderedRing.mul_le_mul_of_nonneg_left hs' (by grind : 0 ≤ 4*d)
  have hs : 0 < s.length := by
    by_cases h : s.length = 0
    · rw [h,cnt_zero] at h₅
      grind
    · omega
  obtain ⟨B,_,L,hL,hcnt,hB,hmargin⟩ :=
    cell_patch hη (by grind) hF hh hZ hc hx hk hs hm h₁ h₂ hpos
  have ht : 4*d*(cnt R s.length*cnt R s.length) ≤ cnt R L.length := by
    apply le_mul_cancel (OrderedRing.mul_pos (cnt_pos hZ) (cnt_pos hZ))
    rw [← Lean.Grind.Semiring.mul_assoc, h₃]
    exact hcnt
  have hlen : 3 ≤ L.length := by
    by_cases hh' : L.length ≤ 2
    · have := cnt_mono (R := R) hh'
      rw [cnt_succ,cnt_succ,cnt_zero] at this
      grind
    · omega
  obtain ⟨x,a,b,ρ,hab,hr,ma,mb⟩ :=
    shell (hx.sub hL) hη hsmall hs hd hd' hlen ht hU hc' hgrid hB
  have rate (t : R) (h : d*d*(cnt R s.length*cnt R s.length) ≤ cnt R U.length*cnt R U.length*t) :
      δ*cnt R l.length ≤ t := by
    apply le_mul_cancel (OrderedRing.mul_pos (cnt_pos hU) (cnt_pos hU))
    rw [← Lean.Grind.Semiring.mul_assoc,h₄]
    exact Std.IsPreorder.le_trans _ _ _
      (OrderedRing.mul_le_mul_of_nonneg_left hs' (by have := OrderedRing.mul_pos hd hd; grind)) h
  refine ⟨x,a,b,ρ,⟨⟨hab.inner.trans hL,hab.outer.trans hL,hab.center,hab.pos,hab.near,hab.far,hab.gap⟩,
    rate _ ma,rate _ mb,?_⟩⟩
  intro u hu g hg
  exact guard g hF hab.pos hr (hmargin x (hab.inner.subset hab.center) g hg) hu

/-- Fixed rates and size threshold, simultaneously for all finite cells,
all open supports and all realisations sharing the same chart gap. -/
theorem uniform_cell {F : R} (ha : Accumulates R)
    (hη : 0 < η) (hsmall : 4*η ≤ 1) (hF : 0 < F)
    (hk : 0 < k) (hk' : k ≤ 1) :
    ∃ (δ : R) (m : Nat), 0 < δ ∧ δ ≤ 1 ∧ 0 < m ∧
      ∀ {V I : Type} {s : List V} {l : List I} {q : I → Quad V} {X Y : V → R}
        {w : I → R×R} {walls : List (Wall R)}, Patch s l q X Y w η →
        32*k*(cnt R s.length*cnt R s.length) ≤ cnt R l.length → m ≤ l.length →
        0 < walls.length → walls.length ≤ 4 →
        (∀ e ∈ l, ∀ g ∈ walls, 0 < g.depth (w e)) →
        ∃ x a b ρ, Buffered l w F δ (fun u => ∀ g ∈ walls, 0 < g.depth u) x a b ρ := by
  obtain ⟨h,Z,hh,hZ,hc⟩ := small_grid ha hF hη
  obtain ⟨d,hd,hd',h₃⟩ := cells_rate hk hk' hZ
  have hq : η/16*16=η := Field.div_mul_cancel (by grind)
  obtain ⟨U,hU,hc'⟩ := grid_cover ha (by grind : 0 < η/16)
  have h₁ := cnt_mono (R := R) (by omega : 1 ≤ U.length)
  rw [cnt_succ,cnt_zero] at h₁
  obtain ⟨δ,hδ,hδ',h₄⟩ :=
    choose_rate (OrderedRing.mul_pos hd hd) (unit_square hd hd') (by grind : 1 ≤ cnt R U.length)
  obtain ⟨n,hn⟩ := ha _ hd
  rw [← mul_cnt] at hn
  refine ⟨δ,n+1,hδ,hδ',by omega,?_⟩
  intro V I s l q X Y w walls hx hm hsize
  have h₂ := cnt_mono (R := R) (by omega : n ≤ l.length)
  have h₅ := OrderedRing.mul_le_mul_of_nonneg_left h₂ (by grind : 0 ≤ d)
  exact buffered_cell hη hsmall hF hh hZ hc hU hc' (by grind) hk hd hd' h₃ h₄ hx hm (by grind)

end CapShell101

#print axioms CapShell101.dist_le
#print axioms CapShell101.triangle
#print axioms CapShell101.half_radius
#print axioms CapShell101.inner_capture
#print axioms CapShell101.residual_unique
#print axioms CapShell101.two_residuals
#print axioms CapShell101.residual_pivot
#print axioms CapShell101.narrow_shell
#print axioms CapShell101.shell
#print axioms CapShell101.guard
#print axioms CapShell101.buffered_cell
#print axioms CapShell101.uniform_cell
