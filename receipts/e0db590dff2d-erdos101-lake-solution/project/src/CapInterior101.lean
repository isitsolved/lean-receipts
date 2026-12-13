import CapShell101

/-!
# Actual disjoint chambers with at most four normalized supports

These are statements at arbitrary physical points, not only at the
designated marks. The sweep shear is pulled back before any square is
chosen. There is no regularity requirement at a possible overlap point.
-/
namespace CapInterior101
open Lean.Grind CapChart101 CapRoles101 CapChamber101 CapFence101 CapRank101
  CapAnchors101 CapProjection101 CapGaps101 CapRecords101 CapTrace101 CapShell101

variable {R V M : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

theorem rescale {x y : R} (hy : 0 < y) (hx : Box y x) :
    Box 1 (x/y) ∧ ((x=y ∨ x= -y) → 1 ≤ (x/y)*(x/y)) := by
  have he : x/y*y=x := Field.div_mul_cancel (by grind)
  have hb : Box 1 (x/y) := by
    unfold Box at *
    constructor <;> apply CapBinary101.le_mul_cancel hy <;> grind
  refine ⟨hb,?_⟩
  intro hh
  rcases hh with h | h
  · have h₁ : 1 ≤ x/y := CapBinary101.le_mul_cancel hy (by grind)
    unfold Box at hb
    rw [show x/y=1 by grind]
    grind
  · have h₁ : x/y ≤ -1 := CapBinary101.le_mul_cancel hy (by grind)
    unfold Box at hb
    rw [show x/y= -1 by grind]
    grind

theorem normalize_wall (a b c : R) (hn : a ≠ 0 ∨ b ≠ 0) :
    ∃ g : Wall R, ∀ z : R×R, 0 < g.depth z ↔ 0 < a*z.1+b*z.2+c := by
  let r := dist (a,b) (0,0)
  have hr : 0 < r := by
    apply Classical.byContradiction
    intro ht
    have he := dist_zero (by grind : dist (a,b) (0,0) ≤ 0)
    grind
  have h₀ : square r (a,b) (0,0) := (dist_le _ _ _).mp (by unfold r; grind)
  have ha := rescale hr (x := a) (by unfold square Box at *; simp only at h₀; grind)
  have hb := rescale hr (x := b) (by unfold square Box at *; simp only at h₀; grind)
  have hor : (a=r ∨ a= -r) ∨ (b=r ∨ b= -r) := by
    unfold r dist mag
    simp only
    grind
  have hnorm : 1 ≤ a/r*(a/r) + b/r*(b/r) := by
    have h₁ := sq_nonneg (a/r)
    have h₂ := sq_nonneg (b/r)
    rcases hor with h | h
    · have := ha.2 h
      grind
    · have := hb.2 h
      grind
  let g : Wall R := ⟨a/r,b/r,c/r,ha.1,hb.1,hnorm⟩
  refine ⟨g,?_⟩
  intro z
  have hn' : r ≠ 0 := by grind
  have he : r*g.depth z=a*z.1+b*z.2+c := by
    have h₁ := Field.div_mul_cancel (x := a) hn'
    have h₂ := Field.div_mul_cancel (x := b) hn'
    have h₃ := Field.div_mul_cancel (x := c) hn'
    unfold Wall.depth g
    grind
  constructor
  · intro h
    rw [← he]
    exact OrderedRing.mul_pos hr h
  · intro h
    apply Classical.byContradiction
    intro ht
    have := OrderedRing.mul_le_mul_of_nonneg_left (by grind : g.depth z ≤ 0) (by grind : 0 ≤ r)
    grind

theorem scalar_walls {s : List V} {G : V → Line R} {u : R}
    (h : ∀ i ∈ s, 0 < ev (G i) u) (t : R) :
    ∃ p : List (Wall R), p.length ≤ s.length ∧ ∀ z : R×R,
      (∀ g ∈ p, 0 < g.depth z) ↔ ∀ i ∈ s, 0 < ev (G i) (shift t z).1 := by
  induction s with
  | nil => exact ⟨[],by simp,by simp⟩
  | cons i s ih =>
    obtain ⟨hi,hs⟩ := List.forall_mem_cons.mp h
    obtain ⟨p,hp,he⟩ := ih hs
    by_cases hz : (G i).a=0
    · refine ⟨p,by simp; omega,?_⟩
      intro z
      rw [he,List.forall_mem_cons]
      have h₀ : 0 < ev (G i) (shift t z).1 := by unfold ev at hi ⊢; rw [hz] at hi ⊢; grind
      exact ⟨fun hh => ⟨h₀,hh⟩,fun hh => hh.2⟩
    · obtain ⟨g,hg⟩ := normalize_wall (G i).a ((G i).a*t) (G i).b (.inl hz)
      refine ⟨g::p,by simp; omega,?_⟩
      intro z
      rw [List.forall_mem_cons,List.forall_mem_cons,hg,he]
      have h₁ : (G i).a*z.1+(G i).a*t*z.2+(G i).b=ev (G i) (shift t z).1 := by
        unfold ev shift
        grind
      rw [h₁]

variable {L s : List V} {F : V → Line R} {r t : R} {z z' v : R×R} {a b : Line R}

theorem chamber_walls (hreg : Regular L F r z) (hs : s ⊆ L)
    (hz : chamber F r z s z) (t : R) :
    ∃ p : List (Wall R), 0 < p.length ∧ p.length ≤ 4 ∧ ∀ u : R×R,
      (∀ g ∈ p, 0 < g.depth u) ↔ chamber F r z s (shift t u) := by
  obtain ⟨a,b,hn,_,_,hpos⟩ := hz
  let G := fun i => wall a b z.1 (F i)
  obtain ⟨B,hb,hsub,hall⟩ := two_walls s G z.1 hpos
  obtain ⟨p,hp,he⟩ := scalar_walls (s := B) (G := G) (u := z.1)
    (fun i hi => hpos i (hsub hi)) t
  obtain ⟨g,hg⟩ := normalize_wall (-a.a) (1-a.a*t) (-a.b) (by grind)
  obtain ⟨f,hf⟩ := normalize_wall b.a (b.a*t-1) b.b (by grind)
  refine ⟨g::f::p,by simp,by simp; omega,?_⟩
  intro u
  rw [List.forall_mem_cons,List.forall_mem_cons,hg,hf,he,hn.chamber_eq hreg hs]
  have hlo : 0 < -a.a*u.1+(1-a.a*t)*u.2+ -a.b ↔ ev a (shift t u).1 < (shift t u).2 := by
    unfold ev shift
    grind
  have hhi : 0 < b.a*u.1+(b.a*t-1)*u.2+b.b ↔ (shift t u).2 < ev b (shift t u).1 := by
    unfold ev shift
    grind
  rw [hlo,hhi]
  exact ⟨fun h => ⟨h.1,h.2.1,hall _ h.2.2⟩,fun h => ⟨h.1,h.2.1,fun i hi => h.2.2 i (hsub hi)⟩⟩

theorem compare_lower {a' : Line R} (hreg : Regular L F r z) (hs : s ⊆ L)
    (hi : Inside F s a b z.1 v) (ha' : Available F s (-r) a')
    (hlo : ev a' v.1 < v.2) :
    a'=flat (-r) ∨ a=a' ∨ (a ≠ flat (-r) ∧ ev a' v.1 < ev a v.1) := by
  rcases ha' with hh | ⟨i,hi',rfl⟩
  · exact .inl hh
  have h₁ := hi.2.1
  have h₂ := hi.2.2 i hi'
  unfold wall at h₂
  split at h₂
  · grind
  · split at h₂
    · rw [ev_minus] at h₂
      refine .inr (.inr ⟨?_,by grind⟩)
      intro he
      have h₃ := (hreg.bounds i (hs hi')).1
      have h₄ : ev a z.1= -r := by rw [he,ev_flat]
      grind
    · rw [ev_minus] at h₂
      grind

theorem compare_upper {b' : Line R} (hreg : Regular L F r z) (hs : s ⊆ L)
    (hn : Near F r z s a b)
    (hi : Inside F s a b z.1 v) (hb' : Available F s r b')
    (hhi : v.2 < ev b' v.1) :
    b'=flat r ∨ b=b' ∨ (b ≠ flat r ∧ ev b v.1 < ev b' v.1) := by
  rcases hb' with hh | ⟨i,hi',rfl⟩
  · exact .inl hh
  have h₁ := hi.1
  have h₂ := hi.2.2 i hi'
  unfold wall at h₂
  split at h₂
  · grind
  · split at h₂
    · rw [ev_minus] at h₂
      grind
    · rw [ev_minus] at h₂
      refine .inr (.inr ⟨?_,by grind⟩)
      intro he
      have h₃ := (hreg.bounds i (hs hi')).2
      have h₄ : ev b z.1=r := by rw [he,ev_flat]
      have h₅ := hn.gap i hi'
      grind

theorem at_overlap (hi : Inside F s a b z.1 v) :
    Inside F s a b z.1 = Inside F s a b v.1 := by
  have he (i : V) (h : i ∈ s) : wall a b z.1 (F i)=wall a b v.1 (F i) := by
    have h₁ := hi.1
    have h₂ := hi.2.1
    have h₃ := hi.2.2 i h
    unfold wall at h₃ ⊢
    split at h₃
    · grind
    · split at h₃ <;> rw [ev_minus] at h₃ <;> grind
  funext w
  apply propext
  constructor
  · rintro ⟨hl,hu,h⟩
    exact ⟨hl,hu,fun i hi => by rw [← he i hi]; exact h i hi⟩
  · rintro ⟨hl,hu,h⟩
    exact ⟨hl,hu,fun i hi => by rw [he i hi]; exact h i hi⟩

theorem overlap (hreg : Regular L F r z) (hreg' : Regular L F r z') (hs : s ⊆ L)
    (h : chamber F r z s v) (h' : chamber F r z' s v) :
    chamber F r z s = chamber F r z' s := by
  obtain ⟨a,b,hn,hi⟩ := h
  obtain ⟨a',b',hn',hi'⟩ := h'
  have ha : a=a' := by
    have h₁ := compare_lower hreg hs hi hn'.lower hi'.1
    have h₂ := compare_lower hreg' hs hi' hn.lower hi.1
    grind
  have hb : b=b' := by
    have h₁ := compare_upper hreg hs hn hi hn'.upper hi'.2.1
    have h₂ := compare_upper hreg' hs hn' hi' hn.upper hi.2.1
    grind
  rw [hn.chamber_eq hreg hs,hn'.chamber_eq hreg' hs,at_overlap hi,at_overlap hi',ha,hb]

/- Recover the regular shear itself, not just the abstract certificate.
The local bad-list argument from the earlier cutting count is repeated
here since that file kept its witness private. -/

private theorem min_of_list (s : List V) (f : V → R) (h : s ≠ []) :
    ∃ a ∈ s, ∀ b ∈ s, f a ≤ f b := by
  induction s with
  | nil => contradiction
  | cons a s ih =>
    by_cases hs : s = []
    · subst s
      exact ⟨a,List.mem_cons_self,by simp⟩
    obtain ⟨m,hm,hmin⟩ := ih hs
    by_cases he : f a ≤ f m
    · exact ⟨a,List.mem_cons_self,List.forall_mem_cons.mpr
        ⟨by grind,fun b hb => by have := hmin b hb; grind⟩⟩
    · exact ⟨m,List.mem_cons_of_mem a hm,List.forall_mem_cons.mpr ⟨by grind,hmin⟩⟩

private theorem max_of_list (s : List V) (f : V → R) (h : s ≠ []) :
    ∃ a ∈ s, ∀ b ∈ s, f b ≤ f a := by
  obtain ⟨m,hm,hmax⟩ := min_of_list s (fun v => -f v) h
  exact ⟨m,hm,fun b hb => by have := hmax b hb; grind⟩

private def obstruction (x y : V → R) (z : R × R) (i j : V) : R :=
  (res x y z i - res x y z j) / (res x y z i * x j - res x y z j * x i)

private def forbidden (L : List V) (x y : V → R) (marks : List M) (Z : M → R × R) : List R :=
  L.map (fun i => 1 / x i) ++ marks.flatMap fun e =>
    L.flatMap fun i => L.map fun j => obstruction x y (Z e) i j

private theorem avoid (s : List R) : ∃ t : R, t ∉ s := by
  obtain ⟨m,_,hm⟩ := max_of_list (0::s) (fun a => a) (by simp)
  refine ⟨m+1,?_⟩
  intro h
  have := hm (m+1) (List.mem_cons_of_mem _ h)
  grind

private theorem eq_of_product {a b d : R} (hd : d ≠ 0) (h : a*d=b*d) : a=b := by
  have he := Field.mul_inv_cancel hd
  have hf := congrArg (fun x => x*d⁻¹) h
  grind

private theorem forced_quotient {t a d : R} (hd : d ≠ 0) (h : t*d=a) : t = a/d := by
  apply eq_of_product hd
  rw [Field.div_mul_cancel hd,h]

variable {x y : V → R} {marks : List M} {Z : M → R × R}

private theorem no_pole (h : t ∉ forbidden L x y marks Z) {i : V} (hi : i ∈ L) :
    1-x i*t ≠ 0 := by
  intro he
  have ht : t = 1 / x i := forced_quotient (by grind) (by grind)
  exact h (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨i,hi,ht.symm⟩)))

private theorem dual_id {i : V} (ht : 1-x i*t ≠ 0) (z : R × R) :
    (ev (dual x y t i) (shift t z).1 - (shift t z).2) * (1-x i*t) = res x y z i := by
  have h₁ := Field.div_mul_cancel (x := -x i) ht
  have h₂ := Field.div_mul_cancel (x := y i) ht
  unfold ev dual shift res
  grind

private theorem regular_tie (h : t ∉ forbidden L x y marks Z)
    {e : M} (he : e ∈ marks) {i j : V} (hi : i ∈ L) (hj : j ∈ L)
    (heq : ev (dual x y t i) (shift t (Z e)).1 = ev (dual x y t j) (shift t (Z e)).1) :
    ev (dual x y t i) (shift t (Z e)).1 = (shift t (Z e)).2 ∨
      dual x y t i = dual x y t j := by
  have hi' := no_pole h hi
  have hj' := no_pole h hj
  have h₁ := dual_id (y := y) hi' (Z e)
  have h₂ := dual_id (y := y) hj' (Z e)
  have hid : t * (res x y (Z e) i * x j - res x y (Z e) j * x i) =
      res x y (Z e) i - res x y (Z e) j := by
    rw [← h₁,← h₂,heq]
    grind
  have hd : res x y (Z e) i * x j - res x y (Z e) j * x i = 0 := by
    apply Classical.byContradiction
    intro hne
    have ht : t = obstruction x y (Z e) i j := forced_quotient hne hid
    exact h (List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨e,he,
      List.mem_flatMap.mpr ⟨i,hi,List.mem_map.mpr ⟨j,hj,ht.symm⟩⟩⟩)))
  have he' : res x y (Z e) i = res x y (Z e) j := by rw [hd] at hid; grind
  by_cases hz : res x y (Z e) i = 0
  · apply Or.inl
    apply eq_of_product hi'
    grind
  · have hx : x i = x j := by
      apply eq_of_product hz
      rw [← he'] at hd
      grind
    have hy : y i = y j := by unfold res at he'; grind
    right
    unfold dual
    rw [hx,hy]

private theorem fence_exists (L : List V) (F : V → Line R) (marks : List M)
    (Z : M → R × R) : ∃ r : R, ∀ e ∈ marks,
      (-r < (Z e).2 ∧ (Z e).2 < r) ∧
      ∀ i ∈ L, -r < ev (F i) (Z e).1 ∧ ev (F i) (Z e).1 < r := by
  let values := marks.flatMap fun e => (Z e).2 :: L.map fun i => ev (F i) (Z e).1
  obtain ⟨m,_,hm⟩ := max_of_list (0::values) (fun a => a) (by simp)
  obtain ⟨n,_,hn⟩ := min_of_list (0::values) (fun a => a) (by simp)
  have h₀ := hm 0 List.mem_cons_self
  have h₁ := hn 0 List.mem_cons_self
  have hs (u : R) (hu : u ∈ values) : -(m-n+1)<u ∧ u<m-n+1 := by
    have hm' := hm u (List.mem_cons_of_mem _ hu)
    have hn' := hn u (List.mem_cons_of_mem _ hu)
    grind
  refine ⟨m-n+1,?_⟩
  intro e he
  constructor
  · exact hs _ (List.mem_flatMap.mpr ⟨e,he,List.mem_cons_self⟩)
  · intro i hi
    exact hs _ (List.mem_flatMap.mpr ⟨e,he,List.mem_cons_of_mem _
      (List.mem_map.mpr ⟨i,hi,rfl⟩)⟩)

private theorem dual_saturation (hc : Cap L x y) (hL : L.Nodup)
    (h : t ∉ forbidden L x y marks Z) (z : R × R) :
    touching (through (dual x y t) (shift t z)) L ≤ 4 := by
  let g := through (dual x y t) (shift t z)
  have he (l : List V) : touching g l = (l.filter g).length := by
    induction l with
    | nil => simp [touching,tot]
    | cons a l ih =>
      have h' : touching g (a::l) = hit (g a) + touching g l := by simp [touching,tot]
      rw [h',ih,List.filter_cons]
      cases ha : g a <;> simp [hit,Nat.add_comm]
  obtain ⟨u,hu,hg⟩ := hc z.1 z.2
  rw [he]
  apply Nat.le_trans _ hu
  have hu' : (L.filter g).Nodup := hL.sublist List.filter_sublist
  apply hu'.length_le_of_subset
  intro i hi
  obtain ⟨hi,hg'⟩ := List.mem_filter.mp hi
  exact hg i hi ((dual_through (y := y) (no_pole h hi) z).mp hg')


theorem regular_chart (L : List V) (x y : V → R) (marks : List M) (Z : M → R × R)
    (hc : Cap L x y) (hL : L.Nodup) :
    ∃ t r : R, (∀ i ∈ L, 1-x i*t ≠ 0) ∧
      (∀ e ∈ marks, Regular L (dual x y t) r (shift t (Z e))) ∧
      ∀ e ∈ marks, touching (through (dual x y t) (shift t (Z e))) L ≤ 4 := by
  obtain ⟨t,ht⟩ := avoid (forbidden L x y marks Z)
  let F := dual x y t
  let W := fun e => shift t (Z e)
  obtain ⟨r,hr⟩ := fence_exists L F marks W
  exact ⟨t,r,fun _ hi => no_pole ht hi,
    fun e he => ⟨(hr e he).1,(hr e he).2,fun _ hi _ hj h => regular_tie ht he hi hj h⟩,
    fun e _ => dual_saturation hc hL ht (Z e)⟩

def Pulled (t : R) (C : R×R → Prop) (u : R×R) := C (shift t u)

structure Regions (L : List V) (marks : List M) (x y : V → R) (Z : M → R×R) (m : Nat)
    (good : List M) (names : List (R×R → Prop)) (key : M → R×R → Prop) : Prop where
  sub : good.Sublist marks
  retained : marks.length ≤ 2*good.length
  count : names.length*m*m ≤ 3*L.length*L.length
  cover : ∀ e ∈ good, key e ∈ names
  inside : ∀ e ∈ good, key e (Z e)
  overlap : ∀ e ∈ good, ∀ f ∈ good, ∀ u, key e u → key f u → key e=key f
  walls : ∀ e ∈ good, ∃ p : List (Wall R), 0 < p.length ∧ p.length ≤ 4 ∧
    ∀ u, (∀ g ∈ p, 0 < g.depth u) ↔ key e u
  small : ∀ e ∈ good, ∃ U : List V, U.Sublist L ∧ U.length ≤ 16*m ∧
    ∀ u, key e u → ∀ i ∈ L, Touch x y u i → i ∈ U

private theorem filter_count {A : Type} (l : List A) (p : A → Bool) :
    tot l (fun e => hit (p e)) = (l.filter p).length := by
  induction l with
  | nil => simp [tot]
  | cons x l ih =>
    have he : tot (x::l) (fun e => hit (p e)) = hit (p x)+tot l (fun e => hit (p e)) := by
      simp [tot]
    rw [he,List.filter_cons,ih]
    cases h : p x <;> simp [hit,Nat.add_comm]

/-- Simultaneous physical cells: every point in an overlap identifies
the two regions and every original carrier meeting one of them is paid
for by the same conflict bound, even away from designated marks. -/
theorem cut (L : List V) (x y : V → R) (marks : List M) (Z : M → R×R)
    (hc : Cap L x y) (hL : L.Nodup) (m : Nat) (hm : 16 ≤ m) (hl : m ≤ L.length) :
    ∃ good names key, Regions L marks x y Z m good names key := by
  obtain ⟨t,r,ht,hreg,hsat⟩ := regular_chart L x y marks Z hc hL
  let F := dual x y t
  let W := fun e => shift t (Z e)
  let D := arrangement marks W hreg hsat (sweep marks W hreg)
  obtain ⟨s,good,hk,hs,hg,hc,hok⟩ := common_sample L marks m hm hl D.cell D.incident
    D.conflict D.protect D.change D.saturation
  have hpos : 0 < s.length := by rw [hk]; exact Nat.div_pos hl (by omega)
  obtain ⟨names,hn,hcover⟩ := D.sweep s hs hpos
  let key := fun e => Pulled t (chamber F r (W e) s)
  have hself (e : M) (he : e ∈ good) : chamber F r (W e) s (W e) :=
    (chamber_self (hreg e (hg.subset he)) hs).mpr (untouched_iff.mp (hok e he).1)
  refine ⟨good,names.map (Pulled t),key,⟨hg,hc,?_,?_,hself,?_,?_,?_⟩⟩
  · rw [List.length_map]
    have hk' : s.length*m ≤ L.length := by rw [hk]; exact Nat.div_mul_le_self _ _
    have h₁ := Nat.mul_le_mul_right m (Nat.mul_le_mul_right m hn)
    have h₂ := Nat.mul_le_mul_left 3 (Nat.mul_self_le_mul_self hk')
    grind
  · intro e he
    exact List.mem_map.mpr ⟨_,hcover e (hg.subset he) (hok e he).1,rfl⟩
  · intro e he f hf u h₁ h₂
    exact congrArg (Pulled t) (overlap (hreg e (hg.subset he)) (hreg f (hg.subset hf))
      hs (v := shift t u) h₁ h₂)
  · intro e he
    exact chamber_walls (hreg e (hg.subset he)) hs (hself e he) t
  · intro e he
    let P := fun i => enters F r (W e) i s
    refine ⟨L.filter P,List.filter_sublist,?_,?_⟩
    · rw [← filter_count]
      exact (hok e he).2
    · intro u hu i hi hit
      have h₁ := (dual_through (y := y) (ht i hi) u).mpr hit
      exact List.mem_filter.mpr ⟨hi,(enters_iff _ _ _ _ _).mpr
        ⟨shift t u,hu,(through_iff _ _ _).mp h₁⟩⟩

end CapInterior101

#print axioms CapInterior101.normalize_wall
#print axioms CapInterior101.scalar_walls
#print axioms CapInterior101.chamber_walls
#print axioms CapInterior101.compare_lower
#print axioms CapInterior101.compare_upper
#print axioms CapInterior101.overlap
#print axioms CapInterior101.regular_chart
#print axioms CapInterior101.cut
