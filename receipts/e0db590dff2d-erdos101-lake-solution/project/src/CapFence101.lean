import CapChamber101

/-!
# Four protecting identities for affine vertical chambers

The abscissa is a temporary sweep direction. At any mark, freeze its
lower and upper lines, with artificial horizontal fences outside the
observed range. Each remaining wall gives an affine positive constraint.
Only the two extreme normalized slopes can obstruct the chamber. No
cutting theorem, convex decomposition, or randomness is used here.
-/

namespace CapFence101
open Lean.Grind CapChamber101

variable {R V M : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

structure Line (R : Type) where
  a : R
  b : R

def ev (f : Line R) (u : R) : R := f.a*u + f.b
def flat (b : R) : Line R := ⟨0,b⟩
def minus (f g : Line R) : Line R := ⟨f.a-g.a,f.b-g.b⟩

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem ev_flat (a u : R) : ev (flat a) u = a := by
  unfold ev flat
  grind

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem ev_minus (f g : Line R) (u : R) : ev (minus f g) u = ev f u - ev g u := by
  unfold ev minus
  grind

private def rate (f : Line R) (u : R) : R := f.a / ev f u

private theorem positive_rate (f : Line R) {u : R} (h : 0 < ev f u) (v : R) :
    0 < ev f v ↔ 0 < 1 + rate f u * (v-u) := by
  have hid : rate f u * ev f u = f.a := Field.div_mul_cancel (by grind)
  have he : ev f v = (1 + rate f u * (v-u)) * ev f u := by
    have hh : ev f v = ev f u + f.a*(v-u) := by unfold ev; grind
    grind
  rw [he]
  constructor
  · intro hp
    apply Classical.byContradiction
    intro hn
    have hh := OrderedRing.mul_le_mul_of_nonneg_right
      (by grind : 1 + rate f u * (v-u) ≤ 0) (by grind : 0 ≤ ev f u)
    grind
  · exact fun hp => OrderedRing.mul_pos hp h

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

/-- All affine constraints positive at one common u are controlled on the
whole axis by at most two members of the list, simultaneously for every v. -/
theorem two_walls (s : List V) (F : V → Line R) (u : R)
    (h : ∀ i ∈ s, 0 < ev (F i) u) :
    ∃ p : List V, p.length ≤ 2 ∧ p ⊆ s ∧
      ∀ v : R, (∀ i ∈ p, 0 < ev (F i) v) → ∀ i ∈ s, 0 < ev (F i) v := by
  by_cases hs : s=[]
  · subst s
    exact ⟨[], by simp, List.Subset.refl _, fun _ h => h⟩
  obtain ⟨a,ha,hmin⟩ := min_of_list s (fun i => rate (F i) u) hs
  obtain ⟨b,hb,hmax⟩ := max_of_list s (fun i => rate (F i) u) hs
  refine ⟨[a,b],by simp,?_,?_⟩
  · intro z hz
    simp at hz
    grind
  intro v hv i hi
  have ha' := (positive_rate (F a) (h a ha) v).mp (hv a (by simp))
  have hb' := (positive_rate (F b) (h b hb) v).mp (hv b (by simp))
  apply (positive_rate (F i) (h i hi) v).mpr
  by_cases hu : u ≤ v
  · have h₁ := OrderedRing.mul_le_mul_of_nonneg_right (hmin i hi) (by grind : 0 ≤ v-u)
    grind
  · have h₂ := OrderedRing.mul_le_mul_of_nonneg_right (hmax i hi) (by grind : 0 ≤ u-v)
    grind

/-- At every designated mark, the two artificial horizontal fences are
outside the observed heights, and different graphs have no accidental
equal height off that mark's own y-coordinate. -/
structure Regular (L : List V) (F : V → Line R) (r : R) (z : R × R) : Prop where
  point : -r < z.2 ∧ z.2 < r
  bounds : ∀ i ∈ L, -r < ev (F i) z.1 ∧ ev (F i) z.1 < r
  tie : ∀ i ∈ L, ∀ j ∈ L, ev (F i) z.1 = ev (F j) z.1 →
    ev (F i) z.1 = z.2 ∨ F i = F j

def Available (F : V → Line R) (s : List V) (d : R) (a : Line R) : Prop :=
  a = flat d ∨ ∃ i ∈ s, a = F i

structure Near (F : V → Line R) (r : R) (z : R × R) (s : List V)
    (a b : Line R) : Prop where
  lower : Available F s (-r) a
  upper : Available F s r b
  lo : ev a z.1 < z.2
  hi : z.2 < ev b z.1
  gap : ∀ i ∈ s, F i = a ∨ F i = b ∨
    ev (F i) z.1 < ev a z.1 ∨ ev b z.1 < ev (F i) z.1

variable {L s : List V} {F : V → Line R} {r : R} {z : R × R} {a b : Line R}

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
private theorem Available.support {d : R} (h : Available F s d a) :
    ∃ p : List V, p.length ≤ 1 ∧ p ⊆ s ∧
      ∀ t, p ⊆ t → Available F t d a := by
  rcases h with hd | ⟨i,hi,he⟩
  · exact ⟨[],by simp,by simp,fun _ _ => .inl hd⟩
  · exact ⟨[i],by simp,by simp [hi],fun t ht => .inr ⟨i,ht List.mem_cons_self,he⟩⟩

private theorem Near.compare_lower (h : Near F r z s a b)
    (hreg : Regular L F r z) (hs : s ⊆ L) {c : Line R}
    (hc : Available F s (-r) c) (hp : ev c z.1 < z.2) : c = a ∨ ev c z.1 < ev a z.1 := by
  rcases hc with he | ⟨i,hi,he⟩
  · rcases h.lower with ha | ⟨i,hi,ha⟩
    · exact .inl (he.trans ha.symm)
    · rw [ha,he,ev_flat]
      exact .inr (hreg.bounds i (hs hi)).1
  · have hg := h.gap i hi
    have hu := h.hi
    grind

private theorem Near.compare_upper (h : Near F r z s a b)
    (hreg : Regular L F r z) (hs : s ⊆ L) {c : Line R}
    (hc : Available F s r c) (hp : z.2 < ev c z.1) : c = b ∨ ev b z.1 < ev c z.1 := by
  rcases hc with he | ⟨i,hi,he⟩
  · rcases h.upper with hb | ⟨i,hi,hb⟩
    · exact .inl (he.trans hb.symm)
    · rw [hb,he,ev_flat]
      exact .inr (hreg.bounds i (hs hi)).2
  · have hg := h.gap i hi
    have hu := h.lo
    grind

theorem Near.unique (h : Near F r z s a b) (hreg : Regular L F r z) (hs : s ⊆ L)
    {a' b' : Line R} (h' : Near F r z s a' b') : a = a' ∧ b = b' := by
  have h₁ := h.compare_lower hreg hs h'.lower h'.lo
  have h₂ := h'.compare_lower hreg hs h.lower h.lo
  have h₃ := h.compare_upper hreg hs h'.upper h'.hi
  have h₄ := h'.compare_upper hreg hs h.upper h.hi
  grind

theorem Near.clear (h : Near F r z s a b) : ∀ i ∈ s, ev (F i) z.1 ≠ z.2 := by
  intro i hi
  have hv := h.gap i hi
  have hl := h.lo
  have hu := h.hi
  grind

private theorem Regular.available (hreg : Regular L F r z) (hs : s ⊆ L)
    (hclear : ∀ i ∈ s, ev (F i) z.1 ≠ z.2) :
    ∃ a b, Near F r z s a b := by
  classical
  let lo := flat (-r) :: (s.map F).filter (fun t => decide (ev t z.1 < z.2))
  let hi := flat r :: (s.map F).filter (fun t => decide (z.2 < ev t z.1))
  obtain ⟨a,ha,hmax⟩ := max_of_list lo (fun t => ev t z.1) (by simp [lo])
  obtain ⟨b,hb,hmin⟩ := min_of_list hi (fun t => ev t z.1) (by simp [hi])
  have hA : Available F s (-r) a ∧ ev a z.1 < z.2 := by
    rcases List.mem_cons.mp ha with he | hm
    · exact ⟨.inl he,by rw [he,ev_flat]; exact hreg.point.1⟩
    obtain ⟨h₁,h₂⟩ := List.mem_filter.mp hm
    obtain ⟨i,hi,he⟩ := List.mem_map.mp h₁
    exact ⟨.inr ⟨i,hi,he.symm⟩,of_decide_eq_true h₂⟩
  have hB : Available F s r b ∧ z.2 < ev b z.1 := by
    rcases List.mem_cons.mp hb with he | hm
    · exact ⟨.inl he,by rw [he,ev_flat]; exact hreg.point.2⟩
    obtain ⟨h₁,h₂⟩ := List.mem_filter.mp hm
    obtain ⟨i,hi,he⟩ := List.mem_map.mp h₁
    exact ⟨.inr ⟨i,hi,he.symm⟩,of_decide_eq_true h₂⟩
  refine ⟨a,b,hA.1,hB.1,hA.2,hB.2,?_⟩
  intro i h
  have hn := hclear i h
  by_cases hlo : ev (F i) z.1 < z.2
  · have hm := hmax (F i) (List.mem_cons_of_mem _ (List.mem_filter.mpr
      ⟨List.mem_map.mpr ⟨i,h,rfl⟩,decide_eq_true hlo⟩))
    by_cases hlt : ev (F i) z.1 < ev a z.1
    · exact .inr (.inr (.inl hlt))
    have heq : ev (F i) z.1 = ev a z.1 := by grind
    rcases hA.1 with he | ⟨j,hj,he⟩
    · rw [he,ev_flat] at heq
      have := hreg.bounds i (hs h)
      grind
    · rw [he] at heq
      exact .inl (((hreg.tie i (hs h) j (hs hj) heq).resolve_left hn).trans he.symm)
  · have hhi : z.2 < ev (F i) z.1 := by grind
    have hm := hmin (F i) (List.mem_cons_of_mem _ (List.mem_filter.mpr
      ⟨List.mem_map.mpr ⟨i,h,rfl⟩,decide_eq_true hhi⟩))
    by_cases hlt : ev b z.1 < ev (F i) z.1
    · exact .inr (.inr (.inr hlt))
    have heq : ev (F i) z.1 = ev b z.1 := by grind
    rcases hB.1 with he | ⟨j,hj,he⟩
    · rw [he,ev_flat] at heq
      have := hreg.bounds i (hs h)
      grind
    · rw [he] at heq
      exact .inr (.inl (((hreg.tie i (hs h) j (hs hj) heq).resolve_left hn).trans he.symm))

/-- At the base abscissa u, each other graph must stay below a or above b. -/
noncomputable def wall (a b : Line R) (u : R) (f : Line R) : Line R := by
  classical
  exact if f=a ∨ f=b then flat 1 else if ev f u < ev a u then minus a f else minus f b

def Inside (F : V → Line R) (s : List V) (a b : Line R) (u : R) (w : R × R) : Prop :=
  ev a w.1 < w.2 ∧ w.2 < ev b w.1 ∧ ∀ i ∈ s, 0 < ev (wall a b u (F i)) w.1

/-- At a hit, this region is empty. Otherwise it is the open chamber
specified by a,b and the sides on which the other sampled graphs lie. -/
def chamber (F : V → Line R) (r : R) (z : R × R) (s : List V) : R × R → Prop :=
  fun w => ∃ a b, Near F r z s a b ∧ Inside F s a b z.1 w

private theorem Near.wall_pos (hn : Near F r z s a b) :
    ∀ i ∈ s, 0 < ev (wall a b z.1 (F i)) z.1 := by
  intro i hi
  have h := hn.gap i hi
  unfold wall
  split
  · rw [ev_flat]; grind
  · split <;> rw [ev_minus] <;> grind

theorem Near.mem (hn : Near F r z s a b) : chamber F r z s z :=
  ⟨a,b,hn,hn.lo,hn.hi,hn.wall_pos⟩

theorem inside_clear {u : R} {w : R × R} (h : Inside F s a b u w) :
    ∀ i ∈ s, ev (F i) w.1 ≠ w.2 := by
  intro i hi
  obtain ⟨hl,hu,hf⟩ := h
  have hw := hf i hi
  unfold wall at hw
  split at hw
  · grind
  · split at hw <;> rw [ev_minus] at hw <;> grind

theorem chamber_clear {w : R × R} (h : chamber F r z s w) :
    ∀ i ∈ s, ev (F i) w.1 ≠ w.2 := by
  obtain ⟨_,_,_,hi⟩ := h
  exact inside_clear hi

theorem chamber_self (hreg : Regular L F r z) (hs : s ⊆ L) :
    chamber F r z s z ↔ ∀ i ∈ s, ev (F i) z.1 ≠ z.2 := by
  constructor
  · exact chamber_clear
  · intro h
    obtain ⟨a,b,hn⟩ := hreg.available hs h
    exact hn.mem

theorem Near.chamber_eq (h : Near F r z s a b) (hreg : Regular L F r z) (hs : s ⊆ L) :
    chamber F r z s = Inside F s a b z.1 := by
  funext w
  apply propext
  constructor
  · rintro ⟨c,d,h',hi⟩
    obtain ⟨rfl,rfl⟩ := h.unique hreg hs h'
    exact hi
  · exact fun hi => ⟨a,b,h,hi⟩

/-- At most two nearest graphs and two extreme slope constraints. -/
theorem four_protectors (hreg : Regular L F r z) :
    Protected L (chamber F r z) := by
  intro s hs
  by_cases hh : ∃ i ∈ s, ev (F i) z.1 = z.2
  · obtain ⟨i,hi,he⟩ := hh
    refine ⟨[i],by simp,by simp [hi],?_⟩
    intro t ht _
    have hi' := ht (List.mem_cons_self (a := i) (l := []))
    funext w
    apply propext
    constructor
    · rintro ⟨_,_,hn,_⟩
      exact False.elim (hn.clear i hi' he)
    · rintro ⟨_,_,hn,_⟩
      exact False.elim (hn.clear i hi he)
  have hc : ∀ i ∈ s, ev (F i) z.1 ≠ z.2 := fun i h e => hh ⟨i,h,e⟩
  obtain ⟨a,b,hn⟩ := hreg.available hs hc
  obtain ⟨pa,ha,hsa,ha'⟩ := Available.support hn.lower
  obtain ⟨pb,hb,hsb,hb'⟩ := Available.support hn.upper
  obtain ⟨pc,hpc,hsc,hc'⟩ := two_walls s (fun i => wall a b z.1 (F i)) z.1 hn.wall_pos
  refine ⟨pa ++ pb ++ pc,?_,?_,?_⟩
  · simp only [List.length_append]; omega
  · intro i h
    simp only [List.mem_append] at h
    rcases h with (h | h) | h
    · exact hsa h
    · exact hsb h
    · exact hsc h
  intro t ht ht'
  have hta : pa ⊆ t := fun i h => ht (by simp [h])
  have htb : pb ⊆ t := fun i h => ht (by simp [h])
  have htc : pc ⊆ t := fun i h => ht (by simp [h])
  have hnt : Near F r z t a b :=
    ⟨ha' t hta,hb' t htb,hn.lo,hn.hi,fun i h => hn.gap i (ht' h)⟩
  rw [hnt.chamber_eq hreg (List.Subset.trans ht' hs),hn.chamber_eq hreg hs]
  funext w
  apply propext
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    exact ⟨h₁,h₂,hc' w.1 (fun i h => h₃ i (htc h))⟩
  · rintro ⟨h₁,h₂,h₃⟩
    exact ⟨h₁,h₂,fun i h => h₃ i (ht' h)⟩

noncomputable def through (F : V → Line R) (z : R × R) (i : V) : Bool := by
  classical
  exact decide (ev (F i) z.1 = z.2)

noncomputable def enters (F : V → Line R) (r : R) (z : R × R)
    (i : V) (s : List V) : Bool := by
  classical
  exact decide (∃ w : R × R, chamber F r z s w ∧ ev (F i) w.1 = w.2)

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem through_iff (F : V → Line R) (z : R × R) (i : V) :
    through F z i = true ↔ ev (F i) z.1 = z.2 := by
  classical
  simp [through]

omit [LE R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem enters_iff (F : V → Line R) (r : R) (z : R × R) (i : V) (s : List V) :
    enters F r z i s = true ↔ ∃ w : R × R, chamber F r z s w ∧ ev (F i) w.1 = w.2 := by
  classical
  simp [enters]

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem untouched_iff :
    touching (through F z) s = 0 ↔ ∀ i ∈ s, ev (F i) z.1 ≠ z.2 := by
  induction s with
  | nil => simp [touching,tot]
  | cons i s ih =>
    have he : touching (through F z) (i::s) =
        hit (through F z i) + touching (through F z) s := by
      simp [touching,tot]
    have hi := through_iff F z i
    rw [he,List.forall_mem_cons]
    unfold hit
    split <;> grind

theorem insertion_changes (L : List V) (F : V → Line R) (r : R) (z : R × R) :
    Changes L (chamber F r z) (enters F r z) := by
  constructor
  · intro i s hi
    have hn : enters F r z i s ≠ true := by
      intro he
      obtain ⟨w,hw,hv⟩ := (enters_iff F r z i s).mp he
      exact chamber_clear hw i hi hv
    exact Bool.eq_false_iff.mpr hn
  · intro i _ s _ he heq
    obtain ⟨w,hw,hv⟩ := (enters_iff F r z i s).mp he
    rw [heq] at hw
    exact chamber_clear hw i List.mem_cons_self hv

theorem backing (marks : List M) (Z : M → R × R)
    (hreg : ∀ e ∈ marks, Regular L F r (Z e)) :
    Backing L marks (fun e => chamber F r (Z e)) (fun e => through F (Z e))
      (fun e => enters F r (Z e)) := by
  intro s hs e _ e' he' _ ht heq i _ h
  have hmem := (chamber_self (hreg e' he') hs).mpr (untouched_iff.mp ht)
  apply (enters_iff _ _ _ _ _).mpr
  refine ⟨Z e',?_,(through_iff _ _ _).mp h⟩
  change chamber F r (Z e) s = chamber F r (Z e') s at heq
  rw [heq]
  exact hmem

/-- Grounding the insertion-count interface in actual affine line equations.
Only the separate sweep count, the no-five incidence count, and a generic
sweep chart are asked for, not a protector or any sampling bound. -/
noncomputable def arrangement (marks : List M) (Z : M → R × R)
    (hreg : ∀ e ∈ marks, Regular L F r (Z e))
    (hsat : ∀ e ∈ marks, touching (through F (Z e)) L ≤ 4)
    (hsweep : SweepBound L marks (fun e => chamber F r (Z e)) (fun e => through F (Z e))) :
    ChamberData L marks (R × R → Prop) where
  cell e := chamber F r (Z e)
  incident e := through F (Z e)
  conflict e := enters F r (Z e)
  protect e he := four_protectors (hreg e he)
  change e _ := insertion_changes L F r (Z e)
  saturation := hsat
  sweep := hsweep
  backing := backing marks Z hreg

/-- At this abscissa the same two boundaries still surround a nonempty
vertical gap, with every other constraint strictly satisfied. -/
def Fits (F : V → Line R) (s : List V) (a b : Line R) (u v : R) : Prop :=
  ev a v < ev b v ∧ ∀ i ∈ s, 0 < ev (wall a b u (F i)) v

theorem Near.fits (hn : Near F r z s a b) : Fits F s a b z.1 z.1 :=
  ⟨by have := hn.lo; have := hn.hi; grind,hn.wall_pos⟩

private theorem wall_transport {a b f : Line R} {u v : R}
    (hp : 0 < ev (wall a b u f) v) (hab : ev a v < ev b v) :
    wall a b u f = wall a b v f ∧
      (f=a ∨ f=b ∨ ev f v < ev a v ∨ ev b v < ev f v) := by
  unfold wall at *
  split at hp
  · grind
  · split at hp
    · rw [ev_minus] at hp
      grind
    · rw [ev_minus] at hp
      grind

private theorem fits_gap {u v : R} (hf : Fits F s a b u v) :
    ∀ i ∈ s, F i=a ∨ F i=b ∨ ev (F i) v < ev a v ∨ ev b v < ev (F i) v :=
  fun i hi => (wall_transport (hf.2 i hi) hf.1).2

private theorem fits_change {u v : R} (hf : Fits F s a b u v) :
    Inside F s a b u = Inside F s a b v := by
  have he (i : V) (hi : i ∈ s) := (wall_transport (hf.2 i hi) hf.1).1
  funext w
  apply propext
  constructor
  · rintro ⟨hl,hu,h⟩
    exact ⟨hl,hu,fun i hi => by rw [← he i hi]; exact h i hi⟩
  · rintro ⟨hl,hu,h⟩
    exact ⟨hl,hu,fun i hi => by rw [he i hi]; exact h i hi⟩

private theorem shared_lower {w : R × R} {b' : Line R}
    (hreg : Regular L F r w) (hs : s ⊆ L) (hn : Near F r z s a b)
    (hn' : Near F r w s a b') (hf : Fits F s a b z.1 w.1) : b=b' := by
  have ha := hf.1
  have ha' := hn'.lo
  have hb' := hn'.hi
  have h₁ : b=b' ∨ ev b' w.1 < ev b w.1 := by
    rcases hn.upper with he | ⟨i,hi,he⟩
    · rcases hn'.upper with he' | ⟨i,hi,he'⟩
      · exact .inl (he.trans he'.symm)
      · rw [he,he',ev_flat]
        exact .inr (hreg.bounds i (hs hi)).2
    · have := hn'.gap i hi
      grind
  rcases hn'.upper with he | ⟨i,hi,he⟩
  · rcases hn.upper with he' | ⟨i,hi,he'⟩
    · exact he'.trans he.symm
    · have := (hreg.bounds i (hs hi)).2
      rw [he,he',ev_flat] at h₁
      grind
  · have := fits_gap hf i hi
    grind

private theorem shared_upper {w : R × R} {a' : Line R}
    (hreg : Regular L F r w) (hs : s ⊆ L) (hn : Near F r z s a b)
    (hn' : Near F r w s a' b) (hf : Fits F s a b z.1 w.1) : a=a' := by
  have hb := hf.1
  have ha' := hn'.lo
  have hb' := hn'.hi
  have h₁ : a=a' ∨ ev a w.1 < ev a' w.1 := by
    rcases hn.lower with he | ⟨i,hi,he⟩
    · rcases hn'.lower with he' | ⟨i,hi,he'⟩
      · exact .inl (he.trans he'.symm)
      · rw [he,he',ev_flat]
        exact .inr (hreg.bounds i (hs hi)).1
    · have := hn'.gap i hi
      grind
  rcases hn'.lower with he | ⟨i,hi,he⟩
  · rcases hn.lower with he' | ⟨i,hi,he'⟩
    · exact he'.trans he.symm
    · have := (hreg.bounds i (hs hi)).1
      rw [he,he',ev_flat] at h₁
      grind
  · have := fits_gap hf i hi
    grind

theorem same_chamber {w : R × R} {a' b' : Line R}
    (hz : Regular L F r z) (hw : Regular L F r w) (hs : s ⊆ L)
    (hn : Near F r z s a b) (hn' : Near F r w s a' b')
    (hf : Fits F s a b z.1 w.1) (he : a=a' ∨ b=b') :
    chamber F r z s = chamber F r w s := by
  rw [hn.chamber_eq hz hs,hn'.chamber_eq hw hs,fits_change hf]
  rcases he with rfl | rfl
  · rw [shared_lower hw hs hn hn' hf]
  · rw [shared_upper hw hs hn hn' hf]

inductive Side where
  | inner | below | above

inductive Key (V : Type) where
  | first (o : Option V)
  | blocked (side : Side) (p q : V)

/-- One fixed direction of the strict comparison per key. -/
def delta (F : V → Line R) (d : Side) (p q : V) : Line R :=
  match d with
  | .inner | .above => minus (F q) (F p)
  | .below => minus (F p) (F q)

def boundary (d : Side) (F : V → Line R) (p : V) (a b : Line R) : Prop :=
  match d with
  | .inner | .below => F p = a
  | .above => F p = b

private theorem lower_member {u : R} (hn : Near F r z s a b)
    (h : -r < ev a u) : ∃ i ∈ s, a=F i := by
  rcases hn.lower with he | he
  · rw [he,ev_flat] at h; grind
  · exact he

private theorem upper_member {u : R} (hn : Near F r z s a b)
    (h : ev b u < r) : ∃ i ∈ s, b=F i := by
  rcases hn.upper with he | he
  · rw [he,ev_flat] at h; grind
  · exact he

private theorem failed_fit {w : R × R} (hz : Regular L F r z) (hw : Regular L F r w)
    (hs : s ⊆ L) (hn : Near F r z s a b) (hf : ¬ Fits F s a b z.1 w.1) :
    ∃ d p q, p ∈ s ∧ q ∈ s ∧ p ≠ q ∧ boundary d F p a b ∧
      0 < ev (delta F d p q) z.1 ∧ ev (delta F d p q) w.1 ≤ 0 := by
  by_cases hg : ev a w.1 < ev b w.1
  · have he : ∃ i ∈ s, ¬0 < ev (wall a b z.1 (F i)) w.1 := by
      apply Classical.byContradiction
      intro h
      exact hf ⟨hg,fun i hi => Classical.byContradiction fun hno => h ⟨i,hi,hno⟩⟩
    obtain ⟨i,hi,hbad⟩ := he
    have hgap := hn.gap i hi
    have hv := hz.bounds i (hs hi)
    unfold wall at hbad
    split at hbad
    · rw [ev_flat] at hbad; grind
    split at hbad
    · rw [ev_minus] at hbad
      obtain ⟨p,hp,hpa⟩ := lower_member hn (u := z.1) (by grind)
      refine ⟨.below,p,i,hp,hi,by grind,hpa.symm,?_⟩
      simp only [delta,ev_minus]
      grind
    · rw [ev_minus] at hbad
      obtain ⟨p,hp,hpb⟩ := upper_member hn (u := z.1) (by grind)
      refine ⟨.above,p,i,hp,hi,by grind,hpb.symm,?_⟩
      simp only [delta,ev_minus]
      grind
  · have hor := hn.fits.1
    have hb : -r < ev b w.1 := by
      rcases hn.upper with he | ⟨i,hi,he⟩
      · rw [he,ev_flat]
        have := hw.point
        grind
      · rw [he]; exact (hw.bounds i (hs hi)).1
    have ha : ev a w.1 < r := by
      rcases hn.lower with he | ⟨i,hi,he⟩
      · rw [he,ev_flat]
        have := hw.point
        grind
      · rw [he]; exact (hw.bounds i (hs hi)).2
    obtain ⟨p,hp,hpa⟩ := lower_member hn (u := w.1) (by grind)
    obtain ⟨q,hq,hqb⟩ := upper_member hn (u := w.1) (by grind)
    refine ⟨.inner,p,q,hp,hq,by grind,hpa.symm,?_⟩
    simp only [delta,ev_minus]
    grind

def Begins (F : V → Line R) (r : R) (a : Line R) (o : Option V) : Prop :=
  match o with
  | none => a = flat (-r)
  | some i => a = F i

def Valid (Z : M → R × R) (marks : List M) (F : V → Line R)
    (r : R) (z : R × R) (s : List V) (key : Key V) : Prop :=
  ∃ a b, Near F r z s a b ∧
    match key with
    | .first o =>
      Begins F r a o ∧
      ∀ e ∈ marks, (Z e).1 < z.1 → Fits F s a b z.1 (Z e).1
    | .blocked d p q =>
      boundary d F p a b ∧ 0 < ev (delta F d p q) z.1 ∧
      ∃ e ∈ marks, (Z e).1 < z.1 ∧ ev (delta F d p q) (Z e).1 ≤ 0 ∧
        ∀ e' ∈ marks, (Z e).1 < (Z e').1 → (Z e').1 < z.1 →
          Fits F s a b z.1 (Z e').1

def Admissible (s : List V) : Key V → Prop
  | .first none => True
  | .first (some i) => i ∈ s
  | .blocked _ p q => p ∈ s ∧ q ∈ s ∧ p ≠ q

private theorem valid_exists (Z : M → R × R) (marks : List M) (hz : Regular L F r z)
    (hreg : ∀ e ∈ marks, Regular L F r (Z e))
    (hs : s ⊆ L) (hn : Near F r z s a b) :
    ∃ key, Admissible s key ∧ Valid Z marks F r z s key := by
  classical
  let bad := fun e => (Z e).1 < z.1 ∧ ¬ Fits F s a b z.1 (Z e).1
  let fail := marks.filter (fun e => decide (bad e))
  by_cases h : fail = []
  · have hall : ∀ e ∈ marks, (Z e).1 < z.1 → Fits F s a b z.1 (Z e).1 := by
      intro e he hlt
      apply Classical.byContradiction
      intro hf
      have hm : e ∈ fail := List.mem_filter.mpr ⟨he,decide_eq_true (show bad e from ⟨hlt,hf⟩)⟩
      rw [h] at hm
      contradiction
    rcases hn.lower with h | ⟨i,hi,he⟩
    · exact ⟨.first none,True.intro,a,b,hn,h,hall⟩
    · exact ⟨.first (some i),hi,a,b,hn,he,hall⟩
  · obtain ⟨e,he,hmax⟩ := max_of_list fail (fun e => (Z e).1) h
    obtain ⟨hm,hf⟩ := List.mem_filter.mp he
    have hh : bad e := of_decide_eq_true hf
    obtain ⟨d,p,q,hp,hq,hne,hb,hd,hv⟩ := failed_fit hz (hreg e hm) hs hn hh.2
    refine ⟨.blocked d p q,⟨hp,hq,hne⟩,a,b,hn,hb,hd,e,hm,hh.1,hv,?_⟩
    intro e' hm' hgt hlt
    apply Classical.byContradiction
    intro hf'
    have h' : e' ∈ fail :=
      List.mem_filter.mpr ⟨hm',decide_eq_true (show bad e' from ⟨hlt,hf'⟩)⟩
    have := hmax e' h'
    grind

private theorem positive_between (f : Line R) {x y z : R}
    (hx : 0 < ev f x) (hz : 0 < ev f z) (hl : x ≤ y) (hu : y ≤ z) : 0 < ev f y := by
  unfold ev at *
  by_cases h : 0 ≤ f.a
  · have := OrderedRing.mul_le_mul_of_nonneg_left hl h
    grind
  · have := OrderedRing.mul_le_mul_of_nonneg_left hu (by grind : 0 ≤ -f.a)
    grind

private theorem valid_ordered {marks : List M} {Z : M → R × R} {e e' : M}
    (hreg : ∀ u ∈ marks, Regular L F r (Z u)) (hs : s ⊆ L)
    (he : e ∈ marks) (he' : e' ∈ marks) (hle : (Z e).1 ≤ (Z e').1)
    {k : Key V} (h : Valid Z marks F r (Z e) s k) (h' : Valid Z marks F r (Z e') s k) :
    chamber F r (Z e') s = chamber F r (Z e) s := by
  obtain ⟨a,b,hn,h₁⟩ := h
  obtain ⟨a',b',hn',h₂⟩ := h'
  apply same_chamber (hreg e' he') (hreg e he) hs hn' hn
  · by_cases heq : (Z e).1 = (Z e').1
    · rw [heq]
      exact hn'.fits
    have hlt : (Z e).1 < (Z e').1 := by grind
    cases k with
    | first o => exact h₂.2 e he hlt
    | blocked d p q =>
      obtain ⟨_,hd,u,_,hlo,hv,hfit⟩ := h₂
      have hlt' : (Z u).1 < (Z e).1 := by
        apply Classical.byContradiction
        intro hno
        have hp := positive_between (delta F d p q) h₁.2.1 hd
          (by grind : (Z e).1 ≤ (Z u).1) (by grind : (Z u).1 ≤ (Z e').1)
        grind
      exact hfit e he hlt' hlt
  · cases k with
    | first o =>
      have h₃ := h₁.1
      have h₄ := h₂.1
      cases o <;> simp only [Begins] at h₃ h₄ <;> grind
    | blocked d p q =>
      have h₃ := h₁.1
      have h₄ := h₂.1
      cases d <;> simp only [boundary] at h₃ h₄ <;> grind

theorem same_key {marks : List M} {Z : M → R × R} {e e' : M}
    (hreg : ∀ u ∈ marks, Regular L F r (Z u)) (hs : s ⊆ L)
    (he : e ∈ marks) (he' : e' ∈ marks)
    {k : Key V} (h : Valid Z marks F r (Z e) s k) (h' : Valid Z marks F r (Z e') s k) :
    chamber F r (Z e) s = chamber F r (Z e') s := by
  by_cases hle : (Z e).1 ≤ (Z e').1
  · exact (valid_ordered hreg hs he he' hle h h').symm
  · exact valid_ordered hreg hs he' he (by grind) h' h

section Keys

variable [DecidableEq V]

private def row (s : List V) (p : V) : List (Key V) :=
  .first (some p) :: (s.erase p).flatMap fun q =>
    [.blocked .inner p q, .blocked .below p q, .blocked .above p q]

private def keys (s : List V) : List (Key V) := .first none :: s.flatMap (row s)

private theorem row_len (p : V) (hp : p ∈ s) :
    (row s p).length + 2 = 3*s.length := by
  have h := List.length_erase_of_mem hp
  have hpos := List.length_pos_of_mem hp
  simp [row,List.length_flatMap,List.map_const',List.sum_replicate_nat]
  omega

private theorem keys_len (s : List V) (hp : 0 < s.length) :
    (keys s).length ≤ 3*s.length*s.length := by
  have h (t : List V) (ht : t ⊆ s) :
      (t.flatMap (row s)).length + 2*t.length = 3*s.length*t.length := by
    induction t with
    | nil => simp
    | cons p t ih =>
      have he := List.cons_subset.mp ht
      have hm := ih he.2
      have hh := row_len p he.1
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ,Nat.mul_succ]
      omega
  have hh := h s (List.Subset.refl _)
  unfold keys
  rw [List.length_cons]
  omega

private theorem mem_keys {k : Key V} (h : Admissible s k) : k ∈ keys s := by
  unfold keys
  cases k with
  | first o =>
    cases o with
    | none => exact List.mem_cons_self
    | some p =>
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨p,h,List.mem_cons_self⟩)
  | blocked d p q =>
    obtain ⟨hp,hq,hne⟩ := h
    have hmem := (List.mem_erase_of_ne hne.symm).mpr hq
    refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨p,hp,?_⟩)
    unfold row
    refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨q,hmem,?_⟩)
    cases d <;> simp

end Keys

/-- A chamber name uses either one initial lower graph or one ordered
pair of real sampled identities and one of three obstruction types.
No enumeration or general position of all sweep events is necessary. -/
theorem sweep (marks : List M) (Z : M → R × R)
    (hreg : ∀ e ∈ marks, Regular L F r (Z e)) :
    SweepBound L marks (fun e => chamber F r (Z e)) (fun e => through F (Z e)) := by
  classical
  intro s hs hlen
  let pred := fun (k : Key V) (e : M) => e ∈ marks ∧ Valid Z marks F r (Z e) s k
  let name := fun k => if h : ∃ e, pred k e then
    chamber F r (Z (Classical.choose h)) s else fun _ => False
  refine ⟨(keys s).map name,?_,?_⟩
  · rw [List.length_map]
    exact keys_len s hlen
  intro e he hh
  obtain ⟨a,b,hn⟩ := (hreg e he).available hs (untouched_iff.mp hh)
  obtain ⟨k,hk,hv⟩ := valid_exists Z marks (hreg e he) hreg hs hn
  refine List.mem_map.mpr ⟨k,mem_keys hk,?_⟩
  have h : ∃ e, pred k e := ⟨e,he,hv⟩
  have hw := Classical.choose_spec h
  simp only [name,dif_pos h]
  exact same_key hreg hs hw.1 he hw.2 hv

open CapChart101 CapRoles101

/-! Construct a generic sweep chart from the given primal graph-cap data.
The shear below is only for sampling; it does not change the original
vertices, the later pole choice, or the marked incidence identities. -/

/-- A dual shear (m,b) ↦ (m+t*b,b). -/
def shift (t : R) (z : R × R) : R × R := (z.1+t*z.2,z.2)

/-- The sheared dual line belonging to the vertex (x i, y i). -/
def dual (x y : V → R) (t : R) (i : V) : Line R :=
  ⟨(-x i)/(1-x i*t), (y i)/(1-x i*t)⟩

def res (x y : V → R) (z : R × R) (i : V) : R :=
  y i - (z.1*x i+z.2)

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

variable {x y : V → R} {t : R} {marks : List M} {Z : M → R × R}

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

theorem dual_through {i : V} (ht : 1-x i*t ≠ 0) (z : R × R) :
    through (dual x y t) (shift t z) i = true ↔ y i=z.1*x i+z.2 := by
  rw [through_iff]
  have hid := dual_id (y := y) ht z
  unfold res at hid
  constructor
  · intro he; grind
  · intro he
    apply eq_of_product ht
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

theorem chamber_certificate (L : List V) (x y : V → R) (marks : List M) (Z : M → R × R)
    (hc : Cap L x y) (hL : L.Nodup) :
    ∃ D : ChamberData L marks (R × R → Prop), ∀ e ∈ marks, ∀ i ∈ L,
      D.incident e i = true ↔ y i=(Z e).1*x i+(Z e).2 := by
  obtain ⟨t,ht⟩ := avoid (forbidden L x y marks Z)
  let F := dual x y t
  let W := fun e => shift t (Z e)
  obtain ⟨r,hr⟩ := fence_exists L F marks W
  have hreg (e : M) (he : e ∈ marks) : Regular L F r (W e) :=
    ⟨(hr e he).1,(hr e he).2,
      fun _ hi _ hj h => regular_tie ht he hi hj h⟩
  let D := arrangement marks W hreg
    (fun e _ => dual_saturation hc hL ht (Z e)) (sweep marks W hreg)
  exact ⟨D,fun e _ i hi => dual_through (y := y) (no_pole ht hi) (Z e)⟩

omit [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
private theorem wide_spots (L : List V) (x y : V → R) (marks : List M)
    (p : M → Quad V) (z H η : R)
    (hw : ∀ e ∈ marks, Wide L x y z H η (p e).a (p e).b (p e).c (p e).d) :
    ∃ Z : M → R × R, ∀ e ∈ marks, ∀ i, (p e).Uses i →
      i ∈ L ∧ y i=(Z e).1*x i+(Z e).2 := by
  classical
  have h (e : M) (he : e ∈ marks) :
      ∃ w : R × R, ∀ i, (p e).Uses i → i ∈ L ∧ y i=w.1*x i+w.2 := by
    have hf := hw e he
    obtain ⟨m,b,ha,hb,hc,hd⟩ := hf.incidence
    refine ⟨(m,b),?_⟩
    intro i hi
    rcases hi with rfl|rfl|rfl|rfl
    · exact ⟨hf.ha,ha⟩
    · exact ⟨hf.hb,hb⟩
    · exact ⟨hf.hc,hc⟩
    · exact ⟨hf.hd,hd⟩
  let Z := fun e => if he : e ∈ marks then Classical.choose (h e he) else (0,0)
  refine ⟨Z,?_⟩
  intro e he
  simp only [Z,dif_pos he]
  exact Classical.choose_spec (h e he)

/-- Direct finite cap implication. No chamber data, angle separation, sampling,
role-extraction or split lemma is taken as a hypothesis. The remaining
weighted-density obstruction is a separate combinatorial step. -/
theorem dense_wide_split (L : List V) (marks : List M)
    (m : Nat) (hm : 16 ≤ m) (hl : m ≤ L.length) (hp : 0 < marks.length)
    (x y : V → R) (z H ε : R) (p : M → Quad V)
    (hcap : Cap L x y) (hH : 0 < H) (hε : 0 < ε) (he : 2*ε < 1)
    (hN : 100^((16*m)*(16*m))*(8*ε) < 1)
    (hw : ∀ e ∈ marks, Wide L x y z H (width H ε) (p e).a (p e).b (p e).c (p e).d)
    (hpair : PairUnique marks p) (hnd : marks.Nodup) (hL : L.Nodup) :
    ∃ (U : List V) (l l' : List M) (q : M → Quad V) (role : V → Role) (t : R),
      U.Sublist L ∧ U.Nodup ∧ U.length ≤ 16*m ∧ l.Sublist marks ∧
      Selection L x y z t ε l p role l' q ∧ l'.Sublist marks ∧ l'.Nodup ∧
      0 < l'.length ∧ marks.length*m*m ≤ 1536*L.length*L.length*l'.length ∧
      PairUnique l' q ∧ (∀ e ∈ l', (q e).InList U) ∧
      ∀ u : List V, u ⊆ U → u.Nodup → 5 ≤ u.length →
      ∀ records : List M, records ⊆ l' → records ≠ [] → (∀ e ∈ records, (q e).InList u) →
        ∃ rel, Split R u role (Edges records q) rel := by
  obtain ⟨Z,hZ⟩ := wide_spots L x y marks p z H _ hw
  obtain ⟨D,hD⟩ := chamber_certificate L x y marks Z hcap hL
  have hs : Supported D p := by
    intro e he i hi
    obtain ⟨hv,hw⟩ := hZ e he i hi
    exact ⟨hv,(hD e he i hv).mpr hw⟩
  exact localized_split L marks D m hm hl hp x y z H ε p hs hcap hH hε he hN hw hpair hnd hL

/-- Direct localization of arbitrary marked nonvertical graphs on a cap.
No cluster, role, nondegeneracy, or angle condition is needed here. All
original input vertices of every retained marked graph are retained. -/
theorem graph_localization (L : List V) (x y : V → R) (hcap : Cap L x y)
    (hL : L.Nodup) (marks : List M) (Z : M → R × R)
    (m : Nat) (hm : 16 ≤ m) (hl : m ≤ L.length) (hp : 0 < marks.length) :
    ∃ (U : List V) (l : List M), U.Sublist L ∧ U.Nodup ∧ U.length ≤ 16*m ∧
      l.Sublist marks ∧ 0 < l.length ∧ marks.length*m*m ≤ 6*L.length*L.length*l.length ∧
      ∀ e ∈ l, ∀ v ∈ L, y v = (Z e).1*x v+(Z e).2 → v ∈ U := by
  obtain ⟨D,hD⟩ := chamber_certificate L x y marks Z hcap hL
  obtain ⟨U,l,hU,hsize,hl',hp',hcnt,hflags⟩ := D.localize m hm hl hp
  exact ⟨U,l,hU,hL.sublist hU,hsize,hl',hp',hcnt,
    fun e he v hv hy => hflags e he v hv ((hD e (hl'.subset he) v hv).mpr hy)⟩

end CapFence101

#print axioms CapFence101.two_walls
#print axioms CapFence101.Near.unique
#print axioms CapFence101.four_protectors
#print axioms CapFence101.insertion_changes
#print axioms CapFence101.backing
#print axioms CapFence101.same_chamber
#print axioms CapFence101.same_key
#print axioms CapFence101.sweep
#print axioms CapFence101.dual_through
#print axioms CapFence101.chamber_certificate
#print axioms CapFence101.dense_wide_split
#print axioms CapFence101.graph_localization
