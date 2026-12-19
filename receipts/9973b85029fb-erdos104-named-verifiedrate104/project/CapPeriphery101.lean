import CapTerminalGauge101
/-!
# Physical affine obstruction: extracting complex affine coordinates and the actual support

The field parameter in ClearWindow is eliminated using the supplied faithful
plane, and unused vertices are discarded before converting geometric density
to ordinary density. The true real frame and the auxiliary complex diagram
are recorded separately.
-/
namespace CapPeriphery101
open CapCart101 Classical CapPacking101 CapChart101 CapVal101 CapProtect101
  CapWide101 CapBinary101 CapSector101 CapAffineProject101
open CapAD101 (Quad)
open CapBall101 (Four Reorder convert)
open CapAffineSplit101 (Incides)
noncomputable section
set_option maxHeartbeats 1500000
variable {V I A:Type} [Lean.Grind.Field A] {s S:List V} {E r:List (Quad V)}
   {q:Quad V→Four V} {role:V→Role} {x y:V→A} {m g d b:ℝ}

def realize (π:Plane A ℝ) (a:A) : ℂ := ⟨π.re a, π.im a⟩

theorem realize_inj (π:Plane A ℝ) : Function.Injective (realize π) := by
  intro a b he
  exact π.inj (congrArg Complex.re he) (congrArg Complex.im he)

theorem realize_sub (π:Plane A ℝ) (a b:A) :
    realize π (a-b)=realize π a-realize π b :=
  Complex.ext (π.re_sub _ _) (π.im_sub _ _)

theorem realize_mul (π:Plane A ℝ) (a b:A) :
    realize π (a*b)=realize π a*realize π b :=
  Complex.ext (π.re_mul _ _) ((π.im_mul a b).trans (add_comm _ _))

theorem realize_add (π:Plane A ℝ) (a b:A) :
    realize π (a+b)=realize π a+realize π b := by
  have he := realize_sub π (a+b) b
  rw [show a+b-b=a by grind] at he
  exact (sub_eq_iff_eq_add.mp he.symm)

theorem realize_inc (π:Plane A ℝ) {e:Four V} (h:Incides x y e) :
    Incides (realize π ∘ x) (realize π ∘ y) e := by
  obtain ⟨c,ha,hb,hc⟩ := h
  exact ⟨realize π c, by simp [ha,realize_add,realize_mul],
    by simp [hb,realize_add,realize_mul], by simp [hc,realize_add,realize_mul]⟩

theorem crowded (a b c d h:ℝ)
    (hi:0<m)
    (hb:m≤b*c) (hc:m≤b*d) (hd:m≤c*d)
    (he:h^2 * (a*b*c*d)=m^2) : h^4*a^2≤m := by
  have h1 : m^3 ≤ (b*c)*(b*d)*(c*d) := by
    rw [show m^3=m*m*m by ring]
    exact mul_le_mul (mul_le_mul hb hc hi.le (hi.le.trans hb)) hd hi.le
      (mul_nonneg (hi.le.trans hb) (hi.le.trans hc))
  apply le_of_mul_le_mul_right _ (pow_pos hi 3)
  calc h^4 * a^2 * m^3 ≤ h^4 * a^2 * ((b*c)*(b*d)*(c*d)) :=
       mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (h^2 * (a*b*c*d))^2 := by ring
    _ = m * m^3 := by rw [he]; ring

theorem active_mass {X:Role → ℝ} (h:Gauge m X g d) (j:Role) :
    d^4 * (X j)^2 ≤ m := by
  have H := h.sq
  unfold prod4 at H
  cases j with
  | A =>
    exact crowded _ _ _ _ _ h.live (h.pairs .B .C (by decide))
      (h.pairs .B .D (by decide)) (h.pairs .C .D (by decide))
      (by rw [←H,←h.eqn]; ring)
  | B =>
    exact crowded _ _ _ _ _ h.live (h.pairs .A .C (by decide))
      (h.pairs .A .D (by decide)) (h.pairs .C .D (by decide))
      (by rw [mul_comm (X .B) (X .A),←H,←h.eqn]; ring)
  | C =>
    exact crowded _ _ _ _ _ h.live (h.pairs .A .B (by decide))
      (h.pairs .A .D (by decide)) (h.pairs .B .D (by decide))
      (by rw [←h.eqn,mul_pow]; congr 1; rw [pow_two g,H]; ring)
  | D =>
    exact crowded _ _ _ _ _ h.live (h.pairs .A .B (by decide))
      (h.pairs .A .C (by decide)) (h.pairs .B .C (by decide))
      (by rw [←h.eqn,mul_pow]; congr 1; rw [pow_two g,H]; ring)

theorem cnt_cast (n:ℕ) : cnt ℝ n = (n:ℝ) := by
  induction n with
  | zero => simp [cnt_zero]
  | succ n ih => rw [cnt_succ,ih]; simp

theorem vol_cast (l:List I) : vol ℝ l = (l.length:ℝ) := cnt_cast _

theorem cover_acts (pat:Pattern S r q role x) (hs:S.Nodup) :
    (used S r q).length≤(act S r q .A).length+(act S r q .B).length+
        (act S r q .C).length+(act S r q .D).length := by
  let l := act S r q .A ++ act S r q .B ++ act S r q .C ++ act S r q .D
  suffices h:(used S r q).length≤l.length by simpa [l,add_assoc] using h
  apply CapAD101.length_sub (hs.sublist (sub_choose _ _))
  intro a ha
  obtain ⟨_,e,he,h⟩ := (mem_choose _ _).mp ha
  simp only [l,List.mem_append]
  rcases h with rfl|rfl|rfl|rfl
  · exact .inl (.inl (.inl (slot_act pat.family he .A)))
  · exact .inl (.inl (.inr (slot_act pat.family he .B)))
  · exact .inl (.inr (slot_act pat.family he .C))
  · exact .inr (slot_act pat.family he .D)

theorem four_sq (a b c d:ℝ) :
    (a+b+c+d)^2≤4*(a^2+b^2+c^2+d^2) := by
  nlinarith [sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (a-d),
    sq_nonneg (b-c),sq_nonneg (b-d),sq_nonneg (c-d)]

theorem density (pat:Pattern S r q role x) (hs:S.Nodup)
    (h:Gauge (vol ℝ r) (profile ℝ S r q) g d) {J:ℕ}
    (hb:0<b) (hd:b≤d) (hJ:16/b^4≤(J:ℝ)) :
    (used S r q).length^2≤J*r.length := by
  let X := profile ℝ S r q
  have he : ((used S r q).length:ℝ) ≤ X .A + X .B + X .C + X .D := by
    dsimp only [X,profile]
    simp only [vol_cast]
    exact_mod_cast cover_acts pat hs
  have h1 := ((sq_le_sq₀ (by positivity) ((show (0:ℝ) ≤ (used S r q).length by positivity).trans he)).mpr he).trans
    (four_sq _ _ _ _)
  have h2 (j:Role) : b^4*(X j)^2 ≤ vol ℝ r :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb.le hd 4) (sq_nonneg _)).trans
      (active_mass h j)
  have h3 : b^4*((used S r q).length:ℝ)^2 ≤ 16*vol ℝ r := by
    have ha := mul_le_mul_of_nonneg_left h1 (show (0:ℝ)≤b^4 by positivity)
    linarith [h2 .A,h2 .B,h2 .C,h2 .D]
  have h4 := mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity : 0<b^4)).mp hJ) h.live.le
  have h5 : ((used S r q).length:ℝ)^2≤(J:ℝ)*(r.length:ℝ) := by
    apply le_of_mul_le_mul_left _ (show 0<b^4 by positivity)
    rw [←vol_cast r]
    calc _ ≤ 16*vol ℝ r := h3
      _ ≤ (J:ℝ)*b^4*vol ℝ r := h4
      _ = _ := by ring
  exact_mod_cast h5

theorem restore {u p:Four V} (h:Reorder u p) :
    ∀a,u.Uses a → p.Uses a := by
  intro a ha
  by_contra hb
  have hn := h.1
  unfold CapRoles101.Quad.Distinct at hn
  have nd : [a,p.a,p.b,p.c,p.d].Nodup := by
    unfold CapRoles101.Quad.Uses at hb
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]
    grind
  have contr : [a,p.a,p.b,p.c,p.d].length ≤ [u.a,u.b,u.c,u.d].length := by
    apply CapAD101.length_sub nd
    intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz ⊢
    rcases hz with rfl|hz
    · exact ha
    exact h.2 z hz
  simp at contr

theorem actual {Y:V→XYZ→ℝ} (real:FrameGraph s E Y) (thin:ThinLines s Y)
    (hs:S.Sublist s) (he:r.Sublist E) (ord:∀i∈r,Reorder (convert i) (q i))
    (pat:Pattern S r q role x) :
    FrameGraph (used S r q) r Y ∧ ThinLines (used S r q) Y := by
  have hu : (used S r q).Sublist s := (sub_choose _ _).trans hs
  refine ⟨real.restrict hu he ?_,thin.restrict (real.nv.sublist hu) hu.subset⟩
  intro e hi
  have hm := used_all pat.family e hi
  have inv := restore (ord e hi)
  have every (a:V) (ha:(convert e).Uses a) : a∈used S r q := by
    have hx := inv a ha
    rcases hx with rfl|rfl|rfl|rfl
    · exact hm.1
    · exact hm.2.1
    · exact hm.2.2.1
    · exact hm.2.2.2
  exact ⟨every e.a (.inl rfl),every e.b (.inr (.inl rfl)),
     every e.c (.inr (.inr (.inl rfl))),every e.d (.inr (.inr (.inr rfl)))⟩

structure Diagram (V:Type) where
  ids : List V
  marks : List (Quad V)
  Y : V→XYZ→ℝ
  real : FrameGraph ids marks Y
  thin : ThinLines ids Y
  quad : Quad V→Four V
  order : ∀ e∈marks,Reorder (convert e) (quad e)
  role : V→Role
  aligned : ∀ e∈marks,(quad e).Aligned role
  assigned : ∀ a∈ids,∃e∈marks,(quad e).Uses a
  x : V→ℂ
  y : V→ℂ
  inc : ∀ e∈marks,Incides x y (quad e)
  away : ∀ a∈ids,∀b∈ids,role a≠.D → role b≠.D → role a≠role b → x a≠x b
  inject : ∀ a∈ids,∀b∈ids,role a≠.D → role b≠.D → x a=x b → y a=y b → a=b
  dirs : ∀ a∈ids,∀b∈ids,role a=.D → role b=.D → y a=y b → a=b

theorem active_of (pat:Pattern S r q role x) {a:V} (ha:a∈used S r q) :
    a∈act S r q (role a) := by
  obtain ⟨_,e,he,h⟩ := (mem_choose _ _).mp ha
  obtain ⟨A,B,C,D⟩ := pat.aligned e he
  rcases h with rfl|rfl|rfl|rfl
  · rw [A]; exact slot_act pat.family he .A
  · rw [B]; exact slot_act pat.family he .B
  · rw [C]; exact slot_act pat.family he .C
  · rw [D]; exact slot_act pat.family he .D

def diagram {Y:V→XYZ→ℝ} (real:FrameGraph s E Y) (thin:ThinLines s Y)
    (π:Plane A ℝ) (hs:S.Sublist s) (he:r.Sublist E) (ord:∀i∈r,Reorder (convert i) (q i))
    (pat:Pattern S r q role x) (inc:∀ e∈r,Incides x y (q e))
    (inj:InjectiveLabels S r q x y) : Diagram V where
  ids := used S r q
  marks := r
  Y := Y
  real := (actual real thin hs he ord pat).1
  thin := (actual real thin hs he ord pat).2
  quad := q
  order := ord
  role := role
  aligned := pat.aligned
  assigned _ ha := ((mem_choose _ _).mp ha).2
  x := realize π ∘ x
  y := realize π ∘ y
  inc e h := realize_inc π (inc e h)
  away a ha b hb na nb ne eq := act_apart pat (active_of pat ha) (active_of pat hb)
    ne na nb (realize_inj π eq)
  inject := by
    intro a ha b hb na nb ex ey
    have hx : x a=x b := realize_inj π ex
    have hy : y a=y b := realize_inj π ey
    have h : role a=role b := by
      by_contra hne
      exact act_apart pat (active_of pat ha) (active_of pat hb) hne na nb hx
    exact inj (role a) a (active_of pat ha) b (by rw [h]; exact active_of pat hb)
       (by simp only [label,hx,hy])
  dirs := by
    intro a ha b hb na nb eq
    have hy : y a=y b := realize_inj π eq
    exact inj .D a (by rw [←na]; exact active_of pat ha) b (by rw [←nb]; exact active_of pat hb)
      (by simp [label,hy])

theorem mark_bound (pat:Pattern S r q role x) :
    r.length≤(used S r q).length^2 := by
  have H := pair_alloc (R:=ℝ) pat (List.Sublist.refl r)
    (show Role.A≠Role.B by decide)
    (fun _ he=>used_slot pat.family he .A) (fun _ he=>used_slot pat.family he .B)
  rw [vol_cast,vol_cast] at H
  rw [pow_two]
  exact_mod_cast H

def Avoid (V:Type) : Prop :=
  ∀ J:ℕ,∃N:ℕ,∀T:Diagram V,N≤T.ids.length → J*T.marks.length<T.ids.length^2

theorem reduce (h:Avoid V) : PhysicalAffine ℝ V := by
  have bound (b:ℝ) : ∃N:ℕ,∀ {A:Type} [Lean.Grind.Field A], Plane A ℝ →
      ∀ {s S:List V} {E r:List (Quad V)} {Y:V→XYZ→ℝ} {q:Quad V→Four V}
        {role:V→Role} {x y:V→A} {g d:ℝ}, FrameGraph s E Y → ThinLines s Y →
        S.Sublist s → r.Sublist E → (∀ e∈r,Reorder (convert e) (q e)) →
        Pattern S r q role x → (∀ e∈r,Incides x y (q e)) → InjectiveLabels S r q x y →
        Gauge (vol ℝ r) (profile ℝ S r q) g d → 0<b → b≤d → r.length≤N := by
    obtain ⟨J,hJ⟩ := exists_nat_gt (16/b^4)
    obtain ⟨N,hN⟩ := h J
    refine ⟨N^2,?_⟩
    intro A inst π s S E r Y q role x y g d real thin hs he ord pat inc inj hg hb hd
    have ha := density pat (real.nv.sublist hs) hg hb hd hJ.le
    have hz : (used S r q).length<N := by
      by_contra! hlt
      exact (not_lt_of_ge ha) (hN (diagram real thin π hs he ord pat inc inj) hlt)
    exact (mark_bound pat).trans (Nat.pow_le_pow_left hz.le 2)
  refine ⟨fun b => ((bound b).choose:ℝ),?_⟩
  intro s E Y real thin A inst π S r q role x y g d b hs he ord pat inc inj hg hb hd
  rw [vol_cast]
  exact Nat.cast_le.mpr ((bound b).choose_spec π real thin hs he ord pat inc inj hg hb hd)

theorem unbounded (h:¬PhysicalAffine ℝ V) :
    ∃J:ℕ,∀N:ℕ,∃T:Diagram V,N≤T.ids.length ∧ T.ids.length^2≤J*T.marks.length := by
  have hh : ¬Avoid V := mt reduce h
  unfold Avoid at hh
  push Not at hh
  exact hh
end
end CapPeriphery101
#print axioms CapPeriphery101.reduce
#print axioms CapPeriphery101.unbounded

