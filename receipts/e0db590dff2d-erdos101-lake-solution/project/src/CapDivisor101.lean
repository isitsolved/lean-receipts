import CapPole101

namespace CapVal101
open Lean.Grind Classical CapAD101
noncomputable section
set_option maxHeartbeats 1600000
variable {F α ω : Type} [Field F]
   {P : List ω} {v : ω → Place F} {V : List α} {X : α → XYZ → F}
   {a b : α} {H : Nat}

theorem zperm {s t : List α} (hp : s.Perm t) (f : α → Int) : zsum s f = zsum t f := by
  induction hp with
  | nil => rfl
  | cons a _ ih => simp only [zsum_cons,ih]
  | swap a b s => simp only [zsum_cons]; omega
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem zcompare {s t : List α} (ns : s.Nodup) (nt : t.Nodup) {f : α → Int}
    (hs : ∀ a ∈ s, a ∉ t → f a = 0) (ht : ∀ a ∈ t, a ∉ s → 0 ≤ f a) :
    zsum s f ≤ zsum t f := by
  induction s generalizing t with
  | nil =>
    rw [zsum_nil,←zsum_zero t]
    exact zsum_mono fun x hx => ht x hx (by simp)
  | cons x s ih =>
    obtain ⟨hx,ns'⟩ := List.nodup_cons.mp ns
    rw [zsum_cons]
    by_cases hm : x ∈ t
    · rw [zperm (List.perm_cons_erase hm),zsum_cons]
      apply Int.add_le_add_left
      apply ih ns' (nt.erase _)
      · intro a ha hn
        have hne : a ≠ x := fun he => hx (he ▸ ha)
        exact hs _ (by simp [ha]) (fun ht' => hn ((List.mem_erase_of_ne hne).mpr ht'))
      · intro a ha hn
        have hne : a ≠ x := fun he => nt.not_mem_erase (he ▸ ha)
        exact ht _ (List.mem_of_mem_erase ha) (by simp [hne,hn])
    · rw [hs x (by simp) hm,Int.zero_add]
      exact ih ns' nt (fun a ha => hs _ (List.mem_cons_of_mem _ ha))
        (fun a ha hn => ht _ ha (by
          have hne : a ≠ x := fun he => hm (he ▸ ha)
          simp [hne,hn]))

theorem support_eq {s t : List α} (ns : s.Nodup) (nt : t.Nodup) {f : α → Int}
    (hs : ∀ a ∉ s, f a = 0) (ht : ∀ a ∉ t, f a = 0) : zsum s f = zsum t f :=
  Int.le_antisymm
    (zcompare ns nt (fun a _ => ht a) (fun a _ ha => by rw [hs a ha]; omega))
    (zcompare nt ns (fun a _ => hs a) (fun a _ ha => by rw [ht a ha]; omega))

theorem distinct_cover (s : List α) : ∃ t : List α, t.Nodup ∧ ∀ x ∈ s, x ∈ t := by
  induction s with
  | nil => exact ⟨[],by simp,by simp⟩
  | cons x s ih =>
    obtain ⟨t,ht,hc⟩ := ih
    by_cases h : x ∈ t
    · refine ⟨t,ht,?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact h
      · exact hc _ ha
    · refine ⟨x::t,List.nodup_cons.mpr ⟨h,ht⟩,?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · simp
      · exact List.mem_cons_of_mem _ (hc _ ha)

/-- Principal divisors: finite support and zero total order. No marked
configuration is involved in this hypothesis. -/
structure Divisors (v : ω → Place F) where
  supp : F → List ω
  nd : ∀ x, (supp x).Nodup
  off : ∀ x, x ≠ 0 → ∀ w ∉ supp x, (v w).ord x = 0
  principal : ∀ x, x ≠ 0 → zsum (supp x) (fun w => (v w).ord x) = 0

def regularAway (P : List ω) (v : ω → Place F) : Regular F where
  ok := fun x => ∀ w ∉ P, At (v w) x 0
  zero := fun _ _ => At.zero _ _
  one := fun _ _ => At.one _
  sub := fun hx hy w hw => (hx w hw).sub (hy w hw)
  mul := fun hx hy w hw => (hx w hw).mul (hy w hw)

theorem regular_bound (d : Divisors v) (np : P.Nodup)
    {x : F} (hr : (regularAway P v).ok x) (hx : x ≠ 0) :
    zsum P (fun w => (v w).ord x) ≤ 0 := by
  rw [←d.principal x hx]
  exact zcompare np (d.nd x) (fun w _ => d.off x hx w)
    (fun w _ hw => (hr w hw).resolve_left hx)

def coordList : List XYZ := [0,1,2]
theorem coord_mem (i : XYZ) : i ∈ coordList := by
  exact (show ∀ i : XYZ, i ∈ coordList by decide) i

def allScalars (V : List α) (X : α → XYZ → F) : List F :=
  V.flatMap (fun a => coordList.map (X a) ++ V.flatMap (fun b =>
    coordList.flatMap (fun i => coordList.map (fun j => wedge (X a) (X b) i j))))

def coordinateSupport (V : List α) (X : α → XYZ → F) (v : ω → Place F) (P : List ω) :=
  P.Nodup ∧ ∀ x ∈ allScalars V X, x ≠ 0 → ∀ w ∉ P, (v w).ord x = 0

theorem get_support (d : Divisors v) (V : List α) (X : α → XYZ → F) :
    ∃ P, coordinateSupport V X v P := by
  obtain ⟨s,ns,hs⟩ := distinct_cover ((allScalars V X).flatMap d.supp)
  exact ⟨s,ns,fun x hx hn w hw => d.off x hn w (fun hm =>
    hw (hs w (List.mem_flatMap.mpr ⟨x,hx,hm⟩)))⟩

theorem coordinateSupport.coord (s : coordinateSupport V X v P)
    (ha : a ∈ V) (i : XYZ) (hn : X a i ≠ 0) (w : ω) (hw : w ∉ P) :
    (v w).ord (X a i) = 0 :=
  s.2 _ (List.mem_flatMap.mpr ⟨a,ha,List.mem_append.mpr (Or.inl
    (List.mem_map.mpr ⟨i,coord_mem i,rfl⟩))⟩) hn w hw

theorem coordinateSupport.minor (s : coordinateSupport V X v P)
    (ha : a ∈ V) (hb : b ∈ V) (i j : XYZ) (hn : wedge (X a) (X b) i j ≠ 0)
    (w : ω) (hw : w ∉ P) : (v w).ord (wedge (X a) (X b) i j) = 0 :=
  s.2 _ (List.mem_flatMap.mpr ⟨a,ha,List.mem_append.mpr (Or.inr
    (List.mem_flatMap.mpr ⟨b,hb,List.mem_flatMap.mpr ⟨i,coord_mem i,
      List.mem_map.mpr ⟨j,coord_mem j,rfl⟩⟩⟩))⟩) hn w hw


theorem minimum_exists (w : Place F) (s : List F) (h : ∃ x ∈ s, x ≠ 0) :
    ∃ k : Int, (∃ x ∈ s, x ≠ 0 ∧ w.ord x = k) ∧ ∀ x ∈ s, At w x k := by
  induction s with
  | nil => simp at h
  | cons y s ih =>
    by_cases h' : ∃ x ∈ s, x ≠ 0
    · obtain ⟨k,⟨x,hx,hxn,he⟩,hm⟩ := ih h'
      by_cases hy : At w y k
      · refine ⟨k,⟨x,by simp [hx],hxn,he⟩,?_⟩
        intro a ha
        rcases List.mem_cons.mp ha with rfl|ha
        · exact hy
        · exact hm _ ha
      · have hne : y ≠ 0 := fun h0 => hy (Or.inl h0)
        have hlt : w.ord y ≤ k := Int.le_of_not_gt fun hh => hy (Or.inr (Int.le_of_lt hh))
        refine ⟨w.ord y,⟨y,by simp,hne,rfl⟩,?_⟩
        intro a ha
        rcases List.mem_cons.mp ha with rfl|ha
        · exact Or.inr (Int.le_refl _)
        · exact (hm _ ha).lower hlt
    · have hy : y ≠ 0 := by
        obtain ⟨a,ha,hne⟩ := h
        rcases List.mem_cons.mp ha with rfl|ha
        · exact hne
        · exact False.elim (h' ⟨a,ha,hne⟩)
      refine ⟨w.ord y,⟨y,by simp,hy,rfl⟩,?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact Or.inr (Int.le_refl _)
      · exact Or.inl (Classical.byContradiction fun hn => h' ⟨a,ha,hn⟩)

def minOrd (w : Place F) (s : List F) :=
  if h : ∃ x ∈ s, x ≠ 0 then Classical.choose (minimum_exists w s h) else 0

theorem minimum_spec (w : Place F) (s : List F) (h : ∃ x ∈ s, x ≠ 0) :
    (∃ x ∈ s, x ≠ 0 ∧ w.ord x = minOrd w s) ∧ ∀ x ∈ s, At w x (minOrd w s) := by
  rw [minOrd,dif_pos h]
  exact Classical.choose_spec (minimum_exists w s h)

def floorOrd (X : α → XYZ → F) (v : ω → Place F) (w : ω) (a : α) :=
  minOrd (v w) (coordList.map (X a))

def minors (X : α → XYZ → F) (a b : α) :=
  coordList.flatMap (fun i => coordList.map (fun j => wedge (X a) (X b) i j))

def distance (X : α → XYZ → F) (v : ω → Place F) (w : ω) (a b : α) :=
  if a=b then 0 else
    (minOrd (v w) (minors X a b) - floorOrd X v w a - floorOrd X v w b).toNat

structure DistinctPoints (V : List α) (X : α → XYZ → F) : Prop where
  nz : ∀ a ∈ V, ∃ i, X a i ≠ 0
  distinct : ∀ a ∈ V, ∀ b ∈ V, a ≠ b → ∃ i j, wedge (X a) (X b) i j ≠ 0

theorem coordinate_min (u : DistinctPoints V X) (ha : a ∈ V) (v : ω → Place F) (w : ω) :
    (∃ i, X a i ≠ 0 ∧ (v w).ord (X a i) = floorOrd X v w a) ∧
      ∀ i, At (v w) (X a i) (floorOrd X v w a) := by
  obtain ⟨i,hi⟩ := u.nz a ha
  obtain ⟨⟨z,hz,hn,he⟩,hm⟩ := minimum_spec (v w) (coordList.map (X a))
    ⟨X a i,List.mem_map.mpr ⟨i,coord_mem i,rfl⟩,hi⟩
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hz
  exact ⟨⟨j,hn,he⟩,fun k => hm _ (List.mem_map.mpr ⟨k,coord_mem k,rfl⟩)⟩

theorem minor_mem (X : α → XYZ → F) (a b : α) (i j : XYZ) :
    wedge (X a) (X b) i j ∈ minors X a b :=
  List.mem_flatMap.mpr ⟨i,coord_mem i,List.mem_map.mpr ⟨j,coord_mem j,rfl⟩⟩

theorem wedge_min (u : DistinctPoints V X) (ha : a ∈ V) (hb : b ∈ V) (hne : a ≠ b)
    (v : ω → Place F) (w : ω) :
    (∃ i j, wedge (X a) (X b) i j ≠ 0 ∧
      (v w).ord (wedge (X a) (X b) i j) =
        (distance X v w a b:Int)+floorOrd X v w a + floorOrd X v w b) ∧
    ∀ i j, At (v w) (wedge (X a) (X b) i j)
        ((distance X v w a b:Int)+floorOrd X v w a + floorOrd X v w b) := by
  obtain ⟨i,j,hij⟩ := u.distinct a ha b hb hne
  obtain ⟨⟨z,hz,hn,he⟩,hm⟩ := minimum_spec (v w) (minors X a b) ⟨_,minor_mem X a b i j,hij⟩
  obtain ⟨k,_,hk⟩ := List.mem_flatMap.mp hz
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp hk
  have la := (coordinate_min u ha v w).2
  have lb := (coordinate_min u hb v w).2
  have hw : At (v w) (wedge (X a) (X b) k l) (floorOrd X v w a + floorOrd X v w b) :=
    ((la k).mul (lb l)).sub ((la l).mul (lb k))
  have ht := hw.resolve_left hn
  rw [he] at ht
  have heq : (distance X v w a b:Int)+floorOrd X v w a + floorOrd X v w b =
      minOrd (v w) (minors X a b) := by
    rw [distance,if_neg hne,Int.toNat_of_nonneg (by omega)]
    omega
  rw [heq]
  exact ⟨⟨k,l,hn,he⟩,fun i j => hm _ (minor_mem X a b i j)⟩

theorem raw_points (d : Divisors v) (u : DistinctPoints V X)
    (s : coordinateSupport V X v P)
    (height : ∀ a ∈ V, -(H:Int) ≤ zsum P (fun w => floorOrd X v w a)) :
    Nonempty (Points V X P v (floorOrd X v) (distance X v) H) := by
  refine ⟨⟨regularAway P v,?_,fun _ => regular_bound d s.1,height,u.distinct,
    fun w _ a ha => (coordinate_min u ha v w).2,
    fun w _ a ha => (coordinate_min u ha v w).1,?_,?_,
    fun w _ a ha b hb hn => (wedge_min u ha hb hn v w).1⟩⟩
  · intro a ha i w hw
    by_cases hz : X a i = 0
    · exact Or.inl hz
    · exact Or.inr (by rw [s.coord ha i hz w hw]; omega)
  · intro w _ x _
    simp [distance]
  · intro w _ a ha b hb i j
    by_cases he : a = b
    · subst b
      exact Or.inl (by unfold wedge; grind)
    · exact (wedge_min u ha hb he v w).2 i j

theorem outside_floor (s : coordinateSupport V X v P) (u : DistinctPoints V X)
    (ha : a ∈ V) {w : ω} (hw : w ∉ P) : floorOrd X v w a = 0 := by
  obtain ⟨i,hn,he⟩ := (coordinate_min u ha v w).1
  exact he.symm.trans (s.coord ha i hn w hw)

theorem outside_distance (s : coordinateSupport V X v P) (u : DistinctPoints V X)
    (ha : a ∈ V) (hb : b ∈ V) {w : ω} (hw : w ∉ P) : distance X v w a b = 0 := by
  by_cases he : a = b
  · subst b; simp [distance]
  obtain ⟨i,j,hn,hg⟩ := (wedge_min u ha hb he v w).1
  rw [s.minor ha hb i j hn w hw,outside_floor s u ha hw,outside_floor s u hb hw] at hg
  omega

def chosen (d : Divisors v) (V : List α) (X : α → XYZ → F) :=
  Classical.choose (get_support d V X)

theorem chosen_support (d : Divisors v) (V : List α) (X : α → XYZ → F) :
    coordinateSupport V X v (chosen d V X) := Classical.choose_spec (get_support d V X)

def pointHeight (d : Divisors v) (V : List α) (X : α → XYZ → F) (a : α) :=
  (-(zsum (chosen d V X) (fun w => floorOrd X v w a))).toNat

def scalarHeight (d : Divisors v) (x : F) := height (d.supp x) v x

theorem full_scalar (d : Divisors v) {x : F} (hx : x ≠ 0)
    (np : P.Nodup) (off : ∀ w ∉ P, (v w).ord x = 0) :
    scalarHeight d x = height P v x := by
  unfold scalarHeight height
  apply Nat.le_antisymm
  · apply Int.ofNat_le.mp
    rw [mass_cast,mass_cast]
    exact Int.le_of_eq (support_eq (d.nd x) np (fun w hw => by simp [pole,d.off x hx w hw])
      (fun w hw => by simp [pole,off w hw]))
  · apply Int.ofNat_le.mp
    rw [mass_cast,mass_cast]
    exact Int.le_of_eq (support_eq np (d.nd x) (fun w hw => by simp [pole,off w hw])
      (fun w hw => by simp [pole,d.off x hx w hw]))

theorem chosen_points (d : Divisors v) (u : DistinctPoints V X)
    (hH : ∀ a ∈ V, pointHeight d V X a ≤ H) :
    Nonempty (Points V X (chosen d V X) v (floorOrd X v) (distance X v) H) := by
  apply raw_points d u (chosen_support d V X)
  intro a ha
  have h := hH a ha
  unfold pointHeight at h
  omega

theorem outside_gain (s : coordinateSupport V X v P) (u : DistinctPoints V X)
    {b c : α} (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V) (hbc : b ≠ c)
    {r t : F} (rel : ∀ i, X b i = r * X a i + t * X c i) :
    r ≠ 0 ∧ ∀ w ∉ P, (v w).ord r = 0 := by
  obtain ⟨i,j,hn⟩ := u.distinct b hb c hc hbc
  have he := gain_minor rel i j
  have hr : r ≠ 0 := by grind
  have hn' : wedge (X a) (X c) i j ≠ 0 := by grind
  refine ⟨hr,?_⟩
  intro w hw
  have h := s.minor hb hc i j hn w hw
  rw [he,(v w).prod _ _ hr hn',s.minor ha hc i j hn' w hw] at h
  omega

variable {E : List (Quad α)} {e : Quad α}

theorem ratio_full (d : Divisors v) (u : DistinctPoints V X)
    (hp : proper e) (hv : e.a ∈ V ∧ e.b ∈ V ∧ e.c ∈ V ∧ e.d ∈ V)
    {r : F} (he : AffineEdge X e r) :
    scalarHeight d r = height (chosen d V X) v r := by
  have hca : e.c ≠ e.a := by simp [proper] at hp; grind
  obtain ⟨hr,ho⟩ := outside_gain (chosen_support d V X) u hv.2.1 hv.2.2.1 hv.1 hca he.relation
  exact full_scalar d hr (chosen_support d V X).1 ho

theorem outside_walk (s : coordinateSupport V X v P) (u : DistinctPoints V X)
    (hp : ∀ e ∈ E, proper e)
    (hv : ∀ e ∈ E, e.a ∈ V ∧ e.b ∈ V ∧ e.c ∈ V ∧ e.d ∈ V)
    {z : F} {t : List (Quad α)} (walk : Walk X E a b z t) :
    z ≠ 0 ∧ ∀ w ∉ P, (v w).ord z = 0 := by
  induction walk with
  | nil => exact ⟨by grind,fun w _ => (v w).one⟩
  | @cons a b c _ r y z e _ hm hac hbc hg _ ih =>
    obtain ⟨ha,_,_⟩ := inner_data (hp e hm) (hv e hm) hac
    obtain ⟨hb,hc,hne⟩ := inner_data (hp e hm) (hv e hm) hbc
    obtain ⟨hr,ho⟩ := outside_gain s u ha hb hc hne hg
    refine ⟨by grind,?_⟩
    intro w hw
    rw [(v w).prod _ _ hr ih.1,ho _ hw,ih.2 _ hw,Int.zero_add]

theorem full_walk_bound (d : Divisors v) (u : DistinctPoints V X)
    (hH : ∀ a ∈ V, pointHeight d V X a ≤ H)
    (hp : ∀ e ∈ E, proper e)
    (hv : ∀ e ∈ E, e.a ∈ V ∧ e.b ∈ V ∧ e.c ∈ V ∧ e.d ∈ V)
    {z : F} {t : List (Quad α)} (walk : Walk X E a a z t)
    (B : Nat) (hb : ∀ e ∈ t, rangeCost (chosen d V X) (distance X v) e ≤ B) :
    scalarHeight d z ≤ t.length*B := by
  obtain ⟨p⟩ := chosen_points d u hH
  obtain ⟨hn,off⟩ := outside_walk (chosen_support d V X) u hp hv walk
  rw [full_scalar d hn (chosen_support d V X).1 off]
  exact short_gain p hp hv walk B hb


variable [IsCharP F 0] {M D : Nat}

/-- Global affine exclusion, with the actual height on the principal
divisor of each ratio, not a truncation to a prespecified set of places. -/
theorem base_affine_exclusion (d : Divisors v) (u : DistinctPoints V X)
    (hH : ∀ a ∈ V, pointHeight d V X a ≤ H)
    (di : DispersionInput V X E (chosen d V X) (distance X v) .complementary M D)
    (ratio : Quad α → F) (he : ∀ e ∈ E, AffineEdge X e (ratio e))
    (C q : Nat) (hq : 0 < q) (ht : 336*M*(2*C+1) ≤ D)
    (floorH : ∀ e ∈ E, q ≤ scalarHeight d (ratio e))
    (spec : E.length*H ≤ C*(q*E.length + mass E (fun e => scalarHeight d (ratio e)))) :
    False := by
  obtain ⟨p⟩ := chosen_points d u hH
  have hs := mass_congr (s:=E) (fun e h =>
    ratio_full d u (di.properE e h) (di.vertices e h) (he e h))
  rw [hs] at spec
  apply affine_exclusion p di ratio he C q hq ht _ spec
  intro e hm
  rw [←ratio_full d u (di.properE e hm) (di.vertices e hm) (he e hm)]
  exact floorH _ hm

/-- Every retained cycle has zero order at all places, including outside
the chosen finite support.  A regular function on a complete curve is
constant; the latter conclusion is factored out as the scalar 'kernel'. -/
theorem all_orders_delete (d : Divisors v) (u : DistinctPoints V X)
    (hH : ∀ a ∈ V, pointHeight d V X a ≤ H)
    (di : DispersionInput V X E (chosen d V X) (distance X v) .six M D)
    (C L : Nat) (hc : 0 < C) (ht : 336*M*((L+1)*C) ≤ D)
    (heightTransfer : E.length*H ≤ C*(E.length + totalCost .six (chosen d V X) (distance X v) E)) :
    L*(E.length - (keep E (chosen d V X) (distance X v)).length) ≤ E.length ∧
      ∀ {a : α} {z : F} {t}, Walk X (keep E (chosen d V X) (distance X v)) a a z t →
        z ≠ 0 ∧ ∀ w, (v w).ord z = 0 := by
  obtain ⟨p⟩ := chosen_points d u hH
  obtain ⟨hl,hw⟩ := homogeneous_delete p di C L hc ht heightTransfer
  refine ⟨hl,?_⟩
  intro a z t walk
  obtain ⟨hn,hord⟩ := hw walk
  refine ⟨hn,?_⟩
  intro w
  by_cases hmem : w ∈ chosen d V X
  · exact hord _ hmem
  · exact (outside_walk (chosen_support d V X) u
      (fun e h => di.properE e (List.mem_filter.mp h).1)
      (fun e h => di.vertices e (List.mem_filter.mp h).1) walk).2 _ hmem

theorem constant_cycles (d : Divisors v) (u : DistinctPoints V X)
    (hH : ∀ a ∈ V, pointHeight d V X a ≤ H)
    (di : DispersionInput V X E (chosen d V X) (distance X v) .six M D)
    (C L : Nat) (hc : 0 < C) (ht : 336*M*((L+1)*C) ≤ D)
    (heightTransfer : E.length*H ≤ C*(E.length + totalCost .six (chosen d V X) (distance X v) E))
    (isConstant : F → Prop)
    (kernel : ∀ z : F, z ≠ 0 → (∀ w, (v w).ord z = 0) → isConstant z) :
    ∃ S : List (Quad α), S.Sublist E ∧ L*(E.length-S.length) ≤ E.length ∧
      ∀ {a : α} {z : F} {t}, Walk X S a a z t → isConstant z := by
  obtain ⟨hl,hw⟩ := all_orders_delete d u hH di C L hc ht heightTransfer
  exact ⟨keep E (chosen d V X) (distance X v),List.filter_sublist,hl,
      fun walk => kernel _ (hw walk).1 (hw walk).2⟩

end
end CapVal101
#print axioms CapVal101.raw_points
#print axioms CapVal101.all_orders_delete
#print axioms CapVal101.constant_cycles
#print axioms CapVal101.base_affine_exclusion
#print axioms CapVal101.full_walk_bound
