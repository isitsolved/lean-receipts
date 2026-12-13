import CapRectDominant101

/- The actual four labeled roles, with active supports on every
restriction. Counts use identities, not coordinate values. -/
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


def slot (q : I → Four V) (j : Role) (e : I) :=
  match j with
  | .A => (q e).a
  | .B => (q e).b
  | .C => (q e).c
  | .D => (q e).d

def act (s : List V) (E : List I) (q : I → Four V) (j : Role) :=
  choose s (fun a => ∃ e∈E, a=slot q j e)

def used (s : List V) (E : List I) (q : I → Four V) :=
  choose s (fun a => ∃ e∈E, (q e).Uses a)

theorem slot_uses (q : I → Four V) (e : I) (j : Role) : (q e).Uses (slot q j e) := by
  cases j <;> simp [CapRoles101.Quad.Uses,slot]

theorem slot_in (fam : Family s E q) (he : e∈E) (j : Role) : slot q j e∈s := by
  obtain ⟨a,b,c,d⟩ := fam.member _ he
  cases j <;> simp [slot,a,b,c,d]

theorem slot_act (fam : Family s E q) (he : e∈E) (j : Role) :
    slot q j e∈act s E q j :=
  (mem_choose _ _).mpr ⟨slot_in fam he j, e,he,rfl⟩

theorem act_pos (fam : Family s E q) (ne : E≠[]) (j : Role) :
    0<(act s E q j).length := by
  obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil _ ne
  exact List.length_pos_of_mem (slot_act fam he j)

theorem act_slot {a : V} (ha : a∈act s E q j) : ∃ e∈E, a=slot q j e :=
  ((mem_choose _ _).mp ha).2

theorem used_slot (fam : Family s E q) (he : e∈E) (j : Role) : slot q j e∈used s E q :=
  (mem_choose _ _).mpr ⟨slot_in fam he j, e,he,slot_uses _ _ _⟩

theorem used_all (fam : Family s E q) : ∀ e∈E, (q e).InList (used s E q) :=
  fun _ he => ⟨used_slot fam he .A,used_slot fam he .B,used_slot fam he .C,used_slot fam he .D⟩

theorem slot_role (pat : Pattern s E q role x) (he : e∈E) (j : Role) :
    role (slot q j e)=j := by
  obtain ⟨a,b,c,d⟩ := pat.aligned _ he
  cases j <;> simp [slot,a,b,c,d]

theorem act_role {a : V} (pat : Pattern s E q role x) (ha : a∈act s E q j) :
    role a=j := by
  obtain ⟨e,he,rfl⟩ := act_slot ha
  exact slot_role pat he j

theorem act_apart {a b : V} (pat : Pattern s E q role x)
    (ha : a∈act s E q j) (hb : b∈act s E q k)
    (hne : j≠k) (hj : j≠.D) (hk : k≠.D) : x a≠x b := by
  have fin (u) (hu : u≠.D) (z) (hz : z∈act s E q u) :
      CapAffineProject101.Finite E q z := by
    obtain ⟨e,he,rfl⟩ := act_slot hz
    exact ⟨e,he,by cases u <;> simp_all [slot]⟩
  intro he
  have h := pat.apart a b (fin _ hj _ ha) (fin _ hk _ hb) he
  rw [act_role pat ha,act_role pat hb] at h
  exact hne h

theorem pair_alloc (pat : Pattern s E q role x) (sub : r.Sublist E) (hne : j≠k)
    (ha : ∀ e∈r, slot q j e∈a) (hb : ∀ e∈r, slot q k e∈b) :
    vol R r≤vol R a*vol R b := by
  let tag := fun e => (slot q j e,slot q k e)
  have inj (e) (he : e∈r) (f) (hf : f∈r) (h : tag e=tag f) : e=f := by
    obtain ⟨hx,hy⟩ := Prod.mk.inj h
    have ne : slot q j e≠slot q k e := by
      intro hz
      have hh := slot_role pat (sub.subset he) j
      rw [hz,slot_role pat (sub.subset he) k] at hh
      exact hne hh.symm
    exact pat.family.unique e (sub.subset he) f (sub.subset hf) _ _ ne
      (slot_uses _ _ _) (slot_uses _ _ _) (hx.symm ▸ slot_uses _ _ _) (hy.symm ▸ slot_uses _ _ _)
  have hc := mass_inj r (cart a b) tag (fun _ => (1:R)) (fun _ => by grind)
    (pat.family.ids.sublist sub) (fun _ he => cart_mem (ha _ he) (hb _ he)) inj
  rwa [mass_one,cart_total] at hc

def profile (R : Type) [Field R] (s : List V) (E : List I) (q : I → Four V) (j : Role) :=
  vol R (act s E q j)

theorem profile_pair (pat : Pattern s E q role x) (hne : j≠k) :
    vol R E≤profile R s E q j*profile R s E q k :=
  pair_alloc pat (List.Sublist.refl E) hne (fun _ he => slot_act pat.family he j)
    (fun _ he => slot_act pat.family he k)

theorem repeat_of_large (hs : s.Nodup) (hn : 1<profile R s E q j) :
    CapLabels101.Repeats E (slot q j) := by
  apply Classical.byContradiction; intro h
  have le : (act s E q j).length≤1 := by
    have hd : (act s E q j).Nodup := hs.sublist (sub_choose _ _)
    by_cases emp : E=[]
    · have hh := CapAD101.length_sub (t:=[]) hd (by
        intro a ha
        obtain ⟨e,he,_⟩ := act_slot ha
        simp [emp] at he)
      simp at hh
      simp [hh]
    obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil _ emp
    apply CapAD101.length_sub (t:=[slot q j e]) hd
    intro a ha
    obtain ⟨f,hf,rfl⟩ := act_slot ha
    have heq : slot q j f=slot q j e := Classical.byContradiction
      (fun ne => h ⟨f,hf,e,he,ne⟩)
    exact List.mem_singleton.mpr heq
  have hu := cnt_mono (R:=R) le
  rw [cnt_succ,cnt_zero] at hu
  unfold profile vol at hn
  grind

theorem rich_of_large (hs : s.Nodup) (hn : ∀ j, 1<profile R s E q j) :
    CapLabels101.Rich E q :=
  ⟨repeat_of_large hs (hn .A),repeat_of_large hs (hn .B),
   repeat_of_large hs (hn .C),repeat_of_large hs (hn .D)⟩


def lineAt (q : I → Four V) (x y : V → F) (e : I) : F × F :=
  (y (q e).d,y (q e).a-y (q e).d*x (q e).a)

def through (x y : V → F) (j : Role) (z : F × F) (a : V) :=
  if j=.D then y a=z.1 else y a=z.1*x a+z.2

def block (s : List V) (E : List I) (q : I → Four V) (x y : V → F) (j : Role) :
    Slice (F × F) V :=
  ⟨act s E q j,fun z => choose (act s E q j) (through x y j z)⟩

def row (E : List I) (q : I → Four V) (x y : V → F) (z : F × F) :=
  choose E (fun e => lineAt q x y e=z)

theorem distinct_lines (E : List I) (q : I → Four V) (x y : V → F) :
    ∃ L : List (F × F), L.Nodup ∧ ∀ z, z∈L ↔ ∃ e∈E, lineAt q x y e=z := by
  induction E with
  | nil => exact ⟨[],by simp,by simp⟩
  | cons e E ih =>
    obtain ⟨L,nd,all⟩ := ih
    by_cases h : lineAt q x y e∈L
    · refine ⟨L,nd,?_⟩
      intro z
      rw [all]
      constructor
      · rintro ⟨i,hi,he⟩; exact ⟨i,List.mem_cons_of_mem e hi,he⟩
      rintro ⟨i,hi,rfl⟩
      rcases List.mem_cons.mp hi with rfl|hm
      · exact (all _).mp h
      exact ⟨_,hm,rfl⟩
    refine ⟨lineAt q x y e::L,List.nodup_cons.mpr ⟨h,nd⟩,?_⟩
    intro z
    rw [List.mem_cons,all]
    constructor
    · rintro (rfl|⟨i,hi,he⟩)
      · exact ⟨_,List.mem_cons_self,rfl⟩
      exact ⟨i,List.mem_cons_of_mem e hi,he⟩
    rintro ⟨i,hi,rfl⟩
    rcases List.mem_cons.mp hi with rfl|hm
    · exact Or.inl rfl
    exact Or.inr ⟨_,hm,rfl⟩

theorem passes (inc : CapAffineSplit101.Incides x y (q e)) (j : Role) :
    through x y j (lineAt q x y e) (slot q j e) := by
  obtain ⟨b,ha,hb,hc⟩ := inc
  cases j <;> simp [through,lineAt,slot] <;> grind

theorem through_finite {a : V} {z : F × F} (hj : j≠.D) (hz : through x y j z a) :
    y a=z.1*x a+z.2 := by rwa [through,if_neg hj] at hz

theorem block_packs (pat : Pattern s E q role x) (y : V → F) (L : List (F × F)) (ne : j≠k) :
    Packs L (block s E q x y j) (block s E q x y k) := by
  intro z _ w _ a haz haw b hbz hbw
  obtain ⟨ha,hz⟩ := (mem_choose _ _).mp haz
  obtain ⟨hb,hz'⟩ := (mem_choose _ _).mp hbz
  have hw := ((mem_choose _ _).mp haw).2
  have hw' := ((mem_choose _ _).mp hbw).2
  by_cases hj : j=.D
  · have hk : k≠.D := by grind
    have h₁ := through_finite hk hz'
    have h₂ := through_finite hk hw'
    rw [through,if_pos hj] at hz hw
    exact Prod.ext (by grind) (by grind)
  have h₁ := through_finite hj hz
  have h₂ := through_finite hj hw
  by_cases hk : k=.D
  · rw [through,if_pos hk] at hz' hw'
    exact Prod.ext (by grind) (by grind)
  have h₃ := through_finite hk hz'
  have h₄ := through_finite hk hw'
  have hn := act_apart pat ha hb ne hj hk
  exact Prod.ext (by grind) (by grind)

structure SliceData (s : List V) (E : List I) (q : I → Four V) (role : V → Role)
    (x y : V → F) (L : List (F × F)) : Prop where
  nd : s.Nodup
  pattern : Pattern s E q role x
  split : CapAffineSplit101.Split (used s E q) E q x y
  lineND : L.Nodup
  lines : ∀ z, z∈L ↔ ∃ e∈E, lineAt q x y e=z

variable {Z : List (F × F)} {h : F × F}

theorem SliceData.act_cell (sd : SliceData s E q role x y Z) (he : e∈E) (j : Role) :
    slot q j e∈(block s E q x y j).cell (lineAt q x y e) :=
  (mem_choose _ _).mpr ⟨slot_act sd.pattern.family he j,passes (sd.split.incident e he) j⟩

theorem SliceData.sound (sd : SliceData s E q role x y Z) (j : Role) :
    Sound Z (block s E q x y j) := by
  obtain ⟨e,he,_⟩ := sd.split.base
  refine ⟨act_pos sd.pattern.family (List.ne_nil_of_mem he) j,sd.nd.sublist (sub_choose _ _),
    fun _ _ => sub_choose _ _,?_⟩
  intro z hz
  obtain ⟨i,hi,rfl⟩ := (sd.lines _).mp hz
  exact List.length_pos_of_mem (sd.act_cell hi j)

theorem SliceData.row_act (sd : SliceData s E q role x y Z) (h : F × F) (j : Role) :
    act s (row E q x y h) q j⊆(block s E q x y j).cell h := by
  intro a ha
  obtain ⟨e,he,rfl⟩ := act_slot ha
  obtain ⟨he,eq⟩ := (mem_choose _ _).mp he
  rw [←eq]
  exact sd.act_cell he _

theorem SliceData.row_strict (sd : SliceData s E q role x y Z) (h : F × F) :
    (row E q x y h).length<E.length := by
  have sub : (row E q x y h).Sublist E := sub_choose _ _
  apply Nat.lt_of_le_of_ne sub.length_le
  intro heq
  have all (i : I) (hi : i∈E) : lineAt q x y i=h :=
    ((mem_choose _ _).mp (show i∈row E q x y h by rwa [sub.eq_of_length heq])).2
  obtain ⟨e,he,ha,_,_,hd⟩ := sd.split.base
  have h₀ : h=(0,0) := by rw [←all _ he]; simp only [lineAt,ha,hd]; exact Prod.ext rfl (by simp only;grind)
  obtain ⟨a,ha,hne⟩ := sd.split.varied
  obtain ⟨i,hi,huse⟩ := ((mem_choose _ _).mp ha).2
  have hx (j : Role) : y (slot q j i)=0 := by
    have hh := passes (sd.split.incident _ hi) j
    rw [all i hi,h₀,through] at hh
    split at hh <;> simp only at hh <;> grind
  rcases huse with rfl|rfl|rfl|rfl
  · exact hne (hx .A)
  · exact hne (hx .B)
  · exact hne (hx .C)
  exact hne (hx .D)


omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem row_vol (R : Type) [Field R] (L : List H) (E : List I) (f : I → H)
    (nd : L.Nodup) (ne : E.Nodup) :
    mass L (fun z => vol R (choose E (fun e => f e=z)))=
      vol R (choose E (fun e => f e∈L)) := by
  let A := fun z => choose E (fun e => f e=z)
  let B := choose E (fun e => f e∈L)
  have ha := unroll_nd (L:=L) (F:=A) nd (fun _ _ => ne.sublist (sub_choose _ _))
    (fun _ _ _ _ _ hx hy => (((mem_choose _ _).mp hx).2).symm.trans ((mem_choose _ _).mp hy).2)
  have hB : B.Nodup := ne.sublist (sub_choose _ _)
  have mem (i : I) : i∈L.flatMap A ↔ i∈B := by
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨z,hz,hi⟩
      obtain ⟨h₁,h₂⟩ := (mem_choose _ _).mp hi
      exact (mem_choose _ _).mpr ⟨h₁,by rwa [h₂]⟩
    intro hi
    obtain ⟨h₁,h₂⟩ := (mem_choose _ _).mp hi
    exact ⟨f i,h₂,(mem_choose _ _).mpr ⟨h₁,rfl⟩⟩
  have len := Nat.le_antisymm (CapAD101.length_sub ha (fun _ hi => (mem _).mp hi))
    (CapAD101.length_sub hB (fun _ hi => (mem _).mpr hi))
  have he := unroll L A (fun _ => (1:R))
  simp only [mass_one] at he
  change mass L (fun z => vol R (A z))=vol R B
  rw [←he]
  unfold vol
  rw [len]

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem SliceData.weight (R : Type) [Field R] (sd : SliceData s E q role x y Z) :
    mass Z (fun z => vol R (row E q x y z))=vol R E := by
  unfold row
  rw [row_vol _ _ _ _ sd.lineND sd.pattern.family.ids]
  have len := CapAD101.length_sub (t:=choose E (fun e => lineAt q x y e∈Z))
    sd.pattern.family.ids (fun e he => (mem_choose _ _).mpr ⟨he,(sd.lines _).mpr ⟨e,he,rfl⟩⟩)
  rw [(sub_choose E (fun e => lineAt q x y e∈Z)).eq_of_length
    (Nat.le_antisymm (sub_choose _ _).length_le len)]

end
end CapPacking101
#print axioms CapPacking101.profile_pair
#print axioms CapPacking101.block_packs
#print axioms CapPacking101.SliceData.row_strict
#print axioms CapPacking101.SliceData.weight
