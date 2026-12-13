import CapRich101

/-!
# Inter-role atoms are actual pairs of the original carrier IDs

Coincident intersections are not merged. The six pair families are
disjoint on identities, but a single genuine designated mark contributes
one distinct identity to each of them.
-/
namespace CapPairs101
open Lean.Grind CapChart101 CapRoles101 CapRank101 CapBinary101 CapWide101
  CapAnchors101 CapProjection101 CapGaps101 CapRecords101 CapTrace101
  CapShell101 CapRich101

variable {V I : Type} {s : List V} {l : List I} {q : I → Quad V}

def slot (i : Role) (u : Quad V) : V :=
  match i with
  | .A => u.a
  | .B => u.b
  | .C => u.c
  | .D => u.d

def Before (i j : Role) :=
  match i,j with
  | .A,.B | .A,.C | .A,.D | .B,.C | .B,.D | .C,.D => True
  | _,_ => False

theorem used (i : Role) (u : Quad V) : u.Uses (slot i u) := by
  cases i <;> simp [Quad.Uses,slot]

theorem distinct {i j : Role} (hb : Before i j) : i ≠ j := by
  cases i <;> cases j <;> simp [Before] at *

theorem map_ids {A B : Type} {l : List A} {f : A → B} (hd : l.Nodup)
    (h : ∀ a ∈ l, ∀ b ∈ l, f a=f b → a=b) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hd
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih hd.2 (fun x hx y hy => h x (List.mem_cons_of_mem _ hx) y
      (List.mem_cons_of_mem _ hy))⟩
    intro hh
    obtain ⟨b,hb,he⟩ := List.mem_map.mp hh
    have he' := h b (List.mem_cons_of_mem _ hb) a List.mem_cons_self he
    exact hd.1 (he' ▸ hb)

theorem cart_ids {t : List V} (hs : s.Nodup) (ht : t.Nodup) : (cart s t).Nodup := by
  induction t with
  | nil => simp [cart]
  | cons v t ih =>
    rw [List.nodup_cons] at ht
    change (s.map (fun x => (x,v)) ++ cart s t).Nodup
    rw [List.nodup_append]
    refine ⟨map_ids hs (fun _ _ _ _ he => congrArg Prod.fst he),ih ht.2,?_⟩
    intro a ha b hb he
    obtain ⟨x,_,h₁⟩ := List.mem_map.mp ha
    obtain ⟨y,hy,h₂⟩ := List.mem_flatMap.mp hb
    obtain ⟨z,_,h₃⟩ := List.mem_map.mp h₂
    have hv : y=v := congrArg Prod.snd (h₃.trans (he.symm.trans h₁.symm))
    exact ht.1 (hv ▸ hy)

theorem cart_len (s t : List V) : (cart s t).length=s.length*t.length := by
  induction t with
  | nil => simp [cart]
  | cons v t ih =>
    change (s.map (fun x => (x,v)) ++ cart s t).length=s.length*(t.length+1)
    rw [List.length_append,List.length_map,ih,Nat.mul_succ,Nat.add_comm]

variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R] {η F : R} {z : Quad R}
  {X Y : V → R} {w : I → R×R} {i j : Role}

structure Frame (s : List V) (l : List I) (q : I → Quad V) (X Y : V → R)
    (w : I → R×R) (η : R) (z : Quad R) : Prop where
  data : Data s l q X Y
  physical : Physical s l q X Y w η
  width : 0 < η
  apart : Apart η z
  band : ∀ e ∈ l, Around η X z (q e) ∧ Separation (8*η) X (q e)

def Band (η : R) (z : Quad R) (X : V → R) (i : Role) (v : V) :=
  Box 1 (X v) ∧ Box η (X v-slot i z)

def Family (η : R) (z : Quad R) (X : V → R) (i j : Role) (p : V×V) :=
  Band η z X i p.1 ∧ Band η z X j p.2

def Cross (η : R) (z : Quad R) (X : V → R) (p : V×V) :=
  ∃ i j, Before i j ∧ Family η z X i j p

theorem band_sep (ha : Apart η z) (_hη : 0 < η)
    {a b : V} (hi : Band η z X i a) (hj : Band η z X j b) (hn : i ≠ j) :
    ¬Box (4*η) (X a-X b) := by
  have h : ¬Box (6*η) (slot i z-slot j z) := by
    unfold Apart separated at ha
    cases i <;> cases j <;> simp [slot] at * <;> unfold Box at ha ⊢ <;> grind
  unfold Band Box at hi hj
  unfold Box at h ⊢
  grind

theorem band_unique (ha : Apart η z) (hη : 0 < η)
    {a : V} (hi : Band η z X i a) (hj : Band η z X j a) : i=j := by
  apply Classical.byContradiction
  intro hn
  exact band_sep ha hη hi hj hn (by unfold Box; grind)

theorem family_unique (ha : Apart η z) (hη : 0 < η) {p : V×V} {i' j' : Role}
    (h : Family η z X i j p) (h' : Family η z X i' j' p) : i=i' ∧ j=j' :=
  ⟨band_unique ha hη h.1 h'.1,band_unique ha hη h.2 h'.2⟩

theorem slope_ne (ha : Apart η z) (hη : 0 < η) {p : V×V}
    (h : Cross η z X p) : X p.1 ≠ X p.2 := by
  obtain ⟨i,j,hb,hi,hj⟩ := h
  intro he
  exact band_sep ha hη hi hj (distinct hb) (by unfold Box; grind)

def point (X Y : V → R) (p : V×V) : R×R :=
  let m := (Y p.1-Y p.2)/(X p.1-X p.2)
  (m,Y p.1-m*X p.1)

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem point_hits {p : V×V} (hs : X p.1 ≠ X p.2) :
    Touch X Y (point X Y p) p.1 ∧ Touch X Y (point X Y p) p.2 := by
  have he := Field.div_mul_cancel (x := Y p.1-Y p.2) (by grind : X p.1-X p.2 ≠ 0)
  unfold Touch point
  grind

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem point_unique {p : V×V} {u : R×R} (hs : X p.1 ≠ X p.2)
    (ha : Touch X Y u p.1) (hb : Touch X Y u p.2) : point X Y p=u := by
  obtain ⟨h₁,h₂⟩ := point_hits (Y := Y) hs
  unfold Touch at *
  have h₃ : ((point X Y p).1-u.1)*(X p.1-X p.2)=0 := by grind
  have h₄ := Field.mul_inv_cancel (by grind : X p.1-X p.2 ≠ 0)
  have h₅ := congrArg (fun x => x*(X p.1-X p.2)⁻¹) h₃
  have he : (point X Y p).1=u.1 := by grind
  rw [he] at h₁
  exact Prod.ext he (by grind)

def markPair (q : I → Quad V) (i j : Role) (e : I) :=
  (slot i (q e), slot j (q e))

omit [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem Frame.band_slot (fr : Frame s l q X Y w η z) {e : I} (he : e ∈ l) (i : Role) :
    Band η z X i (slot i (q e)) := by
  obtain ⟨ha,hs⟩ := fr.band e he
  refine ⟨hs.1 _ (used i _),?_⟩
  unfold Around at ha
  cases i <;> simp [slot] <;> grind

theorem Frame.mark_point (fr : Frame s l q X Y w η z) (hb : Before i j) {e : I} (he : e ∈ l) :
    Cross η z X (markPair q i j e) ∧ point X Y (markPair q i j e)=w e := by
  have hc : Cross η z X (markPair q i j e) :=
    ⟨i,j,hb,fr.band_slot he i,fr.band_slot he j⟩
  have touch (a : Role) : Touch X Y (w e) (slot a (q e)) :=
    (fr.physical.exactHits e he _ (fr.data.mem he (used a _))).mpr (used a _)
  exact ⟨hc,point_unique (slope_ne fr.apart fr.width hc) (touch i) (touch j)⟩

theorem Frame.mark_ids (fr : Frame s l q X Y w η z) (hb : Before i j)
    {r : List I} (hr : r.Sublist l) : (r.map (markPair q i j)).Nodup := by
  apply map_ids (fr.data.edges.sublist hr)
  intro a ha b hb' he
  have h₁ := hr.subset ha
  have h₂ := hr.subset hb'
  apply fr.physical.ids a h₁ b h₂
  rw [← (fr.mark_point hb h₁).2,← (fr.mark_point hb h₂).2,he]

noncomputable def atoms (s : List V) (η : R) (z : Quad R) (X : V → R) : List (V×V) :=
  choose (cart s s) (Cross η z X)

noncomputable def inRegion (s : List V) (η : R) (z : Quad R) (X Y : V → R)
    (B : R×R → Prop) : List (V×V) :=
  choose (atoms s η z X) (fun p => B (point X Y p))

noncomputable def pairs (s : List V) (η : R) (z : Quad R) (X Y : V → R)
    (B : R×R → Prop) (i j : Role) : List (V×V) :=
  choose (inRegion s η z X Y B) (Family η z X i j)

variable {B C : R×R → Prop} {P : Packet V I R} {m D d : Nat}

omit [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem atoms_mem {p : V×V} :
    p ∈ atoms s η z X ↔ p.1 ∈ s ∧ p.2 ∈ s ∧ Cross η z X p := by
  rw [atoms,mem_choose]
  constructor
  · exact fun h => ⟨(cart_members h.1).1,(cart_members h.1).2,h.2⟩
  · exact fun h => ⟨cart_mem h.1 h.2.1,h.2.2⟩

omit [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem atom_bound (s : List V) (η : R) (z : Quad R) (X : V → R) :
    (atoms s η z X).length ≤ s.length*s.length := by
  rw [← cart_len]
  exact (sub_choose _ _).length_le

omit [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem atom_ids (hs : s.Nodup) (η : R) (z : Quad R) (X : V → R) :
    (atoms s η z X).Nodup := (cart_ids hs hs).sublist (sub_choose _ _)

omit [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem region_mono (hs : s.Nodup) (η : R) (z : Quad R) (X Y : V → R)
    (h : ∀ u, B u → C u) : (inRegion s η z X Y B).length ≤ (inRegion s η z X Y C).length := by
  have hn : (inRegion s η z X Y B).Nodup := (atom_ids hs η z X).sublist (sub_choose _ _)
  apply hn.length_le_of_subset
  intro p hp
  unfold inRegion at *
  rw [mem_choose] at hp ⊢
  exact ⟨hp.1,h _ hp.2⟩

theorem Frame.room_pairs (fr : Frame s l q X Y w η z) (hr : Ready s l X Y w F D d m P)
    (ht : ∀ u, B u → P.room u) :
    inRegion s η z X Y B ⊆ cart P.lines P.lines := by
  intro p hp
  unfold inRegion at hp
  rw [mem_choose,atoms_mem] at hp
  obtain ⟨⟨h₁,h₂,h₃⟩,h₄⟩ := hp
  have h₅ := hr.meets _ (ht _ h₄)
  have h₆ := point_hits (Y := Y) (slope_ne fr.apart fr.width h₃)
  exact cart_mem (h₅ _ h₁ h₆.1) (h₅ _ h₂ h₆.2)

theorem Frame.upper (fr : Frame s l q X Y w η z) (hr : Ready s l X Y w F D d m P)
    (ht : ∀ u, B u → P.room u) :
    (inRegion s η z X Y B).length ≤ P.lines.length*P.lines.length := by
  have hn : (inRegion s η z X Y B).Nodup :=
    (atom_ids fr.data.vertices η z X).sublist (sub_choose _ _)
  rw [← cart_len]
  exact hn.length_le_of_subset (fr.room_pairs hr ht)

theorem Frame.lower (fr : Frame s l q X Y w η z) (hb : Before i j)
    {r : List I} (hr : r.Sublist l) (h : ∀ e ∈ r, B (w e)) :
    r.length ≤ (pairs s η z X Y B i j).length := by
  have hsub : r.map (markPair q i j) ⊆ pairs s η z X Y B i j := by
    intro p hp
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
    have hl := hr.subset he
    have hv (a : Role) := fr.data.mem hl (used a _)
    obtain ⟨hc,hm⟩ := fr.mark_point hb hl
    unfold pairs inRegion
    rw [mem_choose,mem_choose,atoms_mem,hm]
    exact ⟨⟨⟨hv i,hv j,hc⟩,h e he⟩,fr.band_slot hl i,fr.band_slot hl j⟩
  have hn := (fr.mark_ids hb hr).length_le_of_subset hsub
  rw [List.length_map] at hn
  exact hn

def Captures (w : I → R×R) (B : R×R → Prop) (P : Packet V I R) :=
  (∀ e ∈ P.inner, B (w e)) ∧ (∀ e ∈ P.outer, B (w e)) ∧ (∀ u, B u → P.room u)

noncomputable def occupancy (s : List V) (η : R) (z : Quad R) (X Y : V → R)
    (B : R×R → Prop) : Nat := (inRegion s η z X Y B).length

structure Bounds (s : List V) (η : R) (z : Quad R) (X Y : V → R)
    (B : R×R → Prop) (D d m : Nat) (P : Packet V I R) : Prop where
  upper : occupancy s η z X Y B ≤ 256*m*m
  lower : m*m ≤ 12*D*d*occupancy s η z X Y B
  pay : P.slice.length ≤ d*occupancy s η z X Y B
  cores : occupancy s η z X Y B ≤ 3072*D*d*P.inner.length ∧
    occupancy s η z X Y B ≤ 3072*D*d*P.outer.length
  six : ∀ i j, Before i j →
    P.inner.length ≤ (pairs s η z X Y B i j).length ∧
    P.outer.length ≤ (pairs s η z X Y B i j).length ∧
    occupancy s η z X Y B ≤ 3072*D*d*(pairs s η z X Y B i j).length

theorem Frame.bounds (fr : Frame s l q X Y w η z) (hr : Ready s l X Y w F D d m P)
    (ht : Captures w B P) : Bounds s η z X Y B D d m P := by
  have hu := Nat.le_trans (fr.upper hr ht.2.2) (Nat.mul_self_le_mul_self hr.conflict)
  have h₁ : occupancy s η z X Y B ≤ 256*m*m := by unfold occupancy; grind
  have h₂ : occupancy s η z X Y B ≤ 3072*D*P.slice.length := by
    have := Nat.mul_le_mul_left 256 hr.rich
    grind
  have hnear := Nat.le_trans h₂ (Nat.mul_le_mul_left (3072*D) hr.nearMass)
  have hfar := Nat.le_trans h₂ (Nat.mul_le_mul_left (3072*D) hr.farMass)
  rw [← Nat.mul_assoc] at hnear hfar
  have hv (i j : Role) (hb : Before i j) :=
    fr.lower hb (hr.data.inner.trans hr.records) ht.1
  have hw (i j : Role) (hb : Before i j) :=
    fr.lower hb (hr.data.outer.trans hr.records) ht.2.1
  have h₃ : P.inner.length ≤ occupancy s η z X Y B := Nat.le_trans
    (hv .A .B True.intro) (sub_choose _ _).length_le
  have hpay := Nat.le_trans hr.nearMass (Nat.mul_le_mul_left d h₃)
  have hlow := Nat.le_trans hr.rich (Nat.mul_le_mul_left (12*D) hpay)
  rw [← Nat.mul_assoc] at hlow
  exact ⟨h₁,hlow,hpay,⟨hnear,hfar⟩,fun i j hb =>
    ⟨hv i j hb,hw i j hb,Nat.le_trans hnear (Nat.mul_le_mul_left _ (hv i j hb))⟩⟩

end CapPairs101

#print axioms CapPairs101.band_sep
#print axioms CapPairs101.band_unique
#print axioms CapPairs101.point_hits
#print axioms CapPairs101.point_unique
#print axioms CapPairs101.Frame.mark_point
#print axioms CapPairs101.Frame.mark_ids
#print axioms CapPairs101.atom_bound
#print axioms CapPairs101.atom_ids
#print axioms CapPairs101.region_mono
#print axioms CapPairs101.Frame.room_pairs
#print axioms CapPairs101.Frame.upper
#print axioms CapPairs101.Frame.lower
#print axioms CapPairs101.Frame.bounds
