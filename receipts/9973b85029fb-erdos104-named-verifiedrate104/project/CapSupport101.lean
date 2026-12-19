import CapPlaced101

/-!
# Finite support of all genuinely splitting nodes of the three grids

Coincident atom locations are allowed and their full list of identifiers is
retained. Below a common finite depth, every nonempty square passes precisely
that list, in order, to one child; the other children's occupancies are empty.
-/

namespace CapSupport101
open Lean.Grind CapRoles101 CapRank101 CapBinary101 CapWide101
  CapAnchors101 CapProjection101 CapGaps101 CapRecords101 CapTrace101
  CapShell101 CapRich101 CapShift101 CapPlaced101

variable {H R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

variable {a b c : Tag} {n : Nat}

def levels : Nat → List Tag
  | 0 => topTags
  | k+1 => (levels k).flatMap children

def forestTags : Nat → List Tag
  | 0 => []
  | k+1 => forestTags k ++ levels k

theorem topTags_iff (a : Tag) : a ∈ topTags ↔ a.2.length=0 := by
  obtain ⟨g,p⟩ := a
  have h : g=0 ∨ g=1 ∨ g=2 := by omega
  rcases h with h|h|h <;> subst g <;> simp [topTags]

theorem extend_injective {d e : Digit} (h : extend a d=extend b e) :
    a=b ∧ d=e := by
  have hx : a.1=b.1 := by simpa [extend] using congrArg Prod.fst h
  have hy : a.2++[d]=b.2++[e] := congrArg Prod.snd h
  exact ⟨Prod.ext hx (List.append_inj_left' hy rfl),
    by simpa using List.append_inj_right' hy rfl⟩

theorem parent_unique (h : c ∈ children a) (h' : c ∈ children b) : a=b := by
  obtain ⟨_,_,he⟩ := List.mem_map.mp h
  obtain ⟨_,_,he'⟩ := List.mem_map.mp h'
  exact (extend_injective (he.trans he'.symm)).1

theorem parent_of_depth (h : a.2.length=n+1) :
    ∃ b, b.2.length=n ∧ a ∈ children b := by
  cases he : a.2.reverse with
  | nil =>
    have hs : a.2=[] := by simpa using congrArg List.reverse he
    simp [hs] at h
  | cons d p =>
    have hs : a.2=p.reverse++[d] := by simpa using congrArg List.reverse he
    rw [hs,List.length_append] at h
    refine ⟨(a.1,p.reverse),by simpa using h,?_⟩
    exact List.mem_map.mpr ⟨d,digits_all d,Prod.ext rfl hs.symm⟩

theorem mem_levels (a : Tag) (n : Nat) : a ∈ levels n ↔ a.2.length=n := by
  induction n generalizing a with
  | zero => exact topTags_iff a
  | succ n ih =>
    rw [levels,List.mem_flatMap]
    constructor
    · rintro ⟨b,hb,he⟩
      rw [children_depth he,(ih b).mp hb]
    · intro hl
      obtain ⟨b,hb,he⟩ := parent_of_depth hl
      exact ⟨b,(ih b).mpr hb,he⟩

theorem mem_forestTags (a : Tag) (n : Nat) : a ∈ forestTags n ↔ a.2.length<n := by
  induction n with
  | zero => simp [forestTags]
  | succ n ih => rw [forestTags,List.mem_append,ih,mem_levels]; omega

theorem children_nodup (a : Tag) : (children a).Nodup := by
  unfold children
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
  exact digits_nodup.imp (fun h he => h (extend_injective he).2)

theorem levels_nodup (n : Nat) : (levels n).Nodup := by
  induction n with
  | zero => simp [levels,topTags]
  | succ n ih =>
    rw [levels,List.nodup_iff_pairwise_ne,List.pairwise_flatMap]
    refine ⟨fun a _ => children_nodup a,ih.imp ?_⟩
    intro a b hab x hx y hy he
    subst y
    exact hab (parent_unique hx hy)

theorem forestTags_nodup (n : Nat) : (forestTags n).Nodup := by
  induction n with
  | zero => simp [forestTags]
  | succ n ih =>
    rw [forestTags,List.nodup_append]
    refine ⟨ih,levels_nodup n,?_⟩
    intro a ha b hb he
    subst b
    rw [mem_forestTags] at ha
    rw [mem_levels] at hb
    omega

variable {J : R} {atoms : List H} {point : H → R×R}

noncomputable def atTag (J : R) (atoms : List H) (point : H → R×R) (a : Tag) : List H :=
  choose atoms (fun p => Half (tile J 0 a) (point p))

omit [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem mem_atTag {e : H} :
    e ∈ atTag J atoms point a ↔ e ∈ atoms ∧ Half (tile J 0 a) (point e) :=
  mem_choose _ _

omit [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem atTag_length (J : R) (atoms : List H) (point : H → R×R) (a : Tag) :
    (atTag J atoms point a).length ≤ atoms.length :=
  (sub_choose _ _).length_le

theorem atTag_of_nest (J : R) (atoms : List H) (point : H → R×R)
    (h : Nest a b) :
    atTag J (atTag J atoms point a) point b = atTag J atoms point b :=
  restrict atoms _ _ (fun _ _ he => h.half he)

theorem atTag_sublist (J : R) (atoms : List H) (point : H → R×R)
    (h : Nest a b) :
    (atTag J atoms point b).Sublist (atTag J atoms point a) := by
  rw [← atTag_of_nest J atoms point h]
  exact sub_choose _ _

theorem atTag_mono (J : R) (atoms : List H) (point : H → R×R)
    (h : Nest a b) :
    (atTag J atoms point b).length ≤ (atTag J atoms point a).length :=
  (atTag_sublist J atoms point h).length_le

theorem width_antitone {s : R} (hs : 0 < s) {k l : Nat} (h : k ≤ l) :
    width s l ≤ width s k := by
  induction l with
  | zero =>
    have hk : k=0 := by omega
    subst k
    grind
  | succ l ih =>
    by_cases hl : k ≤ l
    · have := ih hl
      have := width_pos hs l
      have := halve (width s l)
      rw [width]
      grind
    · have he : k=l+1 := by omega
      rw [he]
      grind

theorem small_width (hJ : 0 < J) (ha : Accumulates R) (s : List (H × H))
    (point : H → R×R) :
    ∃ n, ∀ k ≥ n, ∀ p ∈ s, point p.1 ≠ point p.2 →
      width (6*J) k < dist (point p.1) (point p.2) := by
  induction s with
  | nil => exact ⟨0,by simp⟩
  | cons p s ih =>
    obtain ⟨n,hn⟩ := ih
    by_cases hp : point p.1 = point p.2
    · refine ⟨n,?_⟩
      intro k hk
      exact List.forall_mem_cons.mpr ⟨fun h => False.elim (h hp),hn k hk⟩
    have hd : 0 < dist (point p.1) (point p.2) := by
      apply Classical.byContradiction; intro h
      exact hp (dist_zero (by grind))
    obtain ⟨m,hm⟩ := shrink (s := 6*J) ha hd
    refine ⟨n+m,?_⟩
    intro k hk
    rw [List.forall_mem_cons]
    refine ⟨?_,hn k (by omega)⟩
    intro _
    have := width_antitone (by grind : 0 < 6*J) (by omega : m ≤ k)
    grind

theorem cutoff (hJ : 0 < J) (ha : Accumulates R) (atoms : List H) (point : H → R×R) :
    ∃ n, ∀ a : Tag, n ≤ a.2.length →
      ∀ e ∈ atTag J atoms point a, ∀ f ∈ atTag J atoms point a, point e=point f := by
  obtain ⟨n,hn⟩ := small_width hJ ha (cart atoms atoms) point
  refine ⟨n,?_⟩
  intro a ha' e he f hf
  obtain ⟨he',heh⟩ := mem_atTag.mp he
  obtain ⟨hf',hfh⟩ := mem_atTag.mp hf
  apply Classical.byContradiction; intro hne
  have h₁ : width (6*J) a.2.length < dist (point e) (point f) :=
    hn _ ha' (e,f) (cart_mem he' hf') hne
  have h₂ := (dist_le _ _ _).mpr (closed_distance heh.closed hfh.closed)
  unfold tile at h₂
  rw [down_width] at h₂
  change dist (point e) (point f) ≤ width (6*J) a.2.length at h₂
  grind

theorem half_sibling {z : R×R} (hb : b ∈ children a) (hc : c ∈ children a)
    (hy : Half (tile J 0 b) z) (hz : Half (tile J 0 c) z) : b=c := by
  obtain ⟨d,_,hd⟩ := List.mem_map.mp hb
  obtain ⟨e,_,he⟩ := List.mem_map.mp hc
  rw [← hd,tile_extend] at hy
  rw [← he,tile_extend] at hz
  rw [← hd,← he,single_child hy hz]

omit [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem all_atTag (h : ∀ e ∈ atoms, Half (tile J 0 a) (point e)) :
    atTag J atoms point a=atoms := by
  classical
  unfold atTag choose
  rw [List.filter_eq_self]
  exact fun e he => decide_eq_true (h e he)

omit [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem none_atTag (h : ∀ e ∈ atoms, ¬Half (tile J 0 a) (point e)) :
    atTag J atoms point a=[] := by
  classical
  unfold atTag choose
  rw [List.filter_eq_nil_iff]
  exact fun e he hh => h e he (of_decide_eq_true hh)

theorem single_active (h : 0 < (atTag J atoms point a).length)
    (heq : ∀ e ∈ atTag J atoms point a, ∀ f ∈ atTag J atoms point a, point e=point f) :
    ∃ b ∈ children a, atTag J atoms point b=atTag J atoms point a ∧
      ∀ c ∈ children a, c≠b → atTag J atoms point c=[] := by
  obtain ⟨e,he⟩ := List.exists_mem_of_length_pos h
  obtain ⟨d,hd⟩ := child_at (mem_atTag.mp he).2
  let b := extend a d
  have hb : b ∈ children a := List.mem_map.mpr ⟨d,digits_all d,rfl⟩
  have hbe : Half (tile J 0 b) (point e) := by unfold b; rw [tile_extend]; exact hd
  refine ⟨b,hb,?_,?_⟩
  · rw [← atTag_of_nest J atoms point (children_nest hb)]
    apply all_atTag
    intro f hf
    rw [heq f hf e he]
    exact hbe
  · intro c hc hne
    rw [← atTag_of_nest J atoms point (children_nest hc)]
    apply none_atTag
    intro f hf hh
    rw [heq f hf e he] at hh
    exact hne (half_sibling hc hb hh hbe)

theorem finite_support (hJ : 0 < J) (ha : Accumulates R)
    (atoms : List H) (point : H → R×R) :
    ∃ n, ∀ a : Tag, a ∉ forestTags n →
      (atTag J atoms point a=[] ∧ ∀ b ∈ children a, atTag J atoms point b=[]) ∨
      ∃ b ∈ children a, atTag J atoms point b=atTag J atoms point a ∧
        ∀ c ∈ children a, c≠b → atTag J atoms point c=[] := by
  obtain ⟨n,hn⟩ := cutoff hJ ha atoms point
  refine ⟨n,?_⟩
  intro a ha'
  rw [mem_forestTags] at ha'
  by_cases hp : 0 < (atTag J atoms point a).length
  · exact .inr (single_active hp (hn a (by omega)))
  · left
    have ht : atTag J atoms point a=[] := List.length_eq_zero_iff.mp (by omega)
    refine ⟨ht,?_⟩
    intro b hb
    have := atTag_mono J atoms point (children_nest hb)
    exact List.length_eq_zero_iff.mp (by omega)

end CapSupport101

#print axioms CapSupport101.mem_forestTags
#print axioms CapSupport101.forestTags_nodup
#print axioms CapSupport101.atTag_mono
#print axioms CapSupport101.cutoff
#print axioms CapSupport101.single_active
#print axioms CapSupport101.finite_support

