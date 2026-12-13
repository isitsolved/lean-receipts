import CapRich101
import CapShift101

/-!
# One physical top size for all packet scales and a disjoint tagged allocation

All records retain their original identifiers.  A member of the global forest
can be charged at most once, even across different resolutions or translations.
The last permutation lemma works on lists with multiplicity, not deduplicated
cells or numerical costs.
-/

namespace CapPlaced101
open Lean.Grind CapChart101 CapRoles101 CapRank101 CapBinary101 CapWide101
  CapAnchors101 CapProjection101 CapGaps101 CapRecords101 CapTrace101
  CapShell101 CapRich101 CapShift101

variable {V I H R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

variable {l : List I} {w : I → R×R} {atoms : List H} {u : H → R×R}
  {A J F : R} {L : List V} {X Y : V → R} {D d m : Nat}
  {P : Packet V I R} {a b : Tag}

structure Gauge (A J : R) (l : List I) (w : I → R×R)
    (atoms : List H) (u : H → R×R) : Prop where
  pos : 0 < J
  marks : ∀ e ∈ l, square (J/2) (w e) (0,0)
  points : ∀ h ∈ atoms, square (J/2) (u h) (0,0)
  pairs : ∀ e ∈ l, ∀ f ∈ l, A*dist (w e) (w f) ≤ J

theorem uniform_bound (s : List (R×R)) :
    ∃ B : R, 0 < B ∧ ∀ x ∈ s, dist x (0,0) ≤ B := by
  induction s with
  | nil => exact ⟨1,by grind,by simp⟩
  | cons x s ih =>
    obtain ⟨B,hB,h⟩ := ih
    have := dist_pos x (0,0)
    refine ⟨B+dist x (0,0),by grind,?_⟩
    rw [List.forall_mem_cons]
    refine ⟨by grind,?_⟩
    intro y hy
    have := h y hy
    grind

theorem choose_gauge (hA : 48 ≤ A) (l : List I) (w : I → R×R)
    (atoms : List H) (u : H → R×R) : ∃ J, Gauge A J l w atoms u := by
  obtain ⟨B,hB,h⟩ := uniform_bound (l.map w ++ atoms.map u)
  let J := 2*(A*B)
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_right hA (by grind : 0 ≤ B)
  have h₂ := halve J
  have he (e : I) (he' : e ∈ l) : dist (w e) (0,0) ≤ B :=
    h _ (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨e,he',rfl⟩)))
  have hu (p : H) (hp : p ∈ atoms) : dist (u p) (0,0) ≤ B :=
    h _ (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨p,hp,rfl⟩)))
  have hh : B ≤ J/2 := by unfold J at *; grind
  refine ⟨J,by unfold J; grind,?_,?_,?_⟩
  · intro e hmem
    exact (dist_le _ _ _).mp (by have := he e hmem; grind)
  · intro p hp
    exact (dist_le _ _ _).mp (by have := hu p hp; grind)
  · intro e he' f hf
    have := triangle (w e) (0,0) (w f)
    have := CapShell101.symm (w f) (0,0)
    have := he e he'
    have := he f hf
    have hm := OrderedRing.mul_le_mul_of_nonneg_left
      (by grind : dist (w e) (w f) ≤ 2*B) (by grind : 0 ≤ A)
    unfold J
    grind

theorem zero_offset (hJ : 0 < J) : Box (J/4) 0 := by
  have : J/4*4=J := Field.div_mul_cancel (by grind)
  unfold Box
  grind

theorem Gauge.top (hg : Gauge A J l w atoms u) (g : Fin 3) (h : H) (hh : h ∈ atoms) :
    Half (tile J 0 (g,[])) (u h) :=
  top_half hg.pos g (zero_offset hg.pos) (hg.points h hh)

structure Placed (w : I → R×R) (A J : R) (P : Packet V I R) (a : Tag) : Prop where
  inner : ∀ e ∈ P.inner, Deep (tile J 0 a) (w e)
  outer : ∀ f ∈ P.outer, Deep (tile J 0 a) (w f)
  room : ∀ y, Closed (tile J 0 a) y → P.room y
  gap : ∀ e ∈ P.inner, ∀ f ∈ P.outer, (tile J 0 a).side ≤ 8*A*dist (w e) (w f)
  low : A*P.radius ≤ (tile J 0 a).side
  high : (tile J 0 a).side < 2*(A*P.radius)

omit [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem outer_pos (hm : 0 < m) (hp : Ready L l X Y w F D d m P) : 0 < P.outer.length := by
  have h₁ := hp.rich
  have h₂ := hp.farMass
  have h₃ := Nat.mul_pos hm hm
  by_cases h : P.outer.length=0
  · rw [h,Nat.mul_zero] at h₂
    have hs : P.slice.length=0 := by omega
    rw [hs,Nat.mul_zero] at h₁
    omega
  · omega

theorem put (ha : Accumulates R) (hA : 48 ≤ A) (hF : 2*A ≤ F)
    (hg : Gauge A J l w atoms u) (hm : 0 < m) (hp : Ready L l X Y w F D d m P) :
    ∃ a, Placed w A J P a := by
  have hc := hp.records.subset (hp.data.inner.subset hp.data.center)
  obtain ⟨f,hf⟩ := List.exists_mem_of_length_pos (outer_pos hm hp)
  have hh := hp.records.subset (hp.data.outer.subset hf)
  have h₁ := hg.pairs f hh P.center hc
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_left (hp.data.far f hf).1 (by grind : 0 ≤ A)
  have hJ := hg.pos
  have hρ := hp.data.pos
  obtain ⟨a,h⟩ := place ha hA hF hJ (zero_offset hJ) (hg.marks _ hc) hρ (by grind)
  refine ⟨a,?_,?_,fun y hy => hp.safe y (h.safe y hy),?_,h.low,h.high⟩
  · intro e he
    apply h.core
    apply (dist_le _ _ _).mp
    have := hp.data.near e he
    grind
  · intro e he
    exact h.core _ ((dist_le _ _ _).mp (hp.data.far e he).2)
  · intro e he g hgg
    have h₃ := OrderedRing.mul_le_mul_of_nonneg_left (hp.data.gap e he g hgg)
      (by grind : 0 ≤ A)
    have h₄ := OrderedRing.mul_pos (by grind : 0 < A) hρ
    have h₅ := h.high
    grind

abbrev Entry (V I R : Type) := Packet V I R × Tag

def Different {α : Type} (x y : α × Tag) := ∀ c, Nest x.2 c → Nest y.2 c → False

structure Tagged (L : List V) (l : List I) (X Y : V → R) (w : I → R×R)
    (A J F : R) (D d m : Nat) (pool : List (Entry V I R)) : Prop where
  valid : Pool L l X Y w F D d m (pool.map Prod.fst)
  ready : ∀ p ∈ pool, Ready L l X Y w F D d m p.1
  placed : ∀ p ∈ pool, Placed w A J p.1 p.2
  separate : pool.Pairwise (fun p q => Separate (tile J 0 p.2) (tile J 0 q.2))
  disjoint : pool.Pairwise Different

theorem list_tags {pool : List (Packet V I R)} (ha : Accumulates R)
    (hA : 48 ≤ A) (hF : 2*A ≤ F) (hg : Gauge A J l w atoms u) (hm : 0 < m)
    (h : ∀ P ∈ pool, Ready L l X Y w F D d m P) :
    ∃ r : List (Entry V I R), r.map Prod.fst=pool ∧ ∀ p ∈ r, Placed w A J p.1 p.2 := by
  induction pool with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons P pool ih =>
    obtain ⟨hP,hps⟩ := List.forall_mem_cons.mp h
    obtain ⟨a,ha'⟩ := put ha hA hF hg hm hP
    obtain ⟨r,hr,hh⟩ := ih hps
    exact ⟨(P,a)::r,by rw [List.map_cons,hr],List.forall_mem_cons.mpr ⟨ha',hh⟩⟩

theorem tag_pool {pool : List (Packet V I R)} (ha : Accumulates R)
    (hA : 48 ≤ A) (hF : 2*A ≤ F) (hg : Gauge A J l w atoms u) (hm : 0 < m)
    (h : Pool L l X Y w F D d m pool) :
    ∃ r : List (Entry V I R), r.map Prod.fst=pool ∧ Tagged L l X Y w A J F D d m r := by
  obtain ⟨r,hr,hh⟩ := list_tags ha hA hF hg hm h.ready
  rw [← hr] at h
  have hs : r.Pairwise (fun p q => Separate (tile J 0 p.2) (tile J 0 q.2)) := by
    apply (List.pairwise_map.mp h.disjoint).imp_of_mem
    intro p q hp hq he y hy hz
    exact he y ((hh p hp).room y hy) ((hh q hq).room y hz)
  refine ⟨r,hr,h,?_,hh,hs,hs.imp ?_⟩
  · intro p hp
    exact h.ready _ (List.mem_map.mpr ⟨p,hp,rfl⟩)
  · intro p q he c
    exact he.excludes hg.pos c

section list_partition
variable {α β γ : Type}

theorem complement (s : List β) (P : β → Prop) :
    (choose s P ++ choose s (fun x => ¬ P x)).Perm s := by
  classical
  simpa [choose] using (List.filter_append_perm (fun x => decide (P x)) s)

theorem restrict (s : List β) (P Q : β → Prop) (h : ∀ x ∈ s, P x → Q x) :
    choose (choose s Q) P=choose s P := by
  classical
  unfold choose
  rw [List.filter_filter]
  apply List.filter_congr
  intro x hx
  by_cases hp : P x
  · simp [hp,h x hx hp]
  · simp [hp]

theorem flat_eq {s : List α} {f g : α → List β} (he : ∀ i ∈ s, f i=g i) :
    s.flatMap f=s.flatMap g := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    obtain ⟨hi,hs⟩ := List.forall_mem_cons.mp he
    rw [List.flatMap_cons,List.flatMap_cons,hi,ih hs]

theorem exclusive (pool : List α) (s : List β) (Pick : α → β → Prop)
    (hd : pool.Pairwise (fun i j => ∀ x, Pick i x → Pick j x → False)) :
    ∃ rest, ((pool.flatMap (fun i => choose s (Pick i))) ++ rest).Perm s ∧
      ∀ x ∈ rest, x ∈ s ∧ ∀ i ∈ pool, ¬Pick i x := by
  induction pool generalizing s with
  | nil => exact ⟨s,List.Perm.refl _,by simp⟩
  | cons i pool ih =>
    obtain ⟨hi,hpool⟩ := List.pairwise_cons.mp hd
    let rem := choose s (fun x => ¬Pick i x)
    obtain ⟨r,hr,hh⟩ := ih rem hpool
    have he : pool.flatMap (fun j => choose rem (Pick j)) =
        pool.flatMap (fun j => choose s (Pick j)) := by
      apply flat_eq
      intro j hj
      exact restrict s _ _ (fun x _ hj' hi' => hi j hj x hi' hj')
    rw [he] at hr
    refine ⟨r,?_,?_⟩
    · rw [List.flatMap_cons,List.append_assoc]
      exact (hr.append_left _).trans (complement s _)
    · intro x hx
      obtain ⟨hx',hi'⟩ := (mem_choose _ _).mp (hh x hx).1
      exact ⟨hx',List.forall_mem_cons.mpr ⟨hi',(hh x hx).2⟩⟩

theorem disjoint {pool : List (α × Tag)} (hd : pool.Pairwise Different)
    (forestTags : List Tag) (cell : Tag → γ) :
    ∃ rest, ((pool.flatMap (fun p => (choose forestTags (Nest p.2)).map cell)) ++ rest).Perm
      (forestTags.map cell) := by
  obtain ⟨r,hr,_⟩ := exclusive pool forestTags (fun p => Nest p.2) hd
  refine ⟨r.map cell,?_⟩
  simpa [List.map_flatMap,Function.comp_def] using hr.map cell

theorem exact_partition (pool : List α) (s : List β)
    (Pick : α → β → Prop) (Accept : β → Prop)
    (hd : pool.Pairwise (fun i j => ∀ x, Pick i x → Pick j x → False))
    (ha : ∀ i ∈ pool, ∀ x, Pick i x → Accept x)
    (hc : ∀ x, Accept x → ∃ i ∈ pool, Pick i x) :
    (pool.flatMap (fun i => choose s (Pick i))).Perm (choose s Accept) := by
  obtain ⟨rest,hr,hh⟩ := exclusive pool (choose s Accept) Pick hd
  have hn : rest=[] := by
    cases rest with
    | nil => rfl
    | cons x rest =>
      obtain ⟨he,hh'⟩ := hh x List.mem_cons_self
      obtain ⟨i,hi,hp⟩ := hc x ((mem_choose s Accept).mp he).2
      exact False.elim (hh' i hi hp)
  rw [hn,List.append_nil] at hr
  have he : pool.flatMap (fun i => choose (choose s Accept) (Pick i)) =
      pool.flatMap (fun i => choose s (Pick i)) := by
    apply flat_eq
    intro i hi
    exact restrict s _ _ (fun x _ => ha i hi x)
  rw [he] at hr
  exact hr

end list_partition

def digits : List Digit := [(false,false),(false,true),(true,false),(true,true)]

def children (a : Tag) := digits.map (extend a)

def topTags : List Tag := [(0,[]),(1,[]),(2,[])]

theorem digits_all (d : Digit) : d ∈ digits := by
  obtain ⟨x,y⟩ := d
  cases x <;> cases y <;> simp [digits]

theorem digits_nodup : digits.Nodup := by
  simp [digits]

theorem children_nest (h : b ∈ children a) : Nest a b := by
  obtain ⟨d,_,hd⟩ := List.mem_map.mp h
  exact hd ▸ nest_extend a d

theorem children_depth (h : b ∈ children a) : b.2.length=a.2.length+1 := by
  obtain ⟨d,_,hd⟩ := List.mem_map.mp h
  rw [← hd]
  simp [extend]

theorem partition (hJ : 0 < J) (a : Tag) (atoms : List H) (point : H → R×R) :
    let atTag := fun b => choose atoms (fun p => Half (tile J 0 b) (point p))
    ((children a).flatMap atTag).Perm (atTag a) := by
  have _ := tile_pos hJ 0 a
  apply exact_partition (children a) atoms
    (fun b p => Half (tile J 0 b) (point p)) (fun p => Half (tile J 0 a) (point p))
  · unfold children
    rw [List.pairwise_map]
    apply digits_nodup.imp
    intro c d hcd p hc hd
    rw [tile_extend] at hc hd
    exact hcd (single_child hc hd)
  · exact fun _ hb _ hp => (children_nest hb).half hp
  · intro p hp
    obtain ⟨d,hd⟩ := child_at hp
    exact ⟨extend a d,List.mem_map.mpr ⟨d,digits_all d,rfl⟩,by rw [tile_extend]; exact hd⟩

end CapPlaced101

#print axioms CapPlaced101.choose_gauge
#print axioms CapPlaced101.put
#print axioms CapPlaced101.tag_pool
#print axioms CapPlaced101.disjoint
#print axioms CapPlaced101.partition

