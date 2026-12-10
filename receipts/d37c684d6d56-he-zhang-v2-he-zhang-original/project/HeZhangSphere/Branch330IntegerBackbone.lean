import HeZhangSphere.Branch330IntegerReroute

namespace HeZhang.FacialMap.Sphere.Branch330

variable {n : ℕ} {G : Map n}

/-- Replace one arc from each visited section by links between the
opened sections and by the two closing cap arcs. -/
structure IntegerBackbone (Q : Bipartition G) (S : Finset (Edge G))
    (r q : Face G) (m : ℕ) where
  positive : 0 < m
  removed : Fin m → Edge G
  removed_mem : ∀ i, removed i ∈ S
  removed_inj : Function.Injective removed
  enter : Edge G
  advance : Fin m → Edge G
  caps : Finset (Edge G)
  caps_size : caps.card ≤ 2
  enter_tail : tail Q enter = r
  enter_head : head Q enter = head Q (removed ⟨0,positive⟩)
  advance_tail : ∀ i, tail Q (advance i) = tail Q (removed i)
  advance_head : ∀ i (hi : i.val+1 < m), head Q (advance i) = head Q (removed ⟨i.val+1,hi⟩)
  advance_last : head Q (advance ⟨m-1,by omega⟩) = q
  returnPath : ∀ i, Relation.ReflTransGen
    (fun a b => ∃ e ∈ S, (∀ j, e ≠ removed j) ∧ tail Q e = a ∧ head Q e = b)
    (head Q (removed i)) (tail Q (removed i))

def IntegerBackbone.edgeSet {Q : Bipartition G} {S : Finset (Edge G)} {r q : Face G} {m : ℕ}
    (p : IntegerBackbone Q S r q m) : Finset (Edge G) :=
  ((S \ Finset.univ.image p.removed) ∪ insert p.enter (Finset.univ.image p.advance)) ∪ p.caps

def IntegerBackbone.Reaches {Q : Bipartition G} {S : Finset (Edge G)} {r q : Face G} {m : ℕ}
    (p : IntegerBackbone Q S r q m) (a b : Face G) : Prop :=
  Relation.ReflTransGen (fun x y => ∃ e ∈ p.edgeSet, tail Q e = x ∧ head Q e = y) a b

variable {Q : Bipartition G} {S : Finset (Edge G)} {r q : Face G} {m : ℕ}
variable (p : IntegerBackbone Q S r q m)

theorem IntegerBackbone.cost : p.edgeSet.card ≤ S.card+3 := by
  classical
  have subset : Finset.univ.image p.removed ⊆ S := by
    intro e he
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    exact p.removed_mem i
  have removed : (Finset.univ.image p.removed).card = m := by
    rw [Finset.card_image_of_injective _ p.removed_inj,Finset.card_univ,Fintype.card_fin]
  have bound : (Finset.univ.image p.advance).card ≤ m := by
    simpa using (Finset.card_image_le (s := Finset.univ) (f := p.advance))
  have du := Finset.card_union_le (S \ Finset.univ.image p.removed)
    (insert p.enter (Finset.univ.image p.advance))
  rw [Finset.card_sdiff subset,removed] at du
  have final := Finset.card_union_le
    ((S \ Finset.univ.image p.removed) ∪ insert p.enter (Finset.univ.image p.advance)) p.caps
  have ins := Finset.card_insert_le p.enter (Finset.univ.image p.advance)
  have enough := Finset.card_le_card subset
  rw [removed] at enough
  have caps := p.caps_size
  unfold edgeSet
  omega

private theorem IntegerBackbone.use {a b : Face G} {e : Edge G} (mem : e ∈ p.edgeSet)
    (ta : tail Q e = a) (hb : head Q e = b) : p.Reaches a b :=
  Relation.ReflTransGen.single ⟨e,mem,ta,hb⟩

theorem IntegerBackbone.section_reaches (i : Fin m) :
    p.Reaches (head Q (p.removed i)) (tail Q (p.removed i)) := by
  apply (p.returnPath i).mono
  intro a b e
  obtain ⟨e,eS,keep,ea,eb⟩ := e
  refine ⟨e,Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨eS,?_⟩)),ea,eb⟩
  rintro cut
  obtain ⟨j,_,eq⟩ := Finset.mem_image.mp cut
  exact keep j eq.symm

private theorem IntegerBackbone.use_advance (i : Fin m) :
    p.Reaches (tail Q (p.removed i)) (head Q (p.advance i)) := by
  refine p.use (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert_of_mem ?_)))
    (p.advance_tail i) rfl
  exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩

theorem IntegerBackbone.between (i j : Fin m) (before : i.val < j.val) :
    p.Reaches (tail Q (p.removed i)) (head Q (p.removed j)) := by
  obtain ⟨k,hk⟩ : ∃ k, j.val = i.val+1+k := ⟨j.val-i.val-1,by omega⟩
  induction k generalizing j with
  | zero =>
    have jEq : j = ⟨i.val+1,by have := j.isLt; omega⟩ := Fin.ext (by change j.val = i.val+1; omega)
    have reach := p.use_advance i
    rw [p.advance_head i (by have := j.isLt; omega), ← jEq] at reach
    exact reach
  | succ k ih =>
    let pred : Fin m := ⟨j.val-1,by have := j.isLt; omega⟩
    have predEq : pred.val = i.val+1+k := by change j.val-1 = _; omega
    have jEq : j = ⟨pred.val+1,by have h := j.isLt; change j.val-1+1 < m; omega⟩ :=
      Fin.ext (by change j.val = j.val-1+1; omega)
    have reach := ih pred (by omega) predEq
    have next := p.use_advance pred
    rw [p.advance_head pred (by have := j.isLt; change j.val-1+1 < m; omega), ← jEq] at next
    exact (reach.trans (p.section_reaches pred)).trans next

theorem IntegerBackbone.from_root (i : Fin m) : p.Reaches r (head Q (p.removed i)) := by
  have first : p.Reaches r (head Q (p.removed ⟨0,p.positive⟩)) :=
    p.use (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _)))
      p.enter_tail p.enter_head
  by_cases zero : i.val = 0
  · have eq : i = ⟨0,p.positive⟩ := Fin.ext zero
    simpa only [eq] using first
  have h : (⟨0,p.positive⟩ : Fin m).val < i.val := Nat.pos_of_ne_zero zero
  exact (first.trans (p.section_reaches ⟨0,p.positive⟩)).trans
    (p.between ⟨0,p.positive⟩ i h)

theorem IntegerBackbone.to_peak (i : Fin m) : p.Reaches (tail Q (p.removed i)) q := by
  let k : Fin m := ⟨m-1,by have := p.positive; omega⟩
  have last := p.use_advance k
  have ek : head Q (p.advance k) = q := p.advance_last
  rw [ek] at last
  by_cases same : i.val = k.val
  · simpa only [show i = k from Fin.ext same] using last
  have before : i.val < k.val := by have := i.isLt; change i.val ≠ m-1 at same; change i.val < m-1; omega
  exact ((p.between i k before).trans (p.section_reaches k)).trans last

theorem IntegerBackbone.follow (s : Face G → Bool)
    (closed : ∀ e ∈ p.edgeSet, s (tail Q e) = true → s (head Q e) = true)
    {a b : Face G} (path : p.Reaches a b) : s a = true → s b = true := by
  intro sa
  induction path with
  | refl => exact sa
  | tail _ step ih =>
    obtain ⟨e,he,et,eh⟩ := step
    exact eh ▸ closed e he (et.symm ▸ ih)

/-- A missed cut can regain every old arc when the two vacancies
are on the same side. -/
theorem IntegerBackbone.restore_same (s : Face G → Bool)
    (closed : ∀ e ∈ p.edgeSet, s (tail Q e) = true → s (head Q e) = true)
    (same : s r = s q) :
    ∀ e ∈ S, s (tail Q e) = true → s (head Q e) = true := by
  intro e eS et
  by_cases rem : e ∈ Finset.univ.image p.removed
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp rem
    exact p.follow s closed (p.from_root i) (same.trans (p.follow s closed (p.to_peak i) et))
  exact closed e (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨eS,rem⟩))) et

/-- In any missed cut there is at most one removed arc oriented
from the chosen side to its complement. -/
theorem IntegerBackbone.unique_crossing (s : Face G → Bool)
    (closed : ∀ e ∈ p.edgeSet, s (tail Q e) = true → s (head Q e) = true)
    {i j : Fin m} (it : s (tail Q (p.removed i)) = true) (ih : s (head Q (p.removed i)) = false)
    (jt : s (tail Q (p.removed j)) = true) (jh : s (head Q (p.removed j)) = false) :
    i = j := by
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with before|eq|after
  · exact Bool.false_ne_true (jh.symm.trans (p.follow s closed (p.between i j before) it)) |>.elim
  · exact eq
  · exact Bool.false_ne_true (ih.symm.trans (p.follow s closed (p.between j i after) jt)) |>.elim

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.IntegerBackbone.cost
#print axioms HeZhang.FacialMap.Sphere.Branch330.IntegerBackbone.restore_same
#print axioms HeZhang.FacialMap.Sphere.Branch330.IntegerBackbone.unique_crossing
