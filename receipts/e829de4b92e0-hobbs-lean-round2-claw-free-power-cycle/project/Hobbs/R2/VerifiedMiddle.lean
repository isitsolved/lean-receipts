import Hobbs.Marked
import Hobbs.ShortForest
import Hobbs.Middle
import Hobbs.Rings
import HobbsPacking
import HobbsExact.Marked
import Hobbs.Exit
import Hobbs.TwoPaths
import Hobbs.MarkedCut
import Hobbs.ProofGap
import Hobbs.R2.GBase
import Hobbs.R2.GCircuit
import Hobbs.R2.GRelabel
import Hobbs.R2.TSafe

set_option Elab.async false

-- Hobbs.R2.CJoin
section FileCJoin
/-! Section C. The two-path cycle construction with explicit vertex inclusions.
The indexing agrees with Hobbs.Joined and Hobbs.TwoPaths. -/
open SimpleGraph
namespace Hobbs.Chain
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → V → ℕ} {n m : ℕ}

section Join
variable (A : Chain G n) (B : Chain G m)
private theorem pointStep₁ (i : Fin n) :
    nxt (Fin.castAdd (m+1) i.castSucc) = Fin.castAdd (m+1) i.succ := by
  apply Fin.ext
  rw [val_nxt]
  simp only [Fin.val_castAdd, Fin.val_castSucc, Fin.val_succ]
  rw [if_pos (by omega)]

private theorem pointStep₂ (i : Fin m) :
    nxt (Fin.natAdd (n+1) i.castSucc) = Fin.natAdd (n+1) i.succ := by
  apply Fin.ext
  rw [val_nxt]
  simp only [Fin.val_natAdd, Fin.val_castSucc, Fin.val_succ]
  rw [if_pos (by omega), Nat.add_assoc]

private theorem pointCross₁ :
    nxt (Fin.castAdd (m+1) (Fin.last n)) = Fin.natAdd (n+1) (0 : Fin (m+1)) := by
  apply Fin.ext
  rw [val_nxt]
  simp only [Fin.val_castAdd, Fin.val_last, Fin.val_natAdd, Fin.val_zero, Nat.add_zero]
  rw [if_pos (by omega)]

private theorem pointCross₂ :
    nxt (Fin.natAdd (n+1) (Fin.last m)) = Fin.castAdd (m+1) (0 : Fin (n+1)) := by
  apply Fin.ext
  rw [val_nxt]
  simp only [Fin.val_castAdd, Fin.val_zero, Fin.val_natAdd, Fin.val_last]
  rw [if_neg (by omega)]

private theorem joined_points (w : V → V → ℕ) (long : 1 ≤ n + m)
    (disj : ∀ i j, A.v i ≠ B.v j)
    (e : G.Adj (A.v (Fin.last n)) (B.v 0))
    (f : G.Adj (B.v (Fin.last m)) (A.v 0)) :
    ∃ Y : Ring G (n+1+(m+1)),
      Y.mass w = A.cost w + B.cost w +
        w (A.v (Fin.last n)) (B.v 0) + w (B.v (Fin.last m)) (A.v 0) ∧
        (∀ i, A.v i ∈ Y.vertices) ∧ (∀ i, B.v i ∈ Y.vertices) := by
  let v := Fin.append A.v B.v
  have left (i : Fin (n+1)) : v (Fin.castAdd (m+1) i) = A.v i := by simp [v]
  have right (i : Fin (m+1)) : v (Fin.natAdd (n+1) i) = B.v i := by simp [v]
  have inj : Function.Injective v := by
    intro i j
    refine Fin.addCases (m := n+1) (n := m+1) ?_ ?_ i <;> intro r <;>
      refine Fin.addCases (m := n+1) (n := m+1) ?_ ?_ j <;> intro s <;>
      simp only [left, right] <;> intro h
    · exact congrArg (Fin.castAdd _) (A.inj h)
    · exact (disj r s h).elim
    · exact (disj s r h.symm).elim
    · exact congrArg (Fin.natAdd _) (B.inj h)
  have adj : ∀ i, G.Adj (v i) (v (nxt i)) := by
    intro i
    refine Fin.addCases (m := n+1) (n := m+1) ?_ ?_ i <;> intro r
    · refine Fin.lastCases ?_ ?_ r
      · rw [pointCross₁, left, right]
        exact e
      · intro t
        rw [pointStep₁, left, left]
        exact A.adj t
    · refine Fin.lastCases ?_ ?_ r
      · rw [pointCross₂, right, left]
        exact f
      · intro t
        rw [pointStep₂, right, right]
        exact B.adj t
  refine ⟨⟨by omega, v, inj, adj⟩, ?_, (fun i => ⟨_, left i⟩), (fun i => ⟨_, right i⟩)⟩
  change (∑ i, w (v i) (v (nxt i))) = _
  rw [Fin.sum_univ_add, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc
    (fun i : Fin (m+1) => w (v (Fin.natAdd (n+1) i)) (v (nxt (Fin.natAdd (n+1) i))))]
  simp only [pointStep₁, pointStep₂, pointCross₁, pointCross₂, left, right, cost]
  omega

end Join

theorem two_paths_points (hw : Weights w) (A : Chain G n) (B : Chain G m)
    (ha : 2 ≤ n) (hb : 1 ≤ m) (x : A.start = B.start) (y : A.finish = B.finish)
    (dis : A.Outside B) :
    ∃ Z : Ring G (n+m), Z.mass w = A.cost w + B.cost w ∧
      (∀ i, A.v i ∈ Z.vertices) ∧ (∀ i, B.v i ∈ Z.vertices) := by
  cases n with
  | zero => omega
  | succ n =>
    cases m with
    | zero => omega
    | succ m =>
      have sep : ∀ i j, A.init.v i ≠ B.tail.rev.v j := by
        intro i j eq
        change A.v i.castSucc = B.v j.rev.succ at eq
        by_cases h : i.val = 0
        · have e : i.castSucc = 0 := Fin.ext h
          rw [e] at eq
          have b : (0 : Fin (m+1+1)) = j.rev.succ := B.inj (x.symm.trans eq)
          have := congrArg Fin.val b
          simp at this
        · exact dis _ _ (by simp [Nat.pos_of_ne_zero h]) (by rw [Fin.val_castSucc]; omega) eq
      have e : G.Adj A.init.finish B.tail.rev.start := by
        rw [rev_start, show B.tail.finish = B.finish from rfl, ← y]
        exact A.adj (Fin.last n)
      have f : G.Adj B.tail.rev.finish A.init.start := by
        rw [rev_finish, show A.init.start = A.start from rfl, x]
        exact (B.adj 0).symm
      obtain ⟨Z, eq, l, r⟩ := A.init.joined_points B.tail.rev w (by omega) sep e f
      change Z.mass w = A.init.cost w + B.tail.rev.cost w +
        w A.init.finish B.tail.rev.start + w B.tail.rev.finish A.init.start at eq
      rw [cost_rev _ hw, rev_start, rev_finish, show B.tail.finish = B.finish from rfl,
        show A.init.start = A.start from rfl, ← y, x, hw.symm B.tail.start B.start] at eq
      have memA (i) : A.v i ∈ Z.vertices := by
        refine Fin.lastCases ?_ ?_ i
        · change A.finish ∈ Z.vertices
          rw [y, show B.finish = B.tail.finish from rfl, ← rev_start]
          exact r 0
        · exact l
      have memB (i) : B.v i ∈ Z.vertices := by
        refine Fin.cases ?_ ?_ i
        · change B.start ∈ Z.vertices
          rw [← x]
          exact memA 0
        · intro t
          have m := r t.rev
          change B.tail.v (t.rev.rev) ∈ Z.vertices at m
          rw [Fin.rev_rev] at m
          exact m
      refine ⟨Z, ?_, memA, memB⟩
      rw [cost_init A, cost_tail B]
      omega

end Hobbs.Chain
end FileCJoin

-- Hobbs.R2.CArc
section FileCArc
/-! Section C. Intervals between consecutive contacts, and their actual edge supports. -/
open SimpleGraph
namespace Hobbs.Cluster
universe u
variable {V : Type u} {G H J : SimpleGraph V} {w : V → V → ℕ}
variable {p n k : ℕ} {i j a b x : Fin n}

structure Gaps (G : SimpleGraph V) (w : V → V → ℕ) (p : ℕ) : Prop where
  first : ∀ ⦃n⦄ (Y : Ring G n), Y.mass w ≤ 2*p → 3*Y.mass w < 4*p
  second : ∀ ⦃n⦄ (Y : Ring G n), Y.mass w ≤ 4*p → 3*Y.mass w < 8*p

theorem Gaps.of_high (hw : Weights w) (ha : Avoids G w) (hk : 3 ≤ k)
    (keep : Keeps G H w) (high : High H w (2^k)) : Gaps H w (2^k) :=
  ⟨fun _ Y => first_gap hw (keep.avoids ha) high rfl (by omega) Y,
   fun _ Y => second_gap hw (keep.avoids ha) high rfl hk Y⟩

theorem Gaps.mono (h : Gaps G w p) (sub : H ≤ G) : Gaps H w p :=
  ⟨fun _ Y => h.first (Y.up sub), fun _ Y => h.second (Y.up sub)⟩

structure Between (S : Fin n → Prop) (i j : Fin n) : Prop where
  left : S i
  right : S j
  ne : i ≠ j
  inner : ∀ t, 0 < gap i t → gap i t < gap i j → ¬ S t

variable {S : Fin n → Prop}

theorem between_exists (many : ∃ a b, S a ∧ S b ∧ a ≠ b) (x : Fin n) :
    ∃ i j, Between S i j ∧ x ∈ arcSet i j := by
  classical
  obtain ⟨a,b,ha,hb,ne⟩ := many
  let U := Finset.univ.filter S
  have mem (t : Fin n) : t ∈ U ↔ S t := by simp [U]
  obtain ⟨i, hi, imin⟩ := Finset.exists_min_image U (fun t => gap t x) ⟨a,(mem _).mpr ha⟩
  have nonempty : (U.erase i).Nonempty := by
    by_cases e : a = i
    · exact ⟨b,Finset.mem_erase.mpr ⟨e ▸ ne.symm,(mem _).mpr hb⟩⟩
    · exact ⟨a,Finset.mem_erase.mpr ⟨e,(mem _).mpr ha⟩⟩
  obtain ⟨j, hj, jmin⟩ := Finset.exists_min_image (U.erase i) (gap i) nonempty
  obtain ⟨ji,jU⟩ := Finset.mem_erase.mp hj
  refine ⟨i,j,⟨(mem _).mp hi,(mem _).mp jU,ji.symm,?_⟩,mem_arcSet.mpr ?_⟩
  · intro t pos lt ht
    have h : t ≠ i := by rintro rfl; simp at pos
    exact lt.not_ge (jmin t (Finset.mem_erase.mpr ⟨h,(mem _).mpr ht⟩))
  · by_contra! h
    have m : gap i x ≤ gap j x := imin j jU
    have := gap_concat h
    have := gap_pos ji.symm
    omega

theorem Between.nearest (h : Between S i j) (hx : x ∈ arcSet i j)
    (ha : S a) (ne : a ≠ i) : gap i x < gap a x := by
  have : gap i x < gap i a := by
    by_contra! e
    exact h.inner a (gap_pos ne.symm) (lt_of_le_of_lt e (mem_arcSet.mp hx)) ha
  have := gap_concat this.le
  have := gap_add (show x ≠ a by intro e; subst x; omega)
  have := gap_lt i a
  omega

theorem Between.matching (h : Between S i j) (g : Between S a b)
    (hx : x ∈ arcSet i j) (hy : x ∈ arcSet a b) : i = a ∧ j = b := by
  have eq : i = a := by
    by_contra ne
    exact (h.nearest hx g.left (Ne.symm ne)).not_ge (g.nearest hy h.left ne).le
  subst a
  refine ⟨rfl, gap_injective i (le_antisymm ?_ ?_)⟩
  · by_contra! f
    exact h.inner b (gap_pos g.ne) f g.right
  · by_contra! f
    exact g.inner j (gap_pos h.ne) f h.right

theorem Between.away (h : Between S i j) (g : Between S a b) (hx : x ∈ arcSet i j)
    (hy : x ∉ arcSet a b) : Disjoint (arcSet i j) (arcSet a b) := by
  rw [Finset.disjoint_left]
  intro t ht gt
  obtain ⟨rfl,rfl⟩ := h.matching g ht gt
  exact hy hx

theorem arc_le (D : Ring G n) (w : V → V → ℕ) (i j : Fin n) :
    D.arc w i j ≤ D.mass w :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)

theorem arc_pair_le (D : Ring G n) (w : V → V → ℕ)
    (h : Disjoint (arcSet i j) (arcSet a b)) :
    D.arc w i j + D.arc w a b ≤ D.mass w := by
  unfold Ring.arc
  rw [← Finset.sum_union h]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)

def part (D : Ring G n) (U : Finset (Fin n)) : SimpleGraph V where
  Adj x y := ∃ t ∈ U,
    ((D.v t = x ∧ D.v (nxt t) = y) ∨ (D.v t = y ∧ D.v (nxt t) = x))
  symm := ⟨by rintro x y ⟨t,h,e⟩; exact ⟨t,h,e.symm⟩⟩
  loopless := ⟨by
    rintro x ⟨t,_,⟨rfl,e⟩ | ⟨rfl,e⟩⟩
    all_goals exact (D.adj t).ne e.symm⟩

def trace (D : Ring G n) := part D Finset.univ

theorem part_le {D : Ring G n} {U : Finset (Fin n)} :
    part D U ≤ H ↔ ∀ t ∈ U, H.Adj (D.v t) (D.v (nxt t)) := by
  constructor
  · exact fun h t ht => h ⟨t,ht,.inl ⟨rfl,rfl⟩⟩
  · rintro h x y ⟨t,ht,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · exact h t ht
    · exact (h t ht).symm

theorem trace_le {D : Ring G n} :
    trace D ≤ H ↔ ∀ t, H.Adj (D.v t) (D.v (nxt t)) := by simp [trace, part_le]

theorem trace_adj (D : Ring G n) (t : Fin n) :
    (trace D).Adj (D.v t) (D.v (nxt t)) := trace_le.mp le_rfl t

theorem trace_support (D : Ring G n) : (trace D).support = D.vertices := by
  ext v
  constructor
  · rintro ⟨x,t,_,⟨rfl,_⟩ | ⟨_,rfl⟩⟩ <;> exact ⟨_,rfl⟩
  · rintro ⟨t,rfl⟩
    exact (trace_adj D t).mem_support_left

def restrict (D : Ring G n) (le : trace D ≤ H) : Ring H n :=
  ⟨D.three,D.v,D.inj,trace_le.mp le⟩

theorem between_many [Fintype V] [DecidableRel G.Adj] (sub : ∀ x, G.degree x ≤ 3)
    {m : ℕ} {D : Ring G n} {Y : Ring G m} (touch : (D.vertices ∩ Y.vertices).Nonempty) :
    ∃ a b, D.v a ∈ Y.vertices ∧ D.v b ∈ Y.vertices ∧ a ≠ b := by
  obtain ⟨_,⟨a,rfl⟩,b,hb⟩ := touch
  by_cases h : D.v (nxt a) ∈ Y.vertices
  · exact ⟨a,_,⟨b,hb⟩,h,D.inj.ne_iff.mp (D.adj a).ne⟩
  · exact ⟨a,_,⟨b,hb⟩,Ring.return_vertex sub hb.symm h,D.inj.ne_iff.mp (D.back a).ne⟩

end Hobbs.Cluster
end FileCArc

-- Hobbs.R2.CPair
section FileCPair
/-! Section C. Two vertices of an edge-linked union of short cycles lie
together on a cycle of mass less than 8p/3. -/
open SimpleGraph
namespace Hobbs.Cluster
universe u
variable {V : Type u} {G H J : SimpleGraph V} {w : V → V → ℕ}
variable {p n m : ℕ} {i j x : Fin n} {a b : Fin m}

def Together (G : SimpleGraph V) (w : V → V → ℕ) (p : ℕ) (u v : V) : Prop :=
  ∃ n, ∃ Y : Ring G n, 3 * Y.mass w < 8*p ∧ u ∈ Y.vertices ∧ v ∈ Y.vertices

def Paired (G : SimpleGraph V) (w : V → V → ℕ) (p : ℕ) : Prop :=
  ∀ u ∈ G.support, ∀ v ∈ G.support, Together G w p u v

theorem Together.symm {u v : V} (h : Together G w p u v) : Together G w p v u := by
  obtain ⟨_,Y,k,x,y⟩ := h
  exact ⟨_,Y,k,y,x⟩

theorem Together.mono {u v : V} (h : Together G w p u v) (le : G ≤ H) :
    Together H w p u v := by
  obtain ⟨_,Y,k,x,y⟩ := h
  exact ⟨_,Y.up le,k,x,y⟩

theorem on_path (Y : Ring G n) (h : x ∈ arcSet i j) :
    ∃ t, (Y.path i j).v t = Y.v x := by
  have l := mem_arcSet.mp h
  let t : Fin (gap i j + 1) := ⟨gap i x,by omega⟩
  refine ⟨t,congrArg Y.v (gap_injective i ?_)⟩
  rw [gap_seg]

theorem path_option (Y : Ring G m) (w : V → V → ℕ) (hw : Weights w)
    (ne : a ≠ b) (y : Fin m) :
    ∃ d, ∃ P : Chain G d, 1 ≤ d ∧ P.start = Y.v a ∧ P.finish = Y.v b ∧
      (∀ t, P.v t ∈ Y.vertices) ∧ (∃ t, P.v t = Y.v y) ∧ P.cost w ≤ Y.mass w := by
  by_cases f : y ∈ arcSet a b
  · refine ⟨_,Y.path a b,gap_pos ne,Y.path_first ..,Y.path_last ..,
      fun t => ⟨seg a b t,rfl⟩,on_path Y f,?_⟩
    rw [Ring.path_cost]
    exact arc_le ..
  · have g := mem_arcSet.mpr ((gap_compl ne y).mpr (fun h => f (mem_arcSet.mpr h)))
    obtain ⟨t,ht⟩ := on_path Y g
    refine ⟨_,(Y.path b a).rev,gap_pos ne.symm,?_,?_,fun s => ⟨seg b a s.rev,rfl⟩,
      ⟨t.rev,?_⟩,?_⟩
    · rw [Chain.rev_start]; exact Y.path_last ..
    · rw [Chain.rev_finish]; exact Y.path_first ..
    · simpa only [Chain.rev, Fin.rev_rev] using ht
    · rw [Chain.cost_rev _ hw, Ring.path_cost]; exact arc_le ..

theorem splice [Fintype V] [DecidableRel G.Adj] (sub : ∀ u, G.degree u ≤ 3)
    (hw : Weights w) (gapG : Gaps G w p) {Y : Ring G m} {D : Ring G n}
    (hy : 3 * Y.mass w < 8*p) (hd : 3 * D.mass w < 4*p)
    (touch : (D.vertices ∩ Y.vertices).Nonempty) (x : Fin n) (y : Fin m) :
    Together G w p (D.v x) (Y.v y) := by
  by_cases mem : D.v x ∈ Y.vertices
  · exact ⟨_,Y,hy,mem,Y.vertex y⟩
  obtain ⟨i,j,h,hx⟩ := between_exists (S := fun t => D.v t ∈ Y.vertices)
    (between_many sub touch) x
  obtain ⟨a,ha⟩ := h.left
  obtain ⟨b,hb⟩ := h.right
  have ne : a ≠ b := by rintro rfl; exact h.ne (D.inj (ha.symm.trans hb))
  have long : 2 ≤ gap i j := by
    have f := mem_arcSet.mp hx
    have g := gap_pos (show i ≠ x by intro e; subst x; exact mem h.left)
    omega
  obtain ⟨d,P,dpos,e,f,g,⟨t,ht⟩,l⟩ := path_option Y w hw ne y
  have dis : (D.path i j).Outside P := by
    intro s u hs hs' eq
    apply h.inner (seg i j s) (by rwa [gap_seg]) (by rwa [gap_seg])
    change (D.path i j).v s ∈ Y.vertices
    rw [eq]
    exact g u
  obtain ⟨Z,eq,m₁,m₂⟩ := Chain.two_paths_points hw (D.path i j) P long dpos
    ((D.path_first i j).trans (ha.symm.trans e.symm))
    ((D.path_last i j).trans (hb.symm.trans f.symm)) dis
  obtain ⟨r,hr⟩ := on_path D hx
  rw [Ring.path_cost] at eq
  have := arc_le D w i j
  exact ⟨_,Z,gapG.second Z (by omega),hr ▸ m₁ r,ht ▸ m₂ t⟩

theorem trace_paired {D : Ring G n} (h : 3 * D.mass w < 4*p) : Paired (trace D) w p := by
  intro u hu v hv
  rw [trace_support] at hu hv
  exact ⟨_,restrict D le_rfl,show 3 * D.mass w < 8*p by omega,hu,hv⟩

theorem sup_support (H J : SimpleGraph V) :
    (H ⊔ J).support = H.support ∪ J.support := by
  ext v
  simp only [mem_support, sup_adj, Set.mem_union]
  exact exists_or

theorem Paired.extend [Fintype V] [DecidableRel G.Adj] (sub : ∀ u, G.degree u ≤ 3)
    (hw : Weights w) (gapG : Gaps G w p) {D : Ring G n}
    (hd : 3 * D.mass w < 4*p) (old : Paired H w p) (incl : H ≤ G)
    (touch : (D.vertices ∩ H.support).Nonempty) : Paired (H ⊔ trace D) w p := by
  classical
  let T := H ⊔ trace D
  have le : T ≤ G := sup_le incl (trace_le.mpr D.adj)
  have degree (x : V) : T.degree x ≤ 3 := (T.degree_le_of_le le).trans (sub x)
  have bridge (x y : V) (hx : x ∈ D.vertices) (hy : y ∈ H.support) :
      Together T w p x y := by
    obtain ⟨z,hz,hz'⟩ := touch
    obtain ⟨_,Y,small,hit,mem⟩ := old z hz' y hy
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := mem
    exact splice degree hw (gapG.mono le) (Y := Y.up (show H ≤ T from le_sup_left))
      (D := restrict D (show trace D ≤ T from le_sup_right))
      small hd ⟨z,hz,hit⟩ a b
  intro x hx y hy
  rw [sup_support] at hx hy
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact (old _ hx _ hy).mono le_sup_left
  · rw [trace_support] at hy
    exact (bridge y x hy hx).symm
  · rw [trace_support] at hx
    exact bridge x y hx hy
  · exact (trace_paired hd x hx y hy).mono le_sup_right

end Hobbs.Cluster
end FileCPair

-- Hobbs.R2.CEar
section FileCEar
/-! Genuine ears in the original weighted graph. A step adds the arc
between consecutive old vertices of a simple cycle. Both endpoints of
the arc are old, all internal vertices and all its edges are new, and
a path in the old graph certifies a short cycle through the ear. -/
open SimpleGraph
namespace Hobbs.Cluster
universe u
variable {V : Type u} {G H T : SimpleGraph V} {w : V → V → ℕ}
variable {p n m : ℕ} {i j x : Fin n} {D : Ring G n}

theorem next_seg (s : Fin (gap i j)) : seg i j s.succ = nxt (seg i j s.castSucc) := by
  have e : nxt s.castSucc = s.succ := by
    apply Fin.ext
    rw [val_nxt, Fin.val_castSucc, if_pos (by omega), Fin.val_succ]
  rw [← e, seg_nxt _ s.isLt]

def route (D : Ring G n) (i j : Fin n) (sub : part D (arcSet i j) ≤ H) :
    Chain H (gap i j) where
  v := (D.path i j).v
  inj := (D.path i j).inj
  adj t := by
    change H.Adj (D.v (seg i j t.castSucc)) (D.v (seg i j t.succ))
    rw [next_seg]
    exact part_le.mp sub _ (mem_arcSet.mpr (by rw [gap_seg]; exact t.isLt))

theorem route_cost (sub : part D (arcSet i j) ≤ H) :
    (route D i j sub).cost w = D.arc w i j := D.path_cost i j w

theorem route_start (sub : part D (arcSet i j) ≤ H) :
    (route D i j sub).start = D.v i := D.path_first i j

theorem route_finish (sub : part D (arcSet i j) ≤ H) :
    (route D i j sub).finish = D.v j := D.path_last i j

def promote (P : Chain H m) (sub : H ≤ T) : Chain T m :=
  ⟨P.v,P.inj,fun s => sub (P.adj s)⟩

theorem point_active (P : Chain H m) (l : 1 ≤ m) (s : Fin (m+1)) :
    P.v s ∈ H.support := by
  cases m with
  | zero => omega
  | succ m =>
    refine Fin.lastCases ?_ ?_ s
    · exact (P.adj (Fin.last m)).mem_support_right
    · exact fun t => (P.adj t).mem_support_left

structure Ear (H : SimpleGraph V) (D : Ring G n) (i j : Fin n) : Prop where
  between : Between (fun t => D.v t ∈ H.support) i j
  fresh : ¬ H.Adj (D.v i) (D.v (nxt i))

theorem Ear.outside (e : Ear H D i j) (hx : x ∈ arcSet i j) :
    ¬ H.Adj (D.v x) (D.v (nxt x)) := by
  by_cases h : i = x
  · subst x; exact e.fresh
  · exact fun a => e.between.inner x (gap_pos h) (mem_arcSet.mp hx) a.mem_support_left

theorem Ear.initial (h : Between (fun t => D.v t ∈ H.support) i j)
    (hx : x ∈ arcSet i j) (absent : ¬ H.Adj (D.v x) (D.v (nxt x))) : Ear H D i j := by
  refine ⟨h,fun edge => ?_⟩
  by_cases f : i = x
  · subst x; exact absent edge
  have l := mem_arcSet.mp hx
  have := gap_pos f
  have pos := gap_one D.three i
  exact h.inner _ (by omega) (by omega) edge.mem_support_right

structure Closes (H : SimpleGraph V) (w : V → V → ℕ) (p : ℕ)
    (D : Ring G n) (i j : Fin n) (R : Chain H m) : Prop where
  start : R.start = D.v i
  finish : R.finish = D.v j
  bound : 3*(D.arc w i j + R.cost w) < 4*p

theorem join_ear (hw : Weights w) (e : Ear H D i j) (R : Chain H m)
    (a : R.start = D.v i) (b : R.finish = D.v j) (le : H ≤ G) :
    ∃ k, ∃ Z : Ring G k, Z.mass w = D.arc w i j + R.cost w := by
  have pos := gap_pos e.between.ne
  have ne := D.inj.ne e.between.ne
  have r : 1 ≤ m := by
    cases m with
    | zero => exact (ne (a.symm.trans b)).elim
    | succ m => omega
  have aa : (D.path i j).start = (promote R le).start := (D.path_first ..).trans a.symm
  have bb : (D.path i j).finish = (promote R le).finish := (D.path_last ..).trans b.symm
  by_cases d : 2 ≤ gap i j
  · have dis : (D.path i j).Outside (promote R le) := by
      intro s t hs hs' eq
      apply e.between.inner (seg i j s) (by rwa [gap_seg]) (by rwa [gap_seg])
      change (D.path i j).v s ∈ H.support
      rw [eq]
      exact point_active R r t
    obtain ⟨Z,hZ⟩ := Chain.two_paths hw _ _ d r aa bb dis
    rw [Ring.path_cost] at hZ
    exact ⟨_,Z,hZ⟩
  · have eq : j = nxt i := gap_injective i (by rw [gap_one D.three]; omega)
    have big : 2 ≤ m := by
      cases m with
      | zero => omega
      | succ m =>
        cases m with
        | zero =>
          have f : H.Adj R.start R.finish := R.adj 0
          rw [a,b,eq] at f
          exact (e.fresh f).elim
        | succ n => omega
    have dis : (promote R le).Outside (D.path i j) := by
      intro s t hs hs' h
      by_cases z : t.val = 0
      · rw [show t = 0 from Fin.ext z] at h
        have l := (promote R le).inj (h.trans aa)
        subst s
        simp at hs
      · rw [show t = Fin.last _ by apply Fin.ext; rw [Fin.val_last]; omega] at h
        have l := (promote R le).inj (h.trans bb)
        subst s
        simp at hs'
    obtain ⟨Z,hZ⟩ := Chain.two_paths hw _ _ big pos aa.symm bb.symm dis
    rw [Ring.path_cost,Nat.add_comm ((promote R le).cost w)] at hZ
    exact ⟨_,Z,hZ⟩

theorem Paired.route (old : Paired H w p) (hw : Weights w) (u v : V)
    (hu : u ∈ H.support) (hv : v ∈ H.support) (ne : u ≠ v) :
    ∃ m, ∃ P : Chain H m, P.start = u ∧ P.finish = v ∧ 3 * P.cost w < 4*p := by
  obtain ⟨k,Y,small,⟨a,rfl⟩,⟨b,rfl⟩⟩ := old u hu v hv
  have sum := Y.arc_add w (show a ≠ b from fun e => ne (congrArg Y.v e))
  by_cases h : 3 * Y.arc w a b < 4*p
  · exact ⟨_,Y.path a b,Y.path_first ..,Y.path_last ..,by rw [Ring.path_cost]; exact h⟩
  · refine ⟨_,(Y.path b a).rev,?_,?_,?_⟩
    · rw [Chain.rev_start]; exact Y.path_last ..
    · rw [Chain.rev_finish]; exact Y.path_first ..
    · rw [Chain.cost_rev _ hw,Ring.path_cost]; omega

theorem small_ear (old : Paired H w p) (hw : Weights w) (gapG : Gaps G w p)
    (le : H ≤ T) (incl : T ≤ G) (e : Ear T D i j)
    (hi : D.v i ∈ H.support) (hj : D.v j ∈ H.support) (small : 3 * D.arc w i j ≤ 2*p) :
    ∃ m, ∃ R : Chain T m, Closes T w p D i j R := by
  obtain ⟨m,P,a,b,l⟩ := old.route hw _ _ hi hj (D.inj.ne e.between.ne)
  let R := promote P le
  obtain ⟨_,Z,hZ⟩ := join_ear hw e R a b incl
  have bound : 3 * R.cost w < 4*p := l
  have := gapG.first Z (by omega)
  exact ⟨m,R,a,b,by omega⟩

/-- No condition on the lengths of other cycles is built into this definition. -/
inductive Built (G : SimpleGraph V) (w : V → V → ℕ) (p : ℕ) : SimpleGraph V → Prop
  | seed {n : ℕ} (D : Ring G n) (short : 3 * D.mass w < 4*p) : Built G w p (trace D)
  | step {H : SimpleGraph V} {n m : ℕ} (built : Built G w p H) (D : Ring G n) (i j : Fin n)
      (ear : Ear H D i j) (R : Chain H m) (closes : Closes H w p D i j R) :
      Built G w p (H ⊔ part D (arcSet i j))

theorem Built.sub (b : Built G w p H) : H ≤ G := by
  induction b with
  | seed D _ => exact trace_le.mpr D.adj
  | step _ D _ _ _ _ _ ih => exact sup_le ih (part_le.mpr (fun t _ => D.adj t))

end Hobbs.Cluster
end FileCEar

-- Hobbs.R2.CCover
section FileCCover
/-! Section C. Complete a new short cycle one ear at a time. -/
open SimpleGraph
namespace Hobbs.Cluster
universe u
variable {V : Type u} {G H T : SimpleGraph V} {w : V → V → ℕ}
variable {p n : ℕ} {i j x : Fin n} {D : Ring G n}

/-- At a vertex outside the original prefix a partial addition of the
new cycle either uses both incident cycle edges or uses neither. -/
def Filled (H T : SimpleGraph V) (D : Ring G n) : Prop :=
  ∀ x, D.v x ∈ T.support → D.v x ∉ H.support →
    T.Adj (D.v x) (D.v (nxt x)) ∧ T.Adj (D.v (prv x)) (D.v x)

theorem Filled.ends (f : Filled H T D) (e : Ear T D i j) :
    D.v i ∈ H.support ∧ D.v j ∈ H.support := by
  constructor
  · by_contra h
    exact e.fresh (f i e.between.left h).1
  · by_contra h
    have b := (f j e.between.right h).2
    have pos := gap_pos e.between.ne
    have l : prv j ∈ arcSet i j := by
      rw [mem_arcSet]
      have g := gap_lt i j
      have a : gap i (prv j) + 1 < n := by
        by_contra! bad
        have t := gap_lt i (prv j)
        have m : nxt (prv j) = i := by
          apply Fin.ext
          rw [val_nxt]
          unfold gap at t bad
          split_ifs at * <;> omega
        rw [nxt_prv] at m
        exact e.between.ne m.symm
      have := gap_nxt a
      rw [nxt_prv] at this
      omega
    apply e.outside l
    rwa [nxt_prv]

theorem Filled.extend (f : Filled H T D) (a : D.v i ∈ H.support) (b : D.v j ∈ H.support) :
    Filled H (T ⊔ part D (arcSet i j)) D := by
  intro x hx outside
  rw [sup_support] at hx
  rcases hx with old | new
  · obtain ⟨u,v⟩ := f x old outside
    exact ⟨Or.inl u,Or.inl v⟩
  have eqi : x ≠ i := by rintro rfl; exact outside a
  have eqj : x ≠ j := by rintro rfl; exact outside b
  have h : gap i x < gap i j := by
    obtain ⟨y,t,ht,e⟩ := new
    have l := mem_arcSet.mp ht
    rcases e with e | e
    · rwa [← D.inj e.1]
    · have k := gap_lt i j
      have g := gap_nxt (show gap i t + 1 < n by omega)
      rw [D.inj e.2] at g
      have neq := (gap_injective i).ne eqj
      omega
  have l : prv x ∈ arcSet i j := by
    have t : gap i (prv x) < gap i x := by
      rw [show gap i (prv x) = gap i x - 1 by
        unfold gap
        rw [val_prv]
        split_ifs <;> omega]
      have := gap_pos (Ne.symm eqi)
      omega
    exact mem_arcSet.mpr (t.trans h)
  refine ⟨Or.inr ⟨x,mem_arcSet.mpr h,.inl ⟨rfl,rfl⟩⟩,Or.inr ?_⟩
  exact ⟨prv x,l,.inl ⟨rfl,congrArg D.v (nxt_prv x)⟩⟩

theorem complete_cycle [Fintype V] (hw : Weights w) (gapG : Gaps G w p)
    (old : Paired H w p) (built : Built G w p H)
    (short : 3 * D.mass w < 4*p)
    (many : ∃ a b, D.v a ∈ H.support ∧ D.v b ∈ H.support ∧ a ≠ b) :
    Built G w p (H ⊔ trace D) := by
  classical
  let U := Finset.univ.filter fun T : SimpleGraph V =>
    H ≤ T ∧ T ≤ H ⊔ trace D ∧ Built G w p T ∧ Filled H T D
  have mem (T : SimpleGraph V) :
      T ∈ U ↔ H ≤ T ∧ T ≤ H ⊔ trace D ∧ Built G w p T ∧ Filled H T D := by simp [U]
  have initial : H ∈ U := (mem H).mpr ⟨le_rfl,le_sup_left,built,fun _ h f => (f h).elim⟩
  obtain ⟨T,t,maximal⟩ := Finset.exists_maximal (s := U) ⟨H,initial⟩
  obtain ⟨le,top,bt,f⟩ := (mem T).mp t
  have many' : ∃ a b, D.v a ∈ T.support ∧ D.v b ∈ T.support ∧ a ≠ b := by
    obtain ⟨a,b,ha,hb,n⟩ := many
    exact ⟨a,b,support_mono le ha,support_mono le hb,n⟩
  have no_step {i j} (e : Ear T D i j) {m} (R : Chain T m) (r : Closes T w p D i j R) :
      False := by
    have below : part D (arcSet i j) ≤ trace D := part_le.mpr (fun t _ => trace_adj D t)
    have more : T ⊔ part D (arcSet i j) ∈ U :=
      (mem _).mpr ⟨le.trans le_sup_left,sup_le top (below.trans le_sup_right),
        bt.step D i j e R r,f.extend (f.ends e).1 (f.ends e).2⟩
    have now : part D (arcSet i j) ≤ T := le_sup_right.trans (maximal more le_sup_left)
    exact e.fresh (part_le.mp now i (mem_arcSet.mpr (by rw [gap_self]; exact gap_pos e.between.ne)))
  have long {i j} (e : Ear T D i j) : 2*p < 3 * D.arc w i j := by
    by_contra! h
    obtain ⟨m,R,r⟩ := small_ear old hw gapG le bt.sub e (f.ends e).1 (f.ends e).2 h
    exact no_step e R r
  have done : trace D ≤ T := by
    apply trace_le.mpr
    intro x
    by_contra absent
    obtain ⟨i,j,h,hx⟩ := between_exists (S := fun t => D.v t ∈ T.support) many' x
    have e := Ear.initial h hx absent
    have big := long e
    have included : part D (arcSet j i) ≤ T := by
      apply part_le.mpr
      intro y hy
      by_contra missing
      obtain ⟨a,b,g,gy⟩ := between_exists (S := fun t => D.v t ∈ T.support) many' y
      have other := long (Ear.initial g gy missing)
      have dis := g.away h gy (fun m => (gap_compl h.ne y).mp (mem_arcSet.mp hy) (mem_arcSet.mp m))
      have := arc_pair_le D w dis
      omega
    let R := (route D j i included).rev
    apply no_step e R
    refine ⟨?_,?_,?_⟩
    · unfold R
      rw [Chain.rev_start,route_finish]
    · unfold R
      rw [Chain.rev_finish,route_start]
    · unfold R
      rw [Chain.cost_rev _ hw,route_cost,D.arc_add w h.ne]
      exact short
  have eq := le_antisymm top (sup_le le done)
  exact eq ▸ bt

end Hobbs.Cluster
end FileCCover

-- Hobbs.R2.Cluster
section FileCluster
/-! Section C. Exact coverage of every nontrivial component of the short
part by a sequence of short ears, with no subdivision of weighted edges. -/
open SimpleGraph
namespace Hobbs.Cluster
universe u
variable {V : Type u} {G H : SimpleGraph V} {w : V → V → ℕ} {p n k : ℕ}

theorem self_covered (G : SimpleGraph V) (w : V → V → ℕ) (b : ℕ) :
    shortPart G w b ≤ shortPart (shortPart G w b) w b := by
  rintro x y ⟨n,Y,i,h,o⟩
  let D := restrict Y (trace_le.mpr (short_edge h))
  exact ⟨n,D,i,h,o⟩

theorem two_old [Fintype V] [DecidableRel G.Adj] (sub : ∀ x, G.degree x ≤ 3)
    {D : Ring G n} (u : V) (hu : u ∈ D.vertices) (old : u ∈ H.support)
    (pair : Paired H w p) (le : H ≤ G) :
    ∃ a b, D.v a ∈ H.support ∧ D.v b ∈ H.support ∧ a ≠ b := by
  obtain ⟨_,Y,_,uy,_⟩ := pair u old u old
  obtain ⟨a,b,⟨i,hi⟩,⟨j,hj⟩,ab⟩ :=
    between_many sub (D := D) (Y := Y.up le) ⟨u,hu,uy⟩
  change Y.v i = D.v a at hi
  change Y.v j = D.v b at hj
  exact ⟨a,b,hi ▸ (Y.adj i).mem_support_left,hj ▸ (Y.adj j).mem_support_left,ab⟩

/-- A component, kept on the ambient vertex type. Vertices outside the
component are isolated. -/
structure Component (G H : SimpleGraph V) (x : V) : Prop where
  sub : H ≤ G
  support : ∀ y, y ∈ H.support ↔ G.Reachable x y
  full : ∀ u ∈ H.support, ∀ v, G.Adj u v → H.Adj u v

theorem component [Fintype V] [DecidableRel G.Adj] (sub : ∀ x, G.degree x ≤ 3)
    (hw : Weights w) (gaps : Gaps G w p) (all : G ≤ shortPart G w (2*p))
    {x : V} (active : x ∈ G.support) :
    ∃ H, Component G H x ∧ Built G w p H ∧ Paired H w p := by
  classical
  let U := Finset.univ.filter fun H : SimpleGraph V =>
    x ∈ H.support ∧ Built G w p H ∧ Paired H w p
  have mem (H : SimpleGraph V) : H ∈ U ↔
      x ∈ H.support ∧ Built G w p H ∧ Paired H w p := by simp [U]
  have nonempty : U.Nonempty := by
    obtain ⟨v,e⟩ := active
    obtain ⟨_,Y,i,h,o⟩ := all e
    have small := gaps.first Y h
    refine ⟨trace Y,(mem _).mpr ⟨?_,Built.seed Y small,trace_paired small⟩⟩
    rcases o with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (trace_adj Y i).mem_support_left
    · exact (trace_adj Y i).mem_support_right
  obtain ⟨H,hm,maximal⟩ := Finset.exists_maximal nonempty
  obtain ⟨first,built,pair⟩ := (mem H).mp hm
  have full (u : V) (hu : u ∈ H.support) (v : V) (e : G.Adj u v) : H.Adj u v := by
    obtain ⟨_,D,t,h,o⟩ := all e
    have small := gaps.first D h
    have hit : u ∈ D.vertices := by
      rcases o with ⟨f,_⟩ | ⟨_,f⟩ <;> exact ⟨_,f⟩
    have ext := complete_cycle hw gaps pair built small (two_old sub u hit hu pair built.sub)
    have paired := Paired.extend sub hw gaps small pair built.sub ⟨u,hit,hu⟩
    have m : H ⊔ trace D ∈ U := (mem _).mpr ⟨support_mono le_sup_left first,ext,paired⟩
    have inc : trace D ≤ H := le_sup_right.trans (maximal m le_sup_left)
    rcases o with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact inc (trace_adj D t)
    · exact inc (trace_adj D t).symm
  refine ⟨H,⟨built.sub,?_,full⟩,built,pair⟩
  intro y
  constructor
  · intro hy
    obtain ⟨_,Y,_,⟨i,hi⟩,⟨j,hj⟩⟩ := pair x first y hy
    rw [← hj]
    exact cyclic_induction (fun t => G.Reachable x (Y.v t)) (i := i)
      (by rw [hi])
      (fun t h => h.trans (built.sub (Y.adj t)).reachable) j
  · intro r
    rw [reachable_iff_reflTransGen] at r
    induction r with
    | refl => exact first
    | tail _ a ih => exact (full _ ih _ a).mem_support_right

theorem build_connected [Fintype V] [DecidableRel G.Adj] (sub : ∀ x, G.degree x ≤ 3)
    (hw : Weights w) (gaps : Gaps G w p) (all : G ≤ shortPart G w (2*p))
    (conn : G.Connected) (active : G.support.Nonempty) :
    Built G w p G ∧ Paired G w p := by
  obtain ⟨x,hx⟩ := active
  obtain ⟨H,c,b,f⟩ := component sub hw gaps all hx
  have eq := le_antisymm c.sub (show G ≤ H from
    fun u v a => c.full u ((c.support u).mpr (conn x u)) v a)
  subst H
  exact ⟨b,f⟩

theorem ring_cover [Fintype V] [DecidableRel G.Adj] (sub : ∀ x, G.degree x ≤ 3)
    (hw : Weights w) (gaps : Gaps G w p) (Y : Ring (shortPart G w (2*p)) n) :
    ∃ H, Built (shortPart G w (2*p)) w p H ∧ Paired H w p ∧ trace Y ≤ H := by
  classical
  let K := shortPart G w (2*p)
  have le : K ≤ G := shortPart_le ..
  have degree (v : V) : K.degree v ≤ 3 := (K.degree_le_of_le le).trans (sub v)
  let i : Fin n := ⟨0,lt_of_lt_of_le (by decide) Y.three⟩
  obtain ⟨H,c,b,f⟩ := component degree hw (gaps.mono le) (self_covered ..)
    (Y.adj i).mem_support_left
  have valid (t : Fin n) : Y.v t ∈ H.support :=
    cyclic_induction (fun s => Y.v s ∈ H.support) (i := i) ((c.support _).mpr .rfl)
      (fun s h => (c.full _ h _ (Y.adj s)).mem_support_right) t
  exact ⟨H,b,f,trace_le.mpr (fun s => c.full _ (valid s) _ (Y.adj s))⟩

theorem kept_cover [Fintype V] [DecidableRel G.Adj] (sub : ∀ x, G.degree x ≤ 3)
    (hw : Weights w) (ha : Avoids G w) (hk : 3 ≤ k)
    (keep : Keeps G H w) (high : High H w (2^k))
    (Y : Ring (shortPart H w (2*(2^k))) n) :
    ∃ T, Built (shortPart H w (2*(2^k))) w (2^k) T ∧
      Paired T w (2^k) ∧ trace Y ≤ T := by
  classical
  have degree (v : V) : H.degree v ≤ 3 := (H.degree_le_of_le keep.sub).trans (sub v)
  exact ring_cover degree hw (Gaps.of_high hw ha hk keep high) Y

end Hobbs.Cluster
end FileCluster

-- Hobbs.R2.CFirst
section FileCFirst
/-! Section C. Extract the first long ring and a single new edge
present on every long ring of this prefix. -/
open SimpleGraph
namespace Hobbs.Cluster
universe u
variable {V : Type u} {G H T : SimpleGraph V} {w : V → V → ℕ}
variable {p n m : ℕ} {i j x : Fin n} {D : Ring G n} {Y : Ring H m}

def On (Y : Ring H m) (x y : V) (t : Fin m) : Prop :=
  (Y.v t = x ∧ Y.v (nxt t) = y) ∨ (Y.v t = y ∧ Y.v (nxt t) = x)

theorem on_unique {x y : V} {a b : Fin m} (ha : On Y x y a) (hb : On Y x y b) : a = b := by
  have flip {a b : Fin m} (e : Y.v a = Y.v (nxt b)) (f : Y.v (nxt a) = Y.v b) :
      False := by
    have k := Y.inj f
    have h := Y.inj e
    rw [← k] at h
    exact prv_ne_nxt Y.three (nxt a) (by rw [prv_nxt]; exact h)
  rcases ha with ⟨h,g⟩ | ⟨h,g⟩ <;> rcases hb with ⟨k,l⟩ | ⟨k,l⟩
  · exact Y.inj (h.trans k.symm)
  · exact (flip (h.trans l.symm) (g.trans k.symm)).elim
  · exact (flip (h.trans l.symm) (g.trans k.symm)).elim
  · exact Y.inj (h.trans k.symm)

theorem mass_mono (hw : Weights w) (le : trace Y ≤ trace D) :
    Y.mass w ≤ D.mass w := by
  have pick (a : Fin m) : ∃ t, On D (Y.v a) (Y.v (nxt a)) t := by
    obtain ⟨t,_,e⟩ := le (trace_adj Y a)
    exact ⟨t,e⟩
  choose f h using pick
  have inv (a : Fin m) : On Y (D.v (f a)) (D.v (nxt (f a))) a := by
    rcases h a with ⟨e,r⟩ | ⟨e,r⟩
    · exact .inl ⟨e.symm,r.symm⟩
    · exact .inr ⟨r.symm,e.symm⟩
  have inj : Function.Injective f := by
    intro a b eq
    have k := inv b
    rw [← eq] at k
    exact on_unique (inv a) k
  have eq (t : Fin m) : Y.edge w t = D.edge w (f t) := by
    unfold Ring.edge
    rcases h t with ⟨e,r⟩ | ⟨e,r⟩
    · rw [e,r]
    · rw [e,r,hw.symm]
  change (∑ t, Y.edge w t) ≤ ∑ t, D.edge w t
  simp_rw [eq]
  rw [← Finset.sum_image inj.injOn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)

theorem side {z : V} (h : (trace D).Adj (D.v x) z) :
    z = D.v (prv x) ∨ z = D.v (nxt x) := by
  obtain ⟨t,_,⟨a,b⟩ | ⟨a,b⟩⟩ := h
  · exact Or.inr (b.symm.trans (congrArg (fun s => D.v (nxt s)) (D.inj a)))
  · left
    rw [← a,← D.inj b,prv_nxt]

theorem sides_forced {u a b : V}
    (neighbors : ∀ z, H.Adj u z → z = a ∨ z = b) (h : u ∈ Y.vertices) :
    (trace Y).Adj u a ∧ (trace Y).Adj u b := by
  obtain ⟨t,rfl⟩ := h
  have e := trace_adj Y (prv t)
  rw [nxt_prv] at e
  have f := trace_adj Y t
  have ne := Y.sides_distinct t
  rcases neighbors _ (Y.back t) with h | h <;> rcases neighbors _ (Y.adj t) with g | g
  · exact (ne (h.trans g.symm)).elim
  · exact ⟨h ▸ e.symm,g ▸ f⟩
  · exact ⟨g ▸ f,h ▸ e.symm⟩
  · exact (ne (h.trans g.symm)).elim

theorem Ear.forced (e : Ear H D i j) (Y : Ring (H ⊔ part D (arcSet i j)) m)
    (pos : 0 < gap i x) (lt : gap i x < gap i j) :
    (trace Y).Adj (D.v x) (D.v (nxt x)) ↔ (trace Y).Adj (D.v (prv x)) (D.v x) := by
  have nb (z : V) (a : (H ⊔ part D (arcSet i j)).Adj (D.v x) z) :
      z = D.v (prv x) ∨ z = D.v (nxt x) := by
    rcases a with a | a
    · exact (e.between.inner x pos lt a.mem_support_left).elim
    · exact side (((part_le (H := trace D)).mpr (fun t _ => trace_adj D t)) a)
  constructor
  · intro a
    exact (sides_forced nb ((trace_support Y) ▸ a.mem_support_left : D.v x ∈ Y.vertices)).1.symm
  · intro a
    exact (sides_forced nb ((trace_support Y) ▸ a.mem_support_right : D.v x ∈ Y.vertices)).2

theorem Ear.passes (e : Ear H D i j) (Y : Ring (H ⊔ part D (arcSet i j)) m)
    (hx : x ∈ arcSet i j) :
    (trace Y).Adj (D.v x) (D.v (nxt x)) ↔ (trace Y).Adj (D.v i) (D.v (nxt i)) := by
  have go (r : ℕ) (hr : r < gap i j) :
      (trace Y).Adj (D.v (seg i j ⟨r,by omega⟩)) (D.v (nxt (seg i j ⟨r,by omega⟩))) ↔
        (trace Y).Adj (D.v i) (D.v (nxt i)) := by
    induction r with
    | zero => rw [seg_first _ rfl]
    | succ r ih =>
      let t : Fin (gap i j) := ⟨r,by omega⟩
      change (trace Y).Adj (D.v (seg i j t.succ)) (D.v (nxt (seg i j t.succ))) ↔ _
      rw [e.forced Y (by rw [gap_seg,Fin.val_succ]; omega)
        (by rw [gap_seg]; exact hr), next_seg,prv_nxt]
      exact ih (by omega)
  have l := mem_arcSet.mp hx
  have h := go _ l
  rwa [show seg i j ⟨gap i x,by omega⟩ = x from gap_injective i (by rw [gap_seg])] at h

theorem Ear.dichotomy (e : Ear H D i j) (Y : Ring (H ⊔ part D (arcSet i j)) m) :
    trace Y ≤ H ∨ part D (arcSet i j) ≤ trace Y := by
  by_cases h : (trace Y).Adj (D.v i) (D.v (nxt i))
  · exact .inr (part_le.mpr (fun t ht => (e.passes Y ht).mpr h))
  · left
    apply trace_le.mpr
    intro a
    rcases Y.adj a with old | ⟨t,ht,eq⟩
    · exact old
    · exfalso
      apply h
      apply (e.passes Y ht).mp
      rcases eq with ⟨u,v⟩ | ⟨u,v⟩
      · rw [u,v]; exact trace_adj Y a
      · rw [u,v]; exact (trace_adj Y a).symm

def Bounded (H : SimpleGraph V) (w : V → V → ℕ) (p : ℕ) : Prop :=
  ∀ ⦃m⦄ (Y : Ring H m), 3 * Y.mass w < 8*p

structure First (H : SimpleGraph V) (D : Ring G n) (i j : Fin n)
    (w : V → V → ℕ) (p : ℕ) {m : ℕ} (Q : Ring (H ⊔ part D (arcSet i j)) m) : Prop where
  built : Built G w p H
  bound : Bounded H w p
  ear : Ear H D i j
  closes : ∃ t, ∃ R : Chain H t, Closes H w p D i j R
  long : 4*p < Q.mass w
  least : ∀ ⦃t⦄ (Y : Ring (H ⊔ part D (arcSet i j)) t),
    Y.mass w < Q.mass w → 3*Y.mass w < 8*p
  includes : part D (arcSet i j) ≤ trace Q

theorem first_long (hw : Weights w) (gapG : Gaps G w p) (b : Built G w p T)
    (bad : ¬ Bounded T w p) :
    ∃ H : SimpleGraph V, ∃ n, ∃ D : Ring G n, ∃ i j : Fin n, ∃ m,
      ∃ Q : Ring (H ⊔ part D (arcSet i j)) m, First H D i j w p Q := by
  induction b with
  | seed D small =>
    apply (bad ?_).elim
    intro m Y
    have := mass_mono hw (D := D) (trace_le.mpr Y.adj)
    omega
  | @step H n m built D i j ear R closes ih =>
    by_cases old : Bounded H w p
    · have incl : H ⊔ part D (arcSet i j) ≤ G := (built.step D i j ear R closes).sub
      unfold Bounded at bad
      push Not at bad
      obtain ⟨_,Q,large,min⟩ := least_ring w (G := H ⊔ part D (arcSet i j))
        (fun x => 8*p ≤ 3*x) bad
      have long : 4*p < Q.mass w := by
        by_contra! f
        exact large.not_gt ((gapG.mono incl).second Q f)
      have full := (ear.dichotomy Q).resolve_left
        (fun l => large.not_gt (old (restrict Q l)))
      exact ⟨H,n,D,i,j,_,Q,built,old,ear,⟨m,R,closes⟩,long,
        fun _ Y l => lt_of_not_ge (fun g => l.not_ge (min Y g)),full⟩
    · exact ih old

end Hobbs.Cluster
end FileCFirst

-- Hobbs.R2.Diameter
section FileDiameter
/-! Section D. Delete only the edges of the chosen rim. In a subcubic graph
each remaining component meets the rim at leaves. This treats single chords
and bridges with internal vertices uniformly, without subdividing edges. -/

open SimpleGraph
namespace Hobbs
universe u
variable {V : Type u} {G J : SimpleGraph V} {w : V → V → ℕ}
variable {n m p : ℕ} {i j : Fin n} {x y : V}

def route (w : V → V → ℕ) (P : J.Walk x y) : ℕ :=
  ∑ t : Fin P.length, w (P.getVert t.val) (P.getVert (t.val + 1))

def Chain.ofPath (le : J ≤ G) (P : J.Walk x y) (h : P.IsPath) : Chain G P.length where
  v i := P.getVert i.val
  inj := by
    intro a b hab
    exact Fin.ext (h.getVert_injOn (by simp only [Set.mem_ofPred_eq]; omega)
      (by simp only [Set.mem_ofPred_eq]; omega) hab)
  adj i := le (P.adj_getVert_succ i.isLt)

namespace Ring

def Longest (C : Ring G n) (w : V → V → ℕ) : Prop :=
  ∀ ⦃m⦄ (Y : Ring G m), Y.mass w ≤ C.mass w

theorem exists_longest [Fintype V] (hw : Weights w) (C : Ring G n) :
    ∃ m, ∃ Y : Ring G m, Y.Longest w := by
  classical
  let b := 2 * Fintype.card V
  have bound {k} (Y : Ring G k) : Y.mass w ≤ b :=
    (Y.mass_bounds w hw).2.trans (Nat.mul_le_mul_left 2 Y.card_le)
  have ex : ∃ a, ∃ k, ∃ Y : Ring G k, b - Y.mass w = a := ⟨_, _, C, rfl⟩
  obtain ⟨k,Y,hY⟩ := Nat.find_spec ex
  refine ⟨k,Y,?_⟩
  intro d Z
  have := Nat.find_min' ex (m := b - Z.mass w) ⟨_,Z,rfl⟩
  have := bound Z
  omega

/-- The spanning graph obtained by removing exactly the rim edges. -/
def off (C : Ring G n) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ (∀ a, C.v a = x → C.v (nxt a) ≠ y) ∧
    (∀ a, C.v a = y → C.v (nxt a) ≠ x)
  symm := ⟨fun _ _ e => ⟨e.1.symm, e.2.2, e.2.1⟩⟩
  loopless := ⟨fun _ e => e.1.ne rfl⟩

theorem off_le (C : Ring G n) : C.off ≤ G := fun _ _ e => e.1

open scoped Classical in
noncomputable def ports (C : Ring G n) (x : V) : Finset (Fin n) :=
  Finset.univ.filter fun i => C.off.Reachable x (C.v i)

variable {C : Ring G n}

@[simp] theorem mem_ports : i ∈ C.ports x ↔ C.off.Reachable x (C.v i) := by
  simp [ports]

theorem ports_connected (a : i ∈ C.ports x) (b : j ∈ C.ports x) :
    C.off.Reachable (C.v i) (C.v j) :=
  (mem_ports.mp a).symm.trans (mem_ports.mp b)

theorem ports_equal (a : i ∈ C.ports x) (b : i ∈ C.ports y) :
    C.ports x = C.ports y := by
  have e := (mem_ports.mp a).trans (mem_ports.mp b).symm
  ext j
  rw [mem_ports, mem_ports]
  exact ⟨e.symm.trans, e.trans⟩

theorem off_not_sides (e : C.off.Adj (C.v i) y) :
    C.v (prv i) ≠ y ∧ C.v (nxt i) ≠ y := by
  refine ⟨?_, e.2.1 i rfl⟩
  intro h
  exact e.2.2 (prv i) h (by rw [nxt_prv])

theorem off_unique [Fintype V] [DecidableRel G.Adj] (sub : ∀ v, G.degree v ≤ 3)
    (e : C.off.Adj (C.v i) x) (f : C.off.Adj (C.v i) y) : x = y := by
  by_contra ne
  have big : 3 < (G.neighborFinset (C.v i)).card := by
    refine Finset.three_lt_card_iff.mpr ⟨C.v (prv i), C.v (nxt i), x, y, ?_, ?_, ?_, ?_,
      C.sides_distinct i, (off_not_sides e).1, (off_not_sides f).1,
      (off_not_sides e).2, (off_not_sides f).2, ne⟩
    · exact (mem_neighborFinset ..).mpr (C.back i)
    · exact (mem_neighborFinset ..).mpr (C.adj i)
    · exact (mem_neighborFinset ..).mpr e.1
    · exact (mem_neighborFinset ..).mpr f.1
  exact big.not_ge (sub _)

section
variable [Fintype V] [DecidableRel G.Adj] (sub : ∀ v, G.degree v ≤ 3)
include sub

theorem off_away (P : Chain C.off m) (s : Fin (m+1)) (l : 0 < s.val) (r : s.val < m) :
    P.v s ∉ C.vertices := by
  rintro ⟨a,h⟩
  let u : Fin m := ⟨s.val-1, by omega⟩
  let v : Fin m := ⟨s.val, r⟩
  have e := (P.adj u).symm
  have f := P.adj v
  rw [show u.succ = s by apply Fin.ext; simp [u]; omega, ← h] at e
  rw [show v.castSucc = s from rfl, ← h] at f
  have h' := congrArg Fin.val (P.inj (off_unique sub e f))
  simp [u,v] at h'

/-- Both complementary cycles as actual rings. No marked-cycle hypothesis
is required, and a one-edge route is necessarily a genuine chord. -/
theorem off_cycles (hw : Weights w) (ne : i ≠ j) (P : J.Walk (C.v i) (C.v j))
    (hp : P.IsPath) (le : J ≤ C.off) :
    (∃ A : Ring G (P.length + gap i j), A.mass w = route w P + C.arc w i j) ∧
    (∃ B : Ring G (P.length + gap j i), B.mass w = route w P + C.arc w j i) := by
  have st : P.getVert 0 = C.v i := by simp
  have en : P.getVert P.length = C.v j := by simp
  by_cases h : 2 ≤ P.length
  · have e : Excursion C i j (Chain.ofPath (le.trans C.off_le) P hp) :=
      ⟨ne,h,st,en,fun s => off_away sub (Chain.ofPath le P hp) s⟩
    exact e.cycles hw
  · have l : P.length = 1 := by
      by_contra bad
      rw [show P.length = 0 by omega,st] at en
      exact ne (C.inj en)
    have e := le (P.adj_getVert_succ (show 0 < P.length by omega))
    rw [l] at en
    rw [st, show 0+1 = 1 from rfl, en] at e
    have d := gap_at_least_two ne (fun eq => (off_not_sides e).2 (congrArg C.v eq.symm))
    have f := gap_at_least_two ne.symm
      (fun eq => (off_not_sides e.symm).2 (congrArg C.v eq.symm))
    have cost : route w P = w (C.v i) (C.v j) := by
      unfold route
      rw [l, Fin.sum_univ_one]
      exact congrArg₂ w st en
    rw [cost,l,Nat.add_comm 1 (gap i j),Nat.add_comm 1 (gap j i)]
    exact ⟨⟨C.cut d e.1.symm, by rw [mass_cut, hw.symm, Nat.add_comm]⟩,
      ⟨C.cut f e.1, by rw [mass_cut, Nat.add_comm]⟩⟩

theorem Longest.off_bounds (long : C.Longest w) (hw : Weights w) (hg : High G w p)
    (ne : i ≠ j) (P : J.Walk (C.v i) (C.v j)) (hp : P.IsPath) (le : J ≤ C.off) :
    p < route w P + min (C.arc w i j) (C.arc w j i) ∧
    route w P ≤ min (C.arc w i j) (C.arc w j i) ∧
    2 * route w P ≤ C.mass w := by
  obtain ⟨⟨A,ha⟩,⟨B,hb⟩⟩ := off_cycles sub hw ne P hp le
  have := C.arc_add w ne
  have := long A
  have := long B
  have := hg A
  have := hg B
  omega

theorem Longest.port_spacing (long : C.Longest w) (hw : Weights w) (hg : High G w p)
    (a : i ∈ C.ports x) (b : j ∈ C.ports x) (ne : i ≠ j) :
    p < 2 * C.arc w i j := by
  obtain ⟨P,hp⟩ := (ports_connected a b).exists_isPath
  have := long.off_bounds sub hw hg ne P hp le_rfl
  omega

theorem Longest.port_packing (long : C.Longest w) (hw : Weights w) (hg : High G w p)
    (x : V) : (C.ports x).card * (p/2+1) ≤ C.mass w :=
  C.packing (by have := hg C; omega) (C.ports x) id
    (fun _ a _ b ne => by have := long.port_spacing sub hw hg a b ne; simp only [id]; omega)

theorem Longest.port_bounds (long : C.Longest w) (hw : Weights w) (hg : High G w p)
    (x : V) (cap : 3 * C.mass w < 8*p) :
    (C.ports x).card ≤ 5 ∧ (3 * C.mass w < 4*p → (C.ports x).card ≤ 2) := by
  have h := long.port_packing sub hw hg x
  constructor
  · by_contra! f
    have := (Nat.mul_le_mul_right (p/2+1) (show 6 ≤ (C.ports x).card by omega)).trans h
    omega
  · intro hi
    by_contra! f
    have := (Nat.mul_le_mul_right (p/2+1) (show 3 ≤ (C.ports x).card by omega)).trans h
    omega

end
end Ring
end Hobbs
end FileDiameter

-- Hobbs.R2.DFourPoint
section FileDFourPoint
/-! The weighted four-point inequality on an arbitrary spanning forest.
Two intersecting routes can exchange tails. In a forest, if one pairing is
vertex-disjoint, the other pairings must intersect. -/

open SimpleGraph
namespace Hobbs
universe u
variable {V : Type u} {G T : SimpleGraph V} {w : V → V → ℕ}
variable {a b c d x : V}

theorem route_darts (w : V → V → ℕ) (P : G.Walk a b) :
    route w P = (P.darts.map (fun t => w t.fst t.snd)).sum := by
  induction P with
  | nil => unfold route; rw [Walk.length_nil, Fin.sum_univ_zero]; rfl
  | cons h P ih =>
    rw [Walk.darts_cons, List.map_cons, List.sum_cons, ← ih]
    unfold route
    rw [Walk.length_cons, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, Walk.getVert_zero, Walk.getVert_cons_succ]

theorem route_append (w : V → V → ℕ) (P : G.Walk a b) (Q : G.Walk b c) :
    route w (P.append Q) = route w P + route w Q := by
  rw [route_darts, Walk.darts_append, List.map_append, List.sum_append, route_darts, route_darts]

theorem route_reverse (hw : Weights w) (P : G.Walk a b) :
    route w P.reverse = route w P := by
  rw [route_darts, Walk.darts_reverse, List.map_reverse, List.sum_reverse, List.map_map, route_darts]
  have e : (fun t : G.Dart => w t.fst t.snd) ∘ Dart.symm =
      (fun t : G.Dart => w t.fst t.snd) := funext fun d => hw.symm d.snd d.fst
  rw [e]

theorem route_bypass [DecidableEq V] (w : V → V → ℕ) (P : G.Walk a b) :
    route w P.bypass ≤ route w P := by
  rw [route_darts, route_darts]
  exact (P.darts_bypass_sublist_darts.map _).sum_le_sum (fun _ _ => Nat.zero_le _)

/-- A path in a forest is forced inside every walk with the same ends. -/
theorem forest_path_forced [DecidableEq V] (forest : T.IsAcyclic)
    {P : T.Walk a b} (simple : P.IsPath) (Q : T.Walk a b) : P = Q.bypass :=
  congrArg Subtype.val ((forest.subsingleton_path a b).elim ⟨P,simple⟩ Q.toPath)

theorem forest_route_le (w : V → V → ℕ) (forest : T.IsAcyclic)
    {P : T.Walk a b} (simple : P.IsPath) (Q : T.Walk a b) : route w P ≤ route w Q := by
  classical
  rw [forest_path_forced forest simple Q]
  exact route_bypass w Q

private theorem exits_support (P : G.Walk a b) (S : List V) (ha : a ∈ S) (hb : b ∉ S) :
    ∃ u v, s(u,v) ∈ P.edges ∧ u ∈ S ∧ v ∉ S := by
  induction P with
  | nil => exact (hb ha).elim
  | @cons a x b e Q ih =>
    by_cases h : x ∈ S
    · obtain ⟨u,v,mem,hu,hv⟩ := ih h hb
      exact ⟨u,v, by simp [mem],hu,hv⟩
    · exact ⟨a,x,by simp,ha,h⟩

theorem forest_pairing (forest : T.IsAcyclic)
    (A : T.Walk a b) (B : T.Walk c d) {U : T.Walk a d} (simple : U.IsPath)
    (W : T.Walk c b) :
    (∃ x, x ∈ A.support ∧ x ∈ B.support) ∨ (∃ x, x ∈ U.support ∧ x ∈ W.support) := by
  classical
  by_cases h : ∃ x, x ∈ A.support ∧ x ∈ B.support
  · exact Or.inl h
  right
  have dis : d ∉ A.support := fun hd => h ⟨_,hd,B.end_mem_support⟩
  obtain ⟨u,v,e,hu,hv⟩ := exits_support U A.support A.start_mem_support dis
  let L := (A.append W.reverse).append B
  have mem : s(u,v) ∈ L.edges := L.edges_bypass_subset_edges
    (by rw [← forest_path_forced forest simple L]; exact e)
  simp only [L, Walk.edges_append, Walk.edges_reverse, List.mem_append, List.mem_reverse] at mem
  rcases mem with (m | m) | m
  · exact (hv (A.snd_mem_support_of_mem_edges m)).elim
  · exact ⟨u,U.fst_mem_support_of_mem_edges e,W.fst_mem_support_of_mem_edges m⟩
  · exact (h ⟨u,hu,B.fst_mem_support_of_mem_edges m⟩).elim

theorem forest_exchange (hw : Weights w) (forest : T.IsAcyclic)
    {P : T.Walk a c} {Q : T.Walk b d} (hp : P.IsPath) (hq : Q.IsPath)
    (A : T.Walk a b) (B : T.Walk c d)
    (meet : ∃ x, x ∈ A.support ∧ x ∈ B.support) :
    route w P + route w Q ≤ route w A + route w B := by
  obtain ⟨x,h,k⟩ := meet
  obtain ⟨A₁,A₂,rfl⟩ := A.mem_support_iff_exists_append.mp h
  obtain ⟨B₁,B₂,rfl⟩ := B.mem_support_iff_exists_append.mp k
  have g := forest_route_le w forest hp (A₁.append B₁.reverse)
  have j := forest_route_le w forest hq (A₂.reverse.append B₂)
  rw [route_append, route_reverse hw] at g j
  rw [route_append, route_append]
  omega

theorem forest_four_point (hw : Weights w) (forest : T.IsAcyclic)
    {P : T.Walk a c} {Q : T.Walk b d} (hp : P.IsPath) (hq : Q.IsPath)
    (A : T.Walk a b) (B : T.Walk c d) {U : T.Walk a d} (hu : U.IsPath)
    (W : T.Walk c b) :
    route w P + route w Q ≤ max (route w A + route w B) (route w U + route w W) := by
  rcases forest_pairing forest A B hu W with h | h
  · exact le_max_of_le_left (forest_exchange hw forest hp hq A B h)
  · have q := forest_exchange hw forest hp hq.reverse U W h
    rw [route_reverse hw] at q
    exact le_max_of_le_right q

end Hobbs
end FileDFourPoint

-- Hobbs.R2.DPorts
section FileDPorts
/-! Four-port bounds and shortest weighted distances in the actual graph
left after deleting the rim edges. -/

open SimpleGraph
namespace Hobbs
universe u
variable {V : Type u} {G J : SimpleGraph V} {w : V → V → ℕ}
variable {n m p : ℕ} {i j k l r : Fin n} {x y z : V}

theorem route_bounds (hw : Weights w) (P : G.Walk x y) :
    P.length ≤ route w P ∧ route w P ≤ 2*P.length := by
  have each (d : G.Dart) : 1 ≤ w d.fst d.snd ∧ w d.fst d.snd ≤ 2 := by
    have := hw.cases d.fst d.snd
    omega
  rw [route_darts]
  induction P with
  | nil => simp
  | cons h P ih =>
    rw [Walk.length_cons, Walk.darts_cons, List.map_cons, List.sum_cons]
    have := each ⟨⟨_,_⟩,h⟩
    omega

theorem route_mono (le : J ≤ G) (w : V → V → ℕ) (P : J.Walk x y) :
    route w (P.map (.ofLE le)) = route w P := by
  simp [route, Walk.getVert_map]
  rw [Walk.length_map]

noncomputable def shortest (G : SimpleGraph V) (w : V → V → ℕ) (x y : V) : ℕ :=
  sInf {d | ∃ P : G.Walk x y, route w P = d}

theorem shortest_le (w : V → V → ℕ) (P : G.Walk x y) : shortest G w x y ≤ route w P :=
  Nat.sInf_le (s := {d | ∃ P : G.Walk x y, route w P = d}) ⟨P,rfl⟩

theorem shortest_path (w : V → V → ℕ) (h : G.Reachable x y) :
    ∃ P : G.Walk x y, P.IsPath ∧ route w P = shortest G w x y := by
  classical
  obtain ⟨Q⟩ := h
  obtain ⟨P,hP⟩ := Nat.sInf_mem (s := {d | ∃ P : G.Walk x y, route w P = d})
    ⟨_,Q,rfl⟩
  exact ⟨P.bypass,P.bypass_isPath,le_antisymm ((route_bypass w P).trans hP.le)
    (shortest_le w P.bypass)⟩

theorem shortest_triangle (w : V → V → ℕ) (h : G.Reachable x y) (g : G.Reachable y z) :
    shortest G w x z ≤ shortest G w x y + shortest G w y z := by
  obtain ⟨P,_,a⟩ := shortest_path w h
  obtain ⟨Q,_,b⟩ := shortest_path w g
  have := shortest_le w (P.append Q)
  rwa [route_append,a,b] at this

theorem shortest_symm (hw : Weights w) (h : G.Reachable x y) :
    shortest G w x y = shortest G w y x := by
  obtain ⟨P,_,a⟩ := shortest_path w h
  obtain ⟨Q,_,b⟩ := shortest_path w h.symm
  have u := shortest_le w Q.reverse
  have v := shortest_le w P.reverse
  rw [route_reverse hw,b] at u
  rw [route_reverse hw,a] at v
  exact le_antisymm u v

namespace Ring

noncomputable def offDist (C : Ring G n) (w : V → V → ℕ) (i j : Fin n) :=
  shortest C.off w (C.v i) (C.v j)

variable {C : Ring G n}

theorem offDist_path (w : V → V → ℕ) (a : i ∈ C.ports x) (b : j ∈ C.ports x) :
    ∃ P : C.off.Walk (C.v i) (C.v j), P.IsPath ∧ route w P = C.offDist w i j :=
  shortest_path w (ports_connected a b)

theorem offDist_le (le : J ≤ C.off) (w : V → V → ℕ) (P : J.Walk (C.v i) (C.v j)) :
    C.offDist w i j ≤ route w P :=
  (shortest_le w (P.map (.ofLE le))).trans (route_mono le w P).le

theorem offDist_triangle (w : V → V → ℕ) (a : i ∈ C.ports x) (b : j ∈ C.ports x)
    (c : k ∈ C.ports x) : C.offDist w i k ≤ C.offDist w i j + C.offDist w j k :=
  shortest_triangle w (ports_connected a b) (ports_connected b c)

theorem offDist_symm (hw : Weights w) (a : i ∈ C.ports x) (b : j ∈ C.ports x) :
    C.offDist w i j = C.offDist w j i :=
  shortest_symm hw (ports_connected a b)

section
variable [Fintype V] [DecidableRel G.Adj] (sub : ∀ v, G.degree v ≤ 3)
include sub

/-- Four distinct ports in any order. No cyclic ordering is needed for
this version. The spanning forest is chosen simultaneously for all pairs. -/
theorem Longest.off_four_point (long : C.Longest w) (hw : Weights w) (hg : High G w p)
    (a : i ∈ C.ports x) (b : j ∈ C.ports x) (c : k ∈ C.ports x) (d : l ∈ C.ports x)
    (ij : i ≠ j) (jk : j ≠ k) (kl : k ≠ l) (li : l ≠ i) :
    C.offDist w i k + C.offDist w j l ≤
      max (C.arc w i j + C.arc w k l) (C.arc w j k + C.arc w l i) := by
  obtain ⟨T,le,forest,eq⟩ := C.off.exists_isAcyclic_reachable_eq_le
  have pairs {s t} (hs : s ∈ C.ports x) (ht : t ∈ C.ports x) :
      ∃ P : T.Walk (C.v s) (C.v t), P.IsPath := by
    apply Reachable.exists_isPath
    rw [eq]
    exact ports_connected hs ht
  obtain ⟨P,hp⟩ := pairs a c
  obtain ⟨Q,hq⟩ := pairs b d
  obtain ⟨A,ha⟩ := pairs a b
  obtain ⟨B,hb⟩ := pairs c d
  obtain ⟨U,hu⟩ := pairs a d
  obtain ⟨W,hw'⟩ := pairs c b
  have step := forest_four_point hw forest hp hq A B hu W
  have la := (long.off_bounds sub hw hg ij A ha le).2.1
  have lb := (long.off_bounds sub hw hg kl B hb le).2.1
  have lu := (long.off_bounds sub hw hg li.symm U hu le).2.1
  have lw := (long.off_bounds sub hw hg jk.symm W hw' le).2.1
  refine (Nat.add_le_add (offDist_le le w P) (offDist_le le w Q)).trans (step.trans ?_)
  apply max_le_max
  · exact Nat.add_le_add (le_trans la (min_le_left ..)) (le_trans lb (min_le_left ..))
  · rw [Nat.add_comm (route w U)]
    exact Nat.add_le_add (le_trans lw (min_le_right ..)) (le_trans lu (min_le_right ..))

private theorem diagonal_lower (hw : Weights w)
    (first : ∀ ⦃m⦄ (Y : Ring G m), Y.mass w ≤ 2*p → 3*Y.mass w < 4*p)
    (cap : 3 * C.mass w < 8*p)
    (a : i ∈ C.ports x) (b : j ∈ C.ports x) (ne : i ≠ j)
    (lo : p < C.arc w i j) (hi : 3*p < 2*C.arc w j i) :
    5*p < 6 * C.offDist w i j := by
  obtain ⟨P,hP,h⟩ := offDist_path w a b
  obtain ⟨⟨A,hA⟩,⟨B,hB⟩⟩ := off_cycles sub hw ne P hP le_rfl
  have := C.arc_add w ne
  have := first A
  have := first B
  omega

/-- The last gap of a cyclically ordered quadruple is shorter than p,
in the original (unscaled) weights. -/
theorem Longest.port_gap (long : C.Longest w) (hw : Weights w) (hg : High G w p)
    (first : ∀ ⦃m⦄ (Y : Ring G m), Y.mass w ≤ 2*p → 3*Y.mass w < 4*p)
    (cap : 3 * C.mass w < 8*p)
    (a : i ∈ C.ports x) (b : j ∈ C.ports x) (c : k ∈ C.ports x) (d : l ∈ C.ports x)
    (ij : i ≠ j) (o : gap i j < gap i k) (q : gap i k < gap i l) :
    C.arc w l i < p := by
  by_contra! wide
  have jk : j ≠ k := fun e => o.ne (congrArg (gap i) e)
  have kl : k ≠ l := fun e => q.ne (congrArg (gap i) e)
  have jl : j ≠ l := fun e => (o.trans q).ne (congrArg (gap i) e)
  have ik : i ≠ k := by rintro rfl; simp at o
  have li : l ≠ i := by rintro rfl; simp at q
  have t₁ := long.port_spacing sub hw hg a b ij
  have t₂ := long.port_spacing sub hw hg b c jk
  have t₃ := long.port_spacing sub hw hg c d kl
  have eq₁ := C.arc_concat w o.le
  have eq₂ := C.arc_concat w q.le
  have eq₃ := C.arc_concat w (o.trans q).le
  have e := C.arc_add w li
  have f := C.arc_add w jl
  have g := C.arc_add w ik
  have u := diagonal_lower sub hw first cap a c ik (by omega) (by omega)
  have v := diagonal_lower sub hw first cap b d jl (by omega) (by omega)
  have bound := long.off_four_point sub hw hg a b c d ij jk kl li
  omega

omit sub [Fintype V] [DecidableRel G.Adj] in
private theorem take_least (S : Finset (Fin n)) (m : ℕ) (many : m < S.card) :
    ∃ i ∈ S, ∃ T ⊆ S, m ≤ T.card ∧ ∀ j ∈ T, i < j := by
  have h := Finset.card_pos.mp (show 0 < S.card by omega)
  exact ⟨_, S.min'_mem h, _, Finset.erase_subset (S.min' h) S,
    by rw [Finset.card_erase_of_mem (S.min'_mem h)]; omega,
    fun _ hj => S.min'_lt_of_mem_erase_min' h hj⟩

omit sub [Fintype V] [DecidableRel G.Adj] in
private theorem five_ordered (S : Finset (Fin n)) (many : 4 < S.card) :
    ∃ i ∈ S, ∃ j ∈ S, ∃ k ∈ S, ∃ l ∈ S, ∃ r ∈ S, i < j ∧ j < k ∧ k < l ∧ l < r := by
  obtain ⟨i,a,T,ht,t,ti⟩ := take_least S 4 many
  obtain ⟨j,b,U,hu,u,uj⟩ := take_least T 3 t
  obtain ⟨k,c,W,hw,y,wk⟩ := take_least U 2 u
  obtain ⟨l,d,Z,hz,z,zl⟩ := take_least W 1 y
  obtain ⟨r,e⟩ := Finset.card_pos.mp z
  exact ⟨i,a,j,ht b,k,ht (hu c),l,ht (hu (hw d)),r,ht (hu (hw (hz e))),
    ti _ b,uj _ c,wk _ d,zl _ e⟩

theorem Longest.four_ports (long : C.Longest w) (hw : Weights w) (hg : High G w p)
    (first : ∀ ⦃m⦄ (Y : Ring G m), Y.mass w ≤ 2*p → 3*Y.mass w < 4*p)
    (cap : 3 * C.mass w < 8*p) (x : V) : (C.ports x).card ≤ 4 := by
  by_contra! many
  obtain ⟨i,a,j,b,k,c,l,d,r,e,ij,jk,kl,lr⟩ := five_ordered _ many
  have u := long.port_gap sub hw hg first cap a b c d ij.ne
    (by unfold gap; split_ifs <;> omega) (by unfold gap; split_ifs <;> omega)
  have v := long.port_spacing sub hw hg d e lr.ne
  have g := long.port_spacing sub hw hg e a (by omega)
  have eq := C.arc_concat w (show gap l r ≤ gap l i by unfold gap; split_ifs <;> omega)
  omega

end
end Ring
end Hobbs
end FileDPorts

-- Hobbs.R2.CWalk
section FileCWalk
/-! Closed walks with a symmetric integral edge labelling. Any walk of
odd label sum contains a simple cycle of no greater weight and label sum. -/
open SimpleGraph
namespace Hobbs.Chop
universe u
variable {V : Type u} {G J : SimpleGraph V} {w b : V → V → ℕ} {x y z : V}

@[simp] theorem cost_nil (w : V → V → ℕ) : route w (Walk.nil : G.Walk x x) = 0 := by
  simp [route_darts]

@[simp] theorem cost_cons (w : V → V → ℕ) (a : G.Adj x y) (P : G.Walk y z) :
    route w (.cons a P) = w x y + route w P := by
  rw [route_darts, Walk.darts_cons, List.map_cons, List.sum_cons, route_darts]

theorem cost_reverse (sym : ∀ u v, b u v = b v u) (P : G.Walk x y) :
    route b P.reverse = route b P := by
  rw [route_darts, Walk.darts_reverse, List.map_reverse, List.sum_reverse, List.map_map, route_darts]
  have e : (fun t : G.Dart => b t.fst t.snd) ∘ Dart.symm =
      (fun t : G.Dart => b t.fst t.snd) := funext fun d => sym d.snd d.fst
  rw [e]

theorem cost_ofWalk (w : V → V → ℕ) {P : G.Walk x x} (h : P.IsCycle) :
    (Ring.ofWalk h).mass w = route w P := by
  unfold Ring.mass route
  refine Finset.sum_congr rfl ?_
  intro i _
  change w (P.getVert i.val) (P.getVert (nxt i).val) = _
  rw [val_nxt]
  split
  · rfl
  · rw [P.getVert_of_length_le (show P.length ≤ i.val + 1 by omega)]
    simp

theorem extract_loop (P : G.Walk x y) (h : ¬ P.IsPath) :
    ∃ z, ∃ A : G.Walk x z, ∃ B : G.Walk z z, ∃ C : G.Walk z y,
      P = A.append (B.append C) ∧ 0 < B.length := by
  induction P with
  | nil => exact (h (by simp)).elim
  | @cons x a y e P ih =>
    by_cases s : P.IsPath
    · have mem : x ∈ P.support := by
        by_contra g
        exact h ((Walk.cons_isPath_iff _ _).mpr ⟨s,g⟩)
      obtain ⟨A,C,rfl⟩ := Walk.mem_support_iff_exists_append.mp mem
      exact ⟨_,.nil,.cons e A,C,rfl,by simp⟩
    · obtain ⟨z,A,B,C,rfl,l⟩ := ih s
      exact ⟨z,.cons e A,B,C,rfl,l⟩

theorem odd_ring (w : V → V → ℕ) (sym : ∀ u v, b u v = b v u) (P : G.Walk x x)
    (odd : route b P % 2 = 1) :
    ∃ n, ∃ Y : Ring G n, Y.mass w ≤ route w P ∧ Y.mass b ≤ route b P ∧ Y.mass b % 2 = 1 := by
  suffices aux : ∀ d, ∀ x, ∀ P : G.Walk x x, P.length < d → route b P % 2 = 1 →
      ∃ n, ∃ Y : Ring G n, Y.mass w ≤ route w P ∧ Y.mass b ≤ route b P ∧ Y.mass b % 2 = 1 from
    aux _ _ P (Nat.lt_succ_self _) odd
  intro d
  induction d with
  | zero => intro x P lt; omega
  | succ d ih =>
    intro x P l a
    cases P with
    | nil => simp at a
    | @cons _ y _ edge P =>
      by_cases path : P.IsPath
      · have long : 3 ≤ (Walk.cons edge P).length := by
          cases P with
          | nil => exact (edge.ne rfl).elim
          | @cons _ z _ f Q =>
            cases Q with
            | nil =>
              simp only [cost_cons,cost_nil,add_zero] at a
              rw [sym] at a
              omega
            | cons => simp
        have cyc : (Walk.cons edge P).IsCycle :=
          Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨by simpa using path,long⟩
        exact ⟨_,Ring.ofWalk cyc,by rw [cost_ofWalk],by rw [cost_ofWalk],by rwa [cost_ofWalk]⟩
      · obtain ⟨z,A,B,C,rfl,h⟩ := extract_loop P path
        simp only [Walk.length_cons,Walk.length_append] at l
        simp only [cost_cons,route_append] at a ⊢
        by_cases k : route b B % 2 = 1
        · obtain ⟨_,Y,h1,h2,h3⟩ := ih z B (by omega) k
          exact ⟨_,Y,by omega,by omega,h3⟩
        · obtain ⟨_,Y,h1,h2,h3⟩ := ih x (.cons edge (A.append C))
            (by rw [Walk.length_cons,Walk.length_append]; omega)
            (by rw [cost_cons,route_append]; omega)
          rw [cost_cons,route_append] at h1 h2
          exact ⟨_,Y,by omega,by omega,h3⟩

theorem chain_walk {n : ℕ} (P : Chain G n) :
    ∃ W : G.Walk P.start P.finish, ∀ w : V → V → ℕ, route w W = P.cost w := by
  induction n with
  | zero => exact ⟨.nil,fun w => by change route w (Walk.nil : G.Walk P.start P.start) = _; simp [Chain.cost]⟩
  | succ n ih =>
    obtain ⟨W,h⟩ := ih P.tail
    have step : G.Adj P.start P.tail.start := P.adj 0
    refine ⟨.cons step W,?_⟩
    intro w
    exact (cost_cons w step W).trans (by rw [h,P.cost_tail])

theorem chain_walk_ends {n : ℕ} (P : Chain G n) (a : P.start = x) (d : P.finish = y) :
    ∃ W : G.Walk x y, ∀ w : V → V → ℕ, route w W = P.cost w := by
  subst x y
  exact chain_walk P

theorem ring_walk {n : ℕ} (D : Ring G n) (i : Fin n) :
    ∃ P : G.Walk (D.v i) (D.v i), ∀ w : V → V → ℕ, route w P = D.mass w := by
  obtain ⟨P,h⟩ := chain_walk_ends (D.path (nxt i) i) (D.path_first ..) (D.path_last ..)
  refine ⟨.cons (D.adj i) P,?_⟩
  intro w
  have ne : i ≠ nxt i := fun e => (D.adj i).ne (congrArg D.v e)
  have unit : D.arc w i (nxt i) = w (D.v i) (D.v (nxt i)) := by
    have eq : arcSet i (nxt i) = {i} := by
      ext t
      rw [mem_arcSet, gap_one D.three, Finset.mem_singleton]
      constructor
      · intro k
        by_contra ne'
        have := gap_pos (Ne.symm ne')
        omega
      · rintro rfl; simp
    simp [Ring.arc,eq,Ring.edge]
  rw [cost_cons,h,Ring.path_cost,← unit,D.arc_add w ne]

end Hobbs.Chop
end FileCWalk

-- Hobbs.R2.COpen
section FileCOpen
/-! The graph obtained by opening a rim at one edge, and its weighted
coordinate line. All the remaining edges of the ambient graph are retained. -/
open SimpleGraph
namespace Hobbs.Chop
open Hobbs.Cluster
universe u
variable {V : Type u} {G H : SimpleGraph V} {w : V → V → ℕ}
variable {p n m : ℕ} {i j e : Fin n} {Q : Ring G n} {x y : V}

def Opened (Q : Ring G n) (e : Fin n) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ ¬On Q x y e
  symm := ⟨fun _ _ h => ⟨h.1.symm,fun r => h.2 (Or.symm r)⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem opened_le (Q : Ring G n) (e : Fin n) : Opened Q e ≤ G := fun _ _ h => h.1

theorem off_le_opened (Q : Ring G n) (e : Fin n) : Q.off ≤ Opened Q e := by
  intro u v a
  refine ⟨a.1,?_⟩
  rintro (⟨f,g⟩ | ⟨f,g⟩)
  · exact a.2.1 e f g
  · exact a.2.2 e f g

theorem on_or_off (a : (Opened Q e).Adj x y) :
    Q.off.Adj x y ∨ ∃ t, t ≠ e ∧ On Q x y t := by
  by_cases h : ∃ t, On Q x y t
  · obtain ⟨t,h⟩ := h
    exact Or.inr ⟨t,fun k => a.2 (k ▸ h),h⟩
  · exact Or.inl ⟨a.1,fun t u v => h ⟨t,.inl ⟨u,v⟩⟩,fun t u v => h ⟨t,.inr ⟨u,v⟩⟩⟩

theorem opened_adj (Q : Ring G n) (h : i ≠ e) :
    (Opened Q e).Adj (Q.v i) (Q.v (nxt i)) :=
  ⟨Q.adj i,fun k => h (on_unique (Y := Q) (.inl ⟨rfl,rfl⟩) k)⟩

def coord (Q : Ring G n) (w : V → V → ℕ) (e i : Fin n) := Q.arc w (nxt e) i

theorem last_pos (Q : Ring G n) (e : Fin n) :
    gap (nxt e) e + 1 = n := by
  have ne : e ≠ nxt e := fun k => (Q.adj e).ne (congrArg Q.v k)
  have := gap_add ne
  rw [gap_one Q.three] at this
  omega

theorem coord_order (hw : Weights w) (h : coord Q w e i ≤ coord Q w e j) :
    gap (nxt e) i ≤ gap (nxt e) j := by
  by_contra! o
  exact h.not_gt (Q.arc_strict hw o)

theorem coord_add (hw : Weights w) (h : coord Q w e i ≤ coord Q w e j) :
    coord Q w e i + Q.arc w i j = coord Q w e j :=
  Q.arc_concat w (coord_order hw h)

theorem coord_inj (Q : Ring G n) (e : Fin n) (hw : Weights w) :
    Function.Injective (coord Q w e) :=
  fun _ _ g => gap_injective (nxt e) (le_antisymm (coord_order hw g.le) (coord_order hw g.ge))

theorem unit_arc (Q : Ring G n) (w : V → V → ℕ) (i : Fin n) :
    Q.arc w i (nxt i) = w (Q.v i) (Q.v (nxt i)) := by
  have eq : arcSet i (nxt i) = {i} := by
    ext t
    rw [mem_arcSet, gap_one Q.three, Finset.mem_singleton]
    constructor
    · intro k
      by_contra ne
      have := gap_pos (Ne.symm ne)
      omega
    · rintro rfl; simp
  simp [Ring.arc,eq,Ring.edge]

theorem coord_edge (Q : Ring G n) (w : V → V → ℕ) (a : i ≠ e) :
    coord Q w e i + w (Q.v i) (Q.v (nxt i)) = coord Q w e (nxt i) := by
  have neq := (gap_injective (nxt e)).ne a
  have := last_pos Q e
  have := gap_lt (nxt e) i
  have h := gap_nxt (show gap (nxt e) i + 1 < n by omega)
  rw [← unit_arc Q w i]
  exact Q.arc_concat w (by omega)

theorem arc_in (hw : Weights w) (h : coord Q w e i ≤ coord Q w e j) :
    part Q (arcSet i j) ≤ Opened Q e := by
  apply part_le.mpr
  intro t ht
  apply opened_adj
  intro eq
  subst t
  have v := ((gap_order (coord_order hw h)).mp (mem_arcSet.mp ht)).2
  have := last_pos Q e
  have := gap_lt (nxt e) j
  omega

structure Window (Q : Ring G n) (e : Fin n) (w : V → V → ℕ) (p : ℕ) : Prop where
  gaps : Gaps G w p
  long : 4*p < Q.mass w
  least : ∀ ⦃t⦄ (Y : Ring G t), Y.mass w < Q.mass w → 3*Y.mass w < 8*p
  bound : Bounded (Opened Q e) w p

theorem Window.local_bound [Fintype V] [DecidableRel G.Adj] (sub : ∀ x, G.degree x ≤ 3)
    (h : Window Q e w p) (hw : Weights w) (lt : coord Q w e i < coord Q w e j)
    {P : Q.off.Walk (Q.v i) (Q.v j)} (hp : P.IsPath) :
    3 * (Hobbs.route w P + Q.arc w i j) < 8*p ∧
    (Hobbs.route w P + Q.arc w i j ≤ 2*p → 3 * (Hobbs.route w P + Q.arc w i j) < 4*p) := by
  let S := Opened Q e
  let B := Cluster.route Q i j (arc_in hw lt.le)
  let A := Chain.ofPath (off_le_opened Q e) P hp
  have ne : i ≠ j := fun f => lt.ne (congrArg (coord Q w e) f)
  have st : A.start = B.start := by
    rw [show B.start = Q.v i from route_start _]
    exact P.getVert_zero
  have en : A.finish = B.finish := by
    rw [show B.finish = Q.v j from route_finish _]
    exact P.getVert_length
  have pos : 1 ≤ P.length := by
    by_contra! f
    exact ne (Q.inj (Walk.eq_of_length_eq_zero (by omega : P.length = 0)))
  have exists_ring : ∃ t, ∃ Y : Ring S t, Y.mass w = A.cost w + B.cost w := by
    by_cases a : 2 ≤ P.length
    · have dis : A.Outside B := by
        intro s t hs ls eq
        apply Ring.off_away sub (Chain.ofPath le_rfl P hp) s hs ls
        exact ⟨seg i j t,eq.symm⟩
      obtain ⟨Z,hZ⟩ := Chain.two_paths hw A B a (gap_pos ne) st en dis
      exact ⟨_,Z,hZ⟩
    · have edge := P.adj_getVert_succ (show 0 < P.length by omega)
      rw [P.getVert_zero,show 0+1 = P.length by omega,P.getVert_length] at edge
      have b := gap_at_least_two ne (fun f => (Ring.off_not_sides edge).2 (congrArg Q.v f.symm))
      have dis : B.Outside A := by
        intro s t hs ls eq
        by_cases z : t.val = 0
        · rw [show t = 0 from Fin.ext z] at eq
          have u := B.inj (eq.trans st)
          subst s
          simp at hs
        · rw [show t = Fin.last _ by apply Fin.ext; rw [Fin.val_last]; omega] at eq
          have u := B.inj (eq.trans en)
          subst s
          simp at ls
      obtain ⟨Z,hZ⟩ := Chain.two_paths hw B A b pos st.symm en.symm dis
      exact ⟨_,Z,hZ.trans (Nat.add_comm ..)⟩
  obtain ⟨_,Z,hZ⟩ := exists_ring
  have u : A.cost w = Hobbs.route w P := rfl
  have v : B.cost w = Q.arc w i j := route_cost _
  rw [u,v] at hZ
  rw [← hZ]
  exact ⟨h.bound Z,(h.gaps.mono (opened_le Q e)).first Z⟩

end Hobbs.Chop
end FileCOpen

-- Hobbs.R2.CCancel
section FileCCancel
/-! Section C. A cancellation lemma for walks recorded at ordered ports.
A positive and a negative jump, separated by pieces of no greater
displacement than length, can be replaced by a route along the line.
The replacement changes the mass by at most 2p/3, preserves the parity
of the label sum, and strictly decreases the nonnegative label sum. -/
namespace Hobbs.Chop

universe u
variable {I : Type u} {R : I → I → ℕ → ℕ → Prop} {f : I → ℕ} {p : ℕ}
variable {x y z : I} {a b c d : ℕ}

structure Along (R : I → I → ℕ → ℕ → Prop) (f : I → ℕ) : Prop where
  add : ∀ {x y z a b c d}, R x y a b → R y z c d → R x z (a+c) (b+d)
  straight : ∀ x y, R x y (f x - f y + (f y - f x)) 0

def Laws (p x y a b : ℕ) : Prop :=
  (b%2 = 0 ∧ x ≤ y+a ∧ y ≤ x+a) ∨
  (b%2 = 1 ∧ x+2*p < y+a ∧ 3*y ≤ 3*x+8*p+3*a) ∨
  (b%2 = 1 ∧ y+2*p < x+a ∧ 3*x ≤ 3*y+8*p+3*a)

inductive Moves (R : I → I → ℕ → ℕ → Prop) (f : I → ℕ) (p : ℕ) :
    I → I → ℕ → ℕ → Prop
  | stop (x : I) (empty : R x x 0 0) : Moves R f p x x 0 0
  | more {x y z : I} {a b c d : ℕ}
      (step : R x y a b) (law : Laws p (f x) (f y) a b) (tail : Moves R f p y z c d) :
      Moves R f p x z (a+c) (b+d)

theorem Moves.real (line : Along R f) (h : Moves R f p x y a b) : R x y a b := by
  induction h with
  | stop _ e => exact e
  | more s _ _ ih => exact line.add s ih

private def Cheaper (R : I → I → ℕ → ℕ → Prop) (p : ℕ) (x y : I) (a b : ℕ) : Prop :=
  ∃ c d, R x y c d ∧ 3*c ≤ 3*a+2*p ∧ d < b ∧ d%2 = b%2

private def Up (R : I → I → ℕ → ℕ → Prop) (f : I → ℕ) (p : ℕ) (x y : I) (a b : ℕ) : Prop :=
  f x + 2*p < f y + a ∧ ∃ u k l c d, a = k+c ∧ b = l+d ∧ R u y c d ∧ l%2 = 1 ∧
    f x + 2*p < f u + k ∧ 3*f u ≤ 3*f x + 8*p + 3*k

private def Down (R : I → I → ℕ → ℕ → Prop) (f : I → ℕ) (p : ℕ) (x y : I) (a b : ℕ) : Prop :=
  f y + 2*p < f x + a ∧ ∃ u k l c d, a = k+c ∧ b = l+d ∧ R u y c d ∧ l%2 = 1 ∧
    f u + 2*p < f x + k ∧ 3*f x ≤ 3*f u + 8*p + 3*k

private theorem cancel (line : Along R f) (h : Moves R f p x y a b) :
    Cheaper R p x y a b ∨ (b%2 = 0 ∧ f x ≤ f y+a ∧ f y ≤ f x+a) ∨
      Up R f p x y a b ∨ Down R f p x y a b := by
  induction h with
  | stop x _ => exact .inr (.inl (by simp))
  | @more x y z a b c d step law tail ih =>
    have r := tail.real line
    rcases ih with ⟨k,l,R',e,j,s⟩ | ⟨even,hm,hp⟩ | ⟨dir,u,k,l,t,v,e,j,R',odd,m,n⟩ |
        ⟨dir,u,k,l,t,v,e,j,R',odd,m,n⟩
    · exact .inl ⟨_,_,line.add step R',by omega,by omega,by omega⟩
    · rcases law with ⟨eq,g,h⟩ | ⟨eq,g,h⟩ | ⟨eq,g,h⟩
      · exact .inr (.inl ⟨by omega,by omega,by omega⟩)
      · exact .inr (.inr (.inl ⟨by omega,y,a,b,c,d,rfl,rfl,r,eq,g,h⟩))
      · exact .inr (.inr (.inr ⟨by omega,y,a,b,c,d,rfl,rfl,r,eq,g,h⟩))
    · rcases law with ⟨eq,g,h⟩ | ⟨eq,g,h⟩ | ⟨eq,g,h⟩
      · exact .inr (.inr (.inl ⟨by omega,u,a+k,b+l,t,v,by omega,by omega,R',
          by omega,by omega,by omega⟩))
      · exact .inr (.inr (.inl ⟨by omega,y,a,b,c,d,rfl,rfl,r,eq,g,h⟩))
      · exact .inl ⟨_,_,line.add (line.straight x u) R',by omega,by omega,by omega⟩
    · rcases law with ⟨eq,g,h⟩ | ⟨eq,g,h⟩ | ⟨eq,g,h⟩
      · exact .inr (.inr (.inr ⟨by omega,u,a+k,b+l,t,v,by omega,by omega,R',
          by omega,by omega,by omega⟩))
      · exact .inl ⟨_,_,line.add (line.straight x u) R',by omega,by omega,by omega⟩
      · exact .inr (.inr (.inr ⟨by omega,y,a,b,c,d,rfl,rfl,r,eq,g,h⟩))

theorem Moves.reduce (line : Along R f) (h : Moves R f p x x a b)
    (small : 3*a < 4*p) (odd : b%2 = 1) :
    ∃ c d, R x x c d ∧ c ≤ 2*p ∧ d < b ∧ d%2 = 1 := by
  rcases cancel line h with ⟨c,d,s,g,h,k⟩ | ⟨e,_⟩ | ⟨e,_⟩ | ⟨e,_⟩
  · exact ⟨_,_,s,by omega,h,k.trans odd⟩
  · omega
  · omega
  · omega

theorem Moves.neutral (h : Moves R f p x y a b)
    (even : ∀ {u v c d}, R u v c d → d%2 = 0) : f x ≤ f y + a ∧ f y ≤ f x + a := by
  induction h with
  | stop _ _ => simp
  | more s law _ ih =>
    have h := even s
    unfold Laws at law
    omega

end Hobbs.Chop
end FileCCancel

-- Hobbs.R2.CPorts
section FileCPorts
/-! Classifying all walks inside a component off the rim, using shortest
weighted routes. The binary colour at a port records whether there is
an earlier port of its component more than 4p/3 units away. -/
open SimpleGraph
namespace Hobbs.Chop
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → V → ℕ}
variable {p n : ℕ} {i j e : Fin n} {Q : Ring G n} {x y : V}

def Marked (Q : Ring G n) (w : V → V → ℕ) (p : ℕ) (e i : Fin n) : Prop :=
  ∃ m, Q.off.Reachable (Q.v m) (Q.v i) ∧ 3*coord Q w e m + 4*p < 3*coord Q w e i

open scoped Classical in
noncomputable def bit (Q : Ring G n) (w : V → V → ℕ) (p : ℕ) (e : Fin n) (u : V) : ℕ :=
  if ∃ i, Q.v i = u ∧ Marked Q w p e i then 1 else 0

open scoped Classical in
noncomputable def label (Q : Ring G n) (w : V → V → ℕ) (p : ℕ) (e : Fin n) (u v : V) : ℕ :=
  if Q.off.Adj u v then bit Q w p e u + bit Q w p e v else 0

theorem on_bit (Q : Ring G n) (w : V → V → ℕ) (p : ℕ) (e i : Fin n) :
    bit Q w p e (Q.v i) = @ite ℕ (Marked Q w p e i) (Classical.propDecidable _) 1 0 := by
  classical
  simp [bit,Q.inj.eq_iff]

theorem label_symm (Q : Ring G n) (w : V → V → ℕ) (p : ℕ) (e : Fin n) (u v : V) :
    label Q w p e u v = label Q w p e v u := by
  classical
  unfold label
  rw [adj_comm,add_comm]

theorem label_rim (Q : Ring G n) (w : V → V → ℕ) (p : ℕ) (e i : Fin n) :
    label Q w p e (Q.v i) (Q.v (nxt i)) = 0 := by
  exact if_neg (fun h : Q.off.Adj (Q.v i) (Q.v (nxt i)) => (Ring.off_not_sides h).2 rfl)

theorem label_off (Q : Ring G n) (w : V → V → ℕ) (p : ℕ) (e : Fin n)
    (P : Q.off.Walk x y) :
    route (label Q w p e) P % 2 = (bit Q w p e x + bit Q w p e y) % 2 := by
  induction P with
  | nil => rw [cost_nil]; omega
  | @cons x z y a P ih =>
    have eq : label Q w p e x z = bit Q w p e x + bit Q w p e z := if_pos a
    rw [cost_cons,eq]
    omega

section
variable [Fintype V] [DecidableRel G.Adj] (sub : ∀ x, G.degree x ≤ 3)
variable (h : Window Q e w p) (hw : Weights w)
include sub h hw

theorem Window.dist (r : Q.off.Reachable (Q.v i) (Q.v j))
    (lt : coord Q w e i < coord Q w e j) :
    let d := coord Q w e j - coord Q w e i
    let s := Q.offDist w i j
    3*(d+s) < 8*p ∧ (d+s ≤ 2*p → 3*(d+s) < 4*p) ∧
      (3*d ≤ 4*p → d ≤ s) ∧
      (4*p < 3*d → 3*Q.mass w + 3*s < 3*d + 8*p) := by
  obtain ⟨P,hp,eq⟩ := shortest_path w r
  change route w P = Q.offDist w i j at eq
  obtain ⟨cap,gap⟩ := h.local_bound sub hw lt hp
  have a := coord_add hw lt.le
  have ne : i ≠ j := fun f => lt.ne (congrArg (coord Q w e) f)
  obtain ⟨_,B,hb⟩ := Ring.off_cycles sub hw ne P hp le_rfl
  have sum := Q.arc_add w ne
  have long := h.long
  have short : Q.offDist w i j < Q.arc w i j → 3*B.mass w < 8*p :=
    fun _ => h.least B (by omega)
  dsimp only
  exact ⟨by omega,by omega,by omega,by omega⟩

theorem Window.classify (r : Q.off.Reachable (Q.v i) (Q.v j))
    (lt : coord Q w e i < coord Q w e j) :
    let d := coord Q w e j - coord Q w e i
    let s := Q.offDist w i j
    3*d < 8*p ∧ ((Marked Q w p e i ↔ Marked Q w p e j) → d ≤ s) ∧
      (¬ (Marked Q w p e i ↔ Marked Q w p e j) → 2*p < d+s) := by
  obtain ⟨cap,gap,near,far⟩ := h.dist sub hw r lt
  have mono : Marked Q w p e i → Marked Q w p e j := by
    rintro ⟨m,a,b⟩
    exact ⟨m,a.trans r,by omega⟩
  dsimp only
  refine ⟨by omega,?_,?_⟩
  · intro eq
    apply near
    by_contra! big
    have hi := eq.mpr ⟨i,r,by omega⟩
    obtain ⟨m,a,b⟩ := hi
    have l : coord Q w e m < coord Q w e j := by omega
    have := (h.dist sub hw (a.trans r) l).1
    omega
  · intro cross
    have nj : Marked Q w p e j := by
      by_contra f
      exact cross ⟨mono,fun j => (f j).elim⟩
    have ni : ¬ Marked Q w p e i := fun a => cross ⟨mono,fun _ => a⟩
    obtain ⟨m,a,b⟩ := nj
    by_contra! small
    have low := gap small
    have l : coord Q w e m < coord Q w e i := by omega
    have k : 3*(coord Q w e i - coord Q w e m) ≤ 4*p := by
      by_contra! big
      exact ni ⟨m,a.trans r.symm,by omega⟩
    have u := (h.dist sub hw (a.trans r.symm) l).2.2.1 k
    have v := (h.dist sub hw a (l.trans lt)).2.2.2 (by omega)
    have tr : Q.offDist w m i ≤ Q.offDist w m j + Q.offDist w i j := by
      have z := shortest_triangle w a r.symm
      rw [← shortest_symm hw r] at z
      exact z
    have long := h.long
    omega

theorem Window.forward (P : Q.off.Walk (Q.v i) (Q.v j))
    (lt : coord Q w e i < coord Q w e j) :
    Laws p (coord Q w e i) (coord Q w e j) (route w P) (route (label Q w p e) P) := by
  classical
  obtain ⟨cap,near,far⟩ := h.classify sub hw ⟨P⟩ lt
  have cost : Q.offDist w i j ≤ route w P := shortest_le w P
  have parity := label_off Q w p e P
  rw [on_bit,on_bit] at parity
  by_cases eq : Marked Q w p e i ↔ Marked Q w p e j
  · have := near eq
    left
    refine ⟨?_,by omega,by omega⟩
    split_ifs at parity <;> first | omega | tauto
  · have := far eq
    right; left
    refine ⟨?_,by omega,by omega⟩
    split_ifs at parity <;> first | omega | tauto

theorem Window.off_law (P : Q.off.Walk (Q.v i) (Q.v j)) :
    Laws p (coord Q w e i) (coord Q w e j) (route w P) (route (label Q w p e) P) := by
  rcases lt_trichotomy (coord Q w e i) (coord Q w e j) with l | l | l
  · exact h.forward sub hw P l
  · have eq := coord_inj Q e hw l
    subst j
    have := label_off Q w p e P
    exact .inl ⟨by omega,by omega,by omega⟩
  · have rev := h.forward sub hw P.reverse l
    rw [route_reverse hw,cost_reverse (label_symm Q w p e)] at rev
    unfold Laws at *
    omega

end
end Hobbs.Chop
end FileCPorts

-- Hobbs.R2.CMoves
section FileCMoves
/-! From weighted walks to port moves, without an assumption on how often
a walk visits a particular port or bridge. -/
open SimpleGraph
namespace Hobbs.Chop
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → V → ℕ}
variable {p n : ℕ} {i j e : Fin n} {Q : Ring G n} {x y : V}

def Can (Q : Ring G n) (e : Fin n) (w : V → V → ℕ) (p : ℕ) (i j : Fin n) (a b : ℕ) : Prop :=
  ∃ P : (Opened Q e).Walk (Q.v i) (Q.v j),
    route w P = a ∧ route (label Q w p e) P = b

theorem straight_forward (hw : Weights w) (le : coord Q w e i ≤ coord Q w e j) :
    Can Q e w p i j (coord Q w e j - coord Q w e i) 0 := by
  obtain ⟨P,h⟩ := chain_walk_ends (Cluster.route Q i j (arc_in hw le))
    (Cluster.route_start _) (Cluster.route_finish _)
  refine ⟨P,?_,?_⟩
  · rw [h,Cluster.route_cost]
    have := coord_add hw le
    omega
  · rw [h,Cluster.route_cost]
    simp [Ring.arc,Ring.edge,label_rim]

theorem along (Q : Ring G n) (e : Fin n) (p : ℕ) (hw : Weights w) :
    Along (Can Q e w p) (coord Q w e) := by
  constructor
  · rintro i j k a b c d ⟨A,rfl,rfl⟩ ⟨B,rfl,rfl⟩
    exact ⟨A.append B,route_append ..,route_append ..⟩
  · intro i j
    rcases le_total (coord Q w e i) (coord Q w e j) with l | l
    · rw [Nat.sub_eq_zero_of_le l,zero_add]
      exact straight_forward hw l
    · obtain ⟨P,a,b⟩ := straight_forward (p := p) hw l
      exact ⟨P.reverse,by rw [route_reverse hw,a]; omega,
        by rw [cost_reverse (label_symm Q w p e),b]⟩

theorem rim_step (hw : Weights w) (a : (Opened Q e).Adj (Q.v i) (Q.v j))
    (no : ¬ Q.off.Adj (Q.v i) (Q.v j)) :
    Laws p (coord Q w e i) (coord Q w e j) (w (Q.v i) (Q.v j))
      (label Q w p e (Q.v i) (Q.v j)) := by
  obtain ⟨t,ne,⟨u,v⟩ | ⟨u,v⟩⟩ := (on_or_off a).resolve_left no
  · rw [← Q.inj u,← Q.inj v,label_rim]
    have := coord_edge Q w ne
    exact .inl ⟨rfl,by omega,by omega⟩
  · rw [← Q.inj u,← Q.inj v,label_symm,label_rim,hw.symm]
    have := coord_edge Q w ne
    exact .inl ⟨rfl,by omega,by omega⟩

theorem off_step (P : Q.off.Walk (Q.v i) (Q.v j)) :
    Can Q e w p i j (route w P) (route (label Q w p e) P) :=
  ⟨P.map (.ofLE (off_le_opened Q e)),route_mono ..,route_mono ..⟩

theorem Window.moves [Fintype V] [DecidableRel G.Adj] (sub : ∀ x, G.degree x ≤ 3)
    (h : Window Q e w p) (hw : Weights w) (P : (Opened Q e).Walk (Q.v i) (Q.v j)) :
    Moves (Can Q e w p) (coord Q w e) p i j (route w P) (route (label Q w p e) P) := by
  have go {x y} (A : (Opened Q e).Walk x y) :
      ∀ i j, y = Q.v j → ∀ B : Q.off.Walk (Q.v i) x,
      Moves (Can Q e w p) (coord Q w e) p i j (route w B + route w A)
        (route (label Q w p e) B + route (label Q w p e) A) := by
    induction A with
    | @nil x =>
      intro i j eq B
      subst x
      rw [cost_nil,cost_nil]
      exact .more (off_step B) (h.off_law sub hw B)
        (.stop _ ⟨.nil,cost_nil _,cost_nil _⟩)
    | @cons x z y edge A ih =>
      intro i j eq B
      by_cases off : Q.off.Adj x z
      · have t := ih i j eq (B.append (.cons off .nil))
        simp only [route_append,cost_cons,cost_nil,add_zero,add_assoc] at t ⊢
        exact t
      · obtain ⟨s,ne,o⟩ := (on_or_off edge).resolve_left off
        have pair : ∃ r t, Q.v r = x ∧ Q.v t = z := by
          rcases o with ⟨a,b⟩ | ⟨a,b⟩
          · exact ⟨_,_,a,b⟩
          · exact ⟨_,_,b,a⟩
        obtain ⟨r,t,rfl,rfl⟩ := pair
        have rec' := ih t j eq .nil
        simp only [cost_nil,zero_add] at rec'
        have reach : Can Q e w p r t (w (Q.v r) (Q.v t)) (label Q w p e (Q.v r) (Q.v t)) :=
          ⟨.cons edge .nil,by simp,by simp⟩
        rw [cost_cons,cost_cons]
        exact .more (off_step B) (h.off_law sub hw B)
          (.more reach (rim_step hw edge off) rec')
  simpa only [cost_nil,zero_add] using go P i j rfl .nil

end Hobbs.Chop
end FileCMoves

-- Hobbs.R2.CEven
section FileCEven
/-! No short closed walk has odd label sum in the graph with one rim
edge deleted. The minimization parameter counts labelled edges, with
multiplicities, rather than counting decompositions of cycles. -/
open SimpleGraph
namespace Hobbs.Chop
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → V → ℕ}
variable {p n : ℕ} {e : Fin n} {Q : Ring G n}

theorem meets_rim {m : ℕ} (Y : Ring (Opened Q e) m)
    (odd : Y.mass (label Q w p e) % 2 = 1) : ∃ i j, Y.v i = Q.v j := by
  by_contra! dis
  have zero (i : Fin m) : bit Q w p e (Y.v i) = 0 :=
    if_neg (fun ⟨j,h,_⟩ => dis i j h.symm)
  have z (i : Fin m) : label Q w p e (Y.v i) (Y.v (nxt i)) = 0 := by
    unfold label
    split <;> simp [zero]
  simp [Ring.mass,z] at odd

theorem Window.even_short [Fintype V] [DecidableRel G.Adj] (sub : ∀ x, G.degree x ≤ 3)
    (h : Window Q e w p) (hw : Weights w) {x : V} (P : (Opened Q e).Walk x x)
    (small : route w P ≤ 2*p) : route (label Q w p e) P % 2 = 0 := by
  classical
  let b := label Q w p e
  let J := Opened Q e
  have sym := label_symm Q w p e
  by_contra bad
  have odd : route b P % 2 = 1 := by unfold b; omega
  have ex : ∃ d, ∃ m, ∃ Z : Ring J m, Z.mass w ≤ 2*p ∧ Z.mass b % 2 = 1 ∧ Z.mass b = d := by
    obtain ⟨_,Z,k,_,o⟩ := odd_ring w sym P odd
    exact ⟨_,_,Z,k.trans small,o,rfl⟩
  obtain ⟨m,Y,s,t,l⟩ := Nat.find_spec ex
  have bound := (h.gaps.mono (opened_le Q e)).first Y s
  obtain ⟨i,j,eq⟩ := meets_rim Y t
  have cycle : ∃ A : J.Walk (Q.v j) (Q.v j), ∀ g, route g A = Y.mass g := by
    rw [← eq]
    exact ring_walk Y i
  obtain ⟨A,u⟩ := cycle
  have moves := h.moves sub hw A
  rw [u,u] at moves
  obtain ⟨c,d,⟨B,cost,lab⟩,cap,lt,odd'⟩ := moves.reduce (along Q e p hw) bound t
  obtain ⟨_,Z,z,bz,o⟩ := odd_ring w sym B (lab.symm ▸ odd')
  have le : Nat.find ex ≤ Z.mass b :=
    Nat.find_min' ex ⟨_,Z,z.trans (cost.le.trans cap),o,rfl⟩
  exact lt.not_ge (l.le.trans (le.trans (bz.trans lab.le)))

end Hobbs.Chop
end FileCEven

-- Hobbs.R2.CPotential
section FileCPotential
/-! Section C. A symmetric integral labelling which is even on all short
closed walks is a coboundary on every prefix built by short ears. This
proves the cycle-space generation property in its dual form. -/
open SimpleGraph
namespace Hobbs.Chop
universe u
variable {V : Type u} {G H T : SimpleGraph V} {w b : V → V → ℕ}
variable {p n m : ℕ} {i j : Fin n} {D : Ring G n} {f : V → ℕ}

def Potential (H : SimpleGraph V) (b : V → V → ℕ) (f : V → ℕ) : Prop :=
  ∀ ⦃x y⦄, H.Adj x y → (f x + b x y) % 2 = f y % 2

def ShortEven (H : SimpleGraph V) (w b : V → V → ℕ) (p : ℕ) : Prop :=
  ∀ ⦃x⦄ (P : H.Walk x x), route w P ≤ 2*p → route b P % 2 = 0

theorem ShortEven.mono (h : ShortEven H w b p) (le : T ≤ H) : ShortEven T w b p := by
  intro x P small
  have := h (P.map (.ofLE le))
  rw [route_mono,route_mono] at this
  exact this small

theorem Potential.path (h : Potential H b f) {x y} (P : H.Walk x y) :
    (f x + route b P) % 2 = f y % 2 := by
  induction P with
  | nil => simp
  | cons e P ih =>
    have := h e
    rw [cost_cons]
    omega

theorem Potential.ring (h : Potential H b f) (Y : Ring H n) :
    Y.mass b % 2 = 0 := by
  let i : Fin n := ⟨0,lt_of_lt_of_le (by decide) Y.three⟩
  obtain ⟨P,c⟩ := ring_walk Y i
  have := h.path P
  rw [c] at this
  omega

private theorem assign (D : Ring G n) (f : V → ℕ) (g : Fin n → ℕ) (S : Fin n → Prop) :
    ∃ h : V → ℕ, (∀ t, S t → h (D.v t) = g t) ∧
      ∀ x, (∀ t, S t → D.v t ≠ x) → h x = f x := by
  classical
  let h (x : V) := if r : ∃ t, S t ∧ D.v t = x then g (Classical.choose r) else f x
  refine ⟨h,?_,?_⟩
  · intro t ht
    have r : ∃ a, S a ∧ D.v a = D.v t := ⟨t,ht,rfl⟩
    unfold h
    rw [dif_pos r,D.inj (Classical.choose_spec r).2]
  · intro x hx
    exact dif_neg (fun ⟨t,ht,e⟩ => hx t ht e)

private theorem from_part {S : Finset (Fin n)} (sym : ∀ u v, b u v = b v u)
    (h : ∀ t ∈ S, (f (D.v t) + b (D.v t) (D.v (nxt t))) % 2 = f (D.v (nxt t)) % 2) :
    Potential (Cluster.part D S) b f := by
  rintro x y ⟨t,ht,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
  · exact h _ ht
  · have := h _ ht
    rw [sym]
    omega

theorem initial_potential (sym : ∀ u v, b u v = b v u) (even : D.mass b % 2 = 0) :
    ∃ f, Potential (Cluster.trace D) b f := by
  let e : Fin n := ⟨0,lt_of_lt_of_le (by decide) D.three⟩
  obtain ⟨f,g,_⟩ := assign D (fun _ => 0) (coord D b e) (fun _ => True)
  refine ⟨f,from_part sym ?_⟩
  intro t _
  rw [g _ trivial,g _ trivial]
  by_cases a : t = e
  · subst t
    have ne : nxt e ≠ e := fun h => (D.adj e).ne (congrArg D.v h.symm)
    unfold coord
    rw [← unit_arc D b e,D.arc_add b ne]
    simpa [Ring.arc,arcSet] using even
  · rw [coord_edge D b a]

theorem arc_potential (sym : ∀ u v, b u v = b v u)
    (ear : Cluster.Ear H D i j) (old : Potential H b f)
    (endpoints : (f (D.v i) + D.arc b i j) % 2 = f (D.v j) % 2) :
    ∃ g, Potential (H ⊔ Cluster.part D (arcSet i j)) b g := by
  obtain ⟨g,inside,outside⟩ := assign D f (fun t => f (D.v i) + D.arc b i t)
    (fun t => 0 < gap i t ∧ gap i t < gap i j)
  have preserved (x : V) (hx : x ∈ H.support) : g x = f x := by
    apply outside
    intro t ht e
    exact ear.between.inner t ht.1 ht.2 (e.symm ▸ hx)
  have along (t : Fin n) (ht : gap i t ≤ gap i j) :
      g (D.v t) % 2 = (f (D.v i) + D.arc b i t) % 2 := by
    by_cases h : t = i
    · subst t
      rw [preserved _ ear.between.left]
      simp [Ring.arc,arcSet]
    by_cases eq : gap i t = gap i j
    · rw [gap_injective i eq,preserved _ ear.between.right,endpoints]
    rw [inside _ ⟨gap_pos (Ne.symm h),lt_of_le_of_ne ht eq⟩]
  have new : Potential (Cluster.part D (arcSet i j)) b g := by
    apply from_part sym
    intro t ht
    have l := mem_arcSet.mp ht
    have k := gap_lt i j
    have step := gap_nxt (show gap i t + 1 < n by omega)
    have arc := D.arc_concat b (show gap i t ≤ gap i (nxt t) by omega)
    rw [unit_arc] at arc
    have := along t l.le
    have := along (nxt t) (by omega)
    omega
  refine ⟨g,?_⟩
  intro x y a
  rcases a with a | a
  · rw [preserved _ a.mem_support_left,preserved _ a.mem_support_right]
    exact old a
  · exact new a

theorem built_potential (hw : Weights w) (sym : ∀ u v, b u v = b v u) (built : Cluster.Built G w p H)
    (even : ShortEven H w b p) : ∃ f, Potential H b f := by
  induction built with
  | seed D small =>
    let e : Fin _ := ⟨0,lt_of_lt_of_le (by decide) D.three⟩
    let Y := Cluster.restrict D (show Cluster.trace D ≤ Cluster.trace D from le_rfl)
    obtain ⟨P,h⟩ := ring_walk Y e
    have k := even P
    rw [h,h] at k
    exact initial_potential sym (k (show D.mass w ≤ 2*p by omega))
  | @step H n m built D i j ear R closes ih =>
    obtain ⟨f,old⟩ := ih (even.mono le_sup_left)
    apply arc_potential sym ear old
    let T := H ⊔ Cluster.part D (arcSet i j)
    let A := Cluster.route D i j (show Cluster.part D (arcSet i j) ≤ T from le_sup_right)
    obtain ⟨P,hP⟩ := chain_walk_ends A (Cluster.route_start _) (Cluster.route_finish _)
    obtain ⟨W,hW⟩ := chain_walk_ends R closes.start closes.finish
    have sum := old.path W
    rw [hW] at sum
    let U := W.map (.ofLE (show H ≤ T from le_sup_left))
    have length : route w (P.append U.reverse) ≤ 2*p := by
      have h := closes.bound
      rw [route_append,hP]
      have a : A.cost w = D.arc w i j := Cluster.route_cost _
      rw [a]
      unfold U
      rw [route_reverse hw,route_mono,hW]
      omega
    have k := even (P.append U.reverse) length
    rw [route_append,hP,cost_reverse sym] at k
    unfold U at k
    rw [route_mono,hW,show A.cost b = D.arc b i j from Cluster.route_cost _] at k
    omega

end Hobbs.Chop
end FileCPotential

-- Hobbs.R2.CFinish
section FileCFinish
/-! Section C. Finish the contradiction in the graph obtained by opening
the first long ring at the first edge of the last ear. The rest of the ear
can be retained, since no cycle using only a proper part of it is possible. -/
open SimpleGraph
namespace Hobbs.Chop
universe u
variable {V : Type u} {G H : SimpleGraph V} {w : V → V → ℕ}
variable {p n m : ℕ} {e : Fin m} {Q : Ring G m}

theorem Window.distance [Fintype V] [DecidableRel G.Adj] (sub : ∀ x, G.degree x ≤ 3)
    (h : Window Q e w p) (hw : Weights w)
    (even : ∀ ⦃t⦄ (Y : Ring (Opened Q e) t), Y.mass (label Q w p e) % 2 = 0)
    (P : (Opened Q e).Walk (Q.v e) (Q.v (nxt e))) :
    4*p < route w P + w (Q.v e) (Q.v (nxt e)) := by
  have line := along Q e p hw
  have all {i j a d} (r : Can Q e w p i j a d) : d%2 = 0 := by
    obtain ⟨A,_,lab⟩ := r
    obtain ⟨B,_,zero⟩ := line.straight j i
    by_contra bad
    have odd : route (label Q w p e) (A.append B) % 2 = 1 := by
      rw [route_append,lab,zero]
      omega
    obtain ⟨_,Y,_,_,o⟩ := odd_ring w (label_symm Q w p e) _ odd
    exact (show (0:ℕ) ≠ 1 by decide) ((even Y).symm.trans o)
  have bound := ((h.moves sub hw P).neutral all).1
  have ne : nxt e ≠ e := fun eq => (Q.adj e).ne (congrArg Q.v eq.symm)
  have sum := Q.arc_add w ne
  rw [unit_arc] at sum
  have zero : coord Q w e (nxt e) = 0 := by simp [coord,Ring.arc,arcSet]
  rw [zero, zero_add] at bound
  unfold coord at bound
  have := h.long
  omega

end Hobbs.Chop

namespace Hobbs.Cluster
open Hobbs.Chop
universe u
variable {V : Type u} {G H : SimpleGraph V} {w : V → V → ℕ}
variable {p n m : ℕ} {i j : Fin n} {D : Ring G n}
variable {Q : Ring (H ⊔ part D (arcSet i j)) m} {e : Fin m}

private theorem first_index (a : Ear H D i j) : i ∈ arcSet i j :=
  mem_arcSet.mpr (by rw [gap_self]; exact gap_pos a.between.ne)

theorem First.hit (h : First H D i j w p Q) :
    ∃ e, On Q (D.v i) (D.v (nxt i)) e := by
  obtain ⟨e,_,r⟩ := part_le.mp h.includes i (first_index h.ear)
  exact ⟨e,r⟩

theorem First.old_in (h : First H D i j w p Q) (hit : On Q (D.v i) (D.v (nxt i)) e) :
    H ≤ Opened Q e := by
  intro x y a
  refine ⟨Or.inl a,?_⟩
  intro use
  have f : H.Adj (Q.v e) (Q.v (nxt e)) := by
    rcases use with ⟨u,v⟩ | ⟨u,v⟩
    · rw [u,v]; exact a
    · rw [u,v]; exact a.symm
  apply h.ear.fresh
  rcases hit with ⟨u,v⟩ | ⟨u,v⟩
  · rwa [u,v] at f
  · rw [u,v] at f
    exact f.symm

theorem First.back (h : First H D i j w p Q) (hit : On Q (D.v i) (D.v (nxt i)) e)
    {t : ℕ} (Y : Ring (Opened Q e) t) : trace Y ≤ H := by
  let Z := Y.up (opened_le Q e)
  rcases h.ear.dichotomy Z with le | whole
  · exact le
  · have l : trace Z ≤ Opened Q e := trace_le.mpr Y.adj
    have a := l (part_le.mp whole i (first_index h.ear))
    exact (a.2 hit).elim

theorem First.window (h : First H D i j w p Q) (hit : On Q (D.v i) (D.v (nxt i)) e)
    (gapG : Gaps G w p) : Window Q e w p := by
  obtain ⟨_,R,r⟩ := h.closes
  exact ⟨gapG.mono (h.built.step D i j h.ear R r).sub,h.long,h.least,
    fun _ Y => h.bound (restrict Y (h.back hit Y))⟩

theorem First.tail_in (h : First H D i j w p Q) (hit : On Q (D.v i) (D.v (nxt i)) e) :
    part D (arcSet (nxt i) j) ≤ Opened Q e := by
  apply part_le.mpr
  intro t ht
  have l : gap i (nxt i) ≤ gap i j := by rw [gap_one D.three]; exact gap_pos h.ear.between.ne
  obtain ⟨lb,ub⟩ := (gap_order l).mp (mem_arcSet.mp ht)
  refine ⟨Or.inr ⟨t,mem_arcSet.mpr ub,.inl ⟨rfl,rfl⟩⟩,?_⟩
  intro use
  have same : On D (Q.v e) (Q.v (nxt e)) t := by
    rcases use with ⟨a,b⟩ | ⟨a,b⟩
    · exact .inl ⟨a.symm,b.symm⟩
    · exact .inr ⟨b.symm,a.symm⟩
  have start : On D (Q.v e) (Q.v (nxt e)) i := by
    rcases hit with ⟨a,b⟩ | ⟨a,b⟩
    · exact .inl ⟨a.symm,b.symm⟩
    · exact .inr ⟨b.symm,a.symm⟩
  rw [on_unique same start,gap_self,gap_one D.three] at lb
  omega

theorem First.shortcut (h : First H D i j w p Q) (hit : On Q (D.v i) (D.v (nxt i)) e)
    (hw : Weights w) :
    ∃ P : (Opened Q e).Walk (Q.v e) (Q.v (nxt e)),
      Hobbs.route w P + w (Q.v e) (Q.v (nxt e)) ≤ 2*p := by
  obtain ⟨_,R,c⟩ := h.closes
  obtain ⟨A,a⟩ := chain_walk_ends R c.start c.finish
  obtain ⟨B,b⟩ := chain_walk_ends (route D (nxt i) j (h.tail_in hit))
    (route_start _) (route_finish _)
  let U := A.map (.ofLE (h.old_in hit))
  let W := U.append B.reverse
  have upper : Hobbs.route w W + w (D.v i) (D.v (nxt i)) ≤ 2*p := by
    have l : gap i (nxt i) ≤ gap i j := by rw [gap_one D.three]; exact gap_pos h.ear.between.ne
    have sum := D.arc_concat w l
    rw [unit_arc] at sum
    have := c.bound
    unfold W U
    rw [route_append,route_reverse hw,b,route_cost,route_mono,a]
    omega
  rcases hit with ⟨u,v⟩ | ⟨u,v⟩
  · rw [u,v]
    exact ⟨W,upper⟩
  · rw [u,v]
    exact ⟨W.reverse,by rw [route_reverse hw,hw.symm]; exact upper⟩

theorem First.impossible [Fintype V] [DecidableRel G.Adj] (sub : ∀ x, G.degree x ≤ 3)
    (hw : Weights w) (gapG : Gaps G w p) (h : First H D i j w p Q) : False := by
  classical
  obtain ⟨e,hit⟩ := h.hit
  have win := h.window hit gapG
  let T := H ⊔ part D (arcSet i j)
  obtain ⟨_,R,r⟩ := h.closes
  have le : T ≤ G := (h.built.step D i j h.ear R r).sub
  have degree (x : V) : T.degree x ≤ 3 := (T.degree_le_of_le le).trans (sub x)
  have even : ShortEven (Opened Q e) w (label Q w p e) p :=
    fun _ P s => win.even_short degree hw P s
  obtain ⟨f,old⟩ := built_potential hw (label_symm Q w p e) h.built (even.mono (h.old_in hit))
  obtain ⟨P,upper⟩ := h.shortcut hit hw
  have lower := win.distance degree hw (fun _ Y => old.ring (restrict Y (h.back hit Y))) P
  omega

theorem built_bounded [Fintype V] [DecidableRel G.Adj] (sub : ∀ x, G.degree x ≤ 3)
    (hw : Weights w) (gapG : Gaps G w p) (b : Built G w p H) : Bounded H w p := by
  by_contra bad
  obtain ⟨_,_,_,_,_,_,_,h⟩ := first_long hw gapG b bad
  exact h.impossible sub hw gapG

theorem shortPart_bounded [Fintype V] [DecidableRel G.Adj] (sub : ∀ x, G.degree x ≤ 3)
    (hw : Weights w) (gapG : Gaps G w p) : Bounded (shortPart G w (2*p)) w p := by
  classical
  let K := shortPart G w (2*p)
  have le : K ≤ G := shortPart_le ..
  have degree (x : V) : K.degree x ≤ 3 := (K.degree_le_of_le le).trans (sub x)
  intro n Y
  obtain ⟨T,b,_,l⟩ := ring_cover sub hw gapG Y
  exact built_bounded degree hw (gapG.mono le) b (restrict Y l)

theorem kept_ring [Fintype V] [DecidableRel G.Adj] (sub : ∀ x, G.degree x ≤ 3)
    (hw : Weights w) (ha : Avoids G w) {k : ℕ} (hk : 3 ≤ k)
    (keep : Keeps G H w) (high : High H w (2^k))
    (Y : Ring (shortPart H w (2*(2^k))) n) :
    3*Y.mass w < 8*(2^k) := by
  classical
  have degree (x : V) : H.degree x ≤ 3 := (H.degree_le_of_le keep.sub).trans (sub x)
  exact shortPart_bounded degree hw (Gaps.of_high hw ha hk keep high) Y

/-- Dual formulation of binary cycle-space generation. Any symmetric
integral labelling which annihilates every short cycle modulo two also
annihilates every cycle of the entire prefix. -/
theorem generated (hw : Weights w) (gapG : Gaps G w p) (built : Built G w p H)
    (b : V → V → ℕ) (sym : ∀ x y, b x y = b y x)
    (short : ∀ ⦃t⦄ (Y : Ring H t), 3*Y.mass w < 4*p → Y.mass b % 2 = 0)
    (Y : Ring H n) : Y.mass b % 2 = 0 := by
  have even : ShortEven H w b p := by
    intro x P small
    by_contra bad
    obtain ⟨_,Z,l,_,o⟩ := odd_ring w sym P (by omega)
    have := short Z ((gapG.mono built.sub).first Z (l.trans small))
    omega
  obtain ⟨_,f⟩ := built_potential hw sym built even
  exact f.ring Y

#print axioms kept_ring
#print axioms generated
#print axioms build_connected

end Hobbs.Cluster
end FileCFinish

-- Hobbs.R2.Endpoints
section FileEndpoints
/-! Section E. Reduction to a nonempty set of ports with two kinds of neighbors.
The reduction uses vertices of the original graph as its ground set. -/
open SimpleGraph
namespace Hobbs.Expansion
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V → V → ℕ}
variable {x y a b : V} {A B : Finset V}
open scoped Classical

def Rapid (G : SimpleGraph V) (w : V → V → ℕ) (x : V) : Prop :=
  (direct G w x).Nonempty

def Link (G : SimpleGraph V) (w : V → V → ℕ) (x y : V) : Prop :=
  (G.Adj x y ∧ Different G w x y) ∨
    (x ≠ y ∧ ∃ a b, G.Adj x a ∧ G.Adj y b ∧ ∃ p : G.Walk a b,
      p.IsPath ∧ p.length ≤ 4 ∧ Outside w p)

theorem Link.symm (h : Link G w x y) : Link G w y x := by
  rcases h with ⟨e,d⟩ | ⟨ne,a,b,xa,yb,p,hp,lp,hout⟩
  · exact .inl ⟨e.symm, fun S sy sx => d S sx sy⟩
  · exact .inr ⟨ne.symm,b,a,yb,xa,p.reverse,hp.reverse,by simpa,
      fun z hz => hout z (by simpa using hz)⟩

def Turnable (G : SimpleGraph V) (w : V → V → ℕ) (x y : V) : Prop :=
  ∃ n, ∃ Y : Ring G n, Y.mass w ≤ 16 ∧ ∃ i j, Y.v i = x ∧ Y.v j = y ∧ i ≠ j ∧
    (min (Y.arc w i j) (Y.arc w j i) ≤ 2 ∨
     (min (Y.arc w i j) (Y.arc w j i) = 3 ∧ Rapid G w x ∧ Rapid G w y))

theorem Turnable.symm (h : Turnable G w x y) : Turnable G w y x := by
  obtain ⟨n,Y,sm,i,j,u,v,ne,q⟩ := h
  refine ⟨n,Y,sm,j,i,v,u,ne.symm,?_⟩
  rw [min_comm]
  exact q.imp_right (fun ⟨e,hx,hy⟩ => ⟨e,hy,hx⟩)

structure Core (G : SimpleGraph V) (w : V → V → ℕ) (A : Finset V) : Prop where
  some : A.Nonempty
  marked : A ⊆ ports G w
  link : ∀ x ∈ A, ∃ y ∈ A, Link G w x y
  turn : ∀ x ∈ A, ∃ y ∈ A, Turnable G w x y

/-- Remove an isolated vertex, or designate a vertex with no turn. -/
theorem peel (hA : A ⊆ ports G w) :
    (∃ B ⊆ A, (∀ x ∈ A \ B, ∀ y ∈ A \ B, ¬Link G w x y) ∧
      ∀ x ∈ B, ∀ y ∈ B, ¬Turnable G w x y) ∨ ∃ S, Core G w S := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases h : ∃ S, Core G w S
    · exact .inr h
    left
    by_cases n : A.Nonempty
    · have ex : ∃ x ∈ A, (¬∃ y ∈ A, Link G w x y) ∨ (¬∃ y ∈ A, Turnable G w x y) := by
        by_contra nh
        have both (x : V) (hx : x ∈ A) :
            (∃ y ∈ A, Link G w x y) ∧ (∃ y ∈ A, Turnable G w x y) := by
          exact ⟨Classical.byContradiction fun k => nh ⟨x,hx,.inl k⟩,
            Classical.byContradiction fun k => nh ⟨x,hx,.inr k⟩⟩
        exact h ⟨A,n,hA,fun x hx => (both x hx).1,fun x hx => (both x hx).2⟩
      obtain ⟨x,hx,hh⟩ := ex
      obtain ⟨B,sub,free,apart⟩ :=
        (ih (A.erase x) (Finset.erase_ssubset hx) ((Finset.erase_subset x A).trans hA)).resolve_right h
      have incl := sub.trans (Finset.erase_subset x A)
      rcases hh with isolated | designate
      · refine ⟨B,incl,?_,apart⟩
        intro a ha b hb e
        obtain ⟨ma,na⟩ := Finset.mem_sdiff.mp ha
        obtain ⟨mb,nb⟩ := Finset.mem_sdiff.mp hb
        by_cases ea : a = x
        · exact isolated ⟨b,mb,ea ▸ e⟩
        by_cases eb : b = x
        · exact isolated ⟨a,ma,eb ▸ e.symm⟩
        exact free a (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨ea,ma⟩,na⟩) b
          (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨eb,mb⟩,nb⟩) e
      · have sh : A \ insert x B ⊆ A.erase x \ B := by
          intro a ha
          simp only [Finset.mem_sdiff,Finset.mem_insert,not_or] at ha
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨ha.2.1,ha.1⟩,ha.2.2⟩
        have sub' := Finset.insert_subset hx incl
        refine ⟨insert x B,sub',fun a ha b hb => free a (sh ha) b (sh hb),?_⟩
        intro a ha b hb e
        rcases Finset.mem_insert.mp ha with rfl|ma
        · exact designate ⟨b,sub' hb,e⟩
        rcases Finset.mem_insert.mp hb with rfl|mb
        · exact designate ⟨a,incl ma,e.symm⟩
        exact apart a ma b mb e
    · rw [Finset.not_nonempty_iff_eq_empty.mp n]
      exact ⟨∅,by simp⟩

variable {n : ℕ} {Y : Ring G n} {i j : Fin n}

/-- A designated pair is separated by at least three along either arc. -/
theorem apart_arc (sm : Y.mass w ≤ 16)
    (apart : ∀ x ∈ B, ∀ y ∈ B, ¬Turnable G w x y)
    (bi : Y.v i ∈ B) (bj : Y.v j ∈ B) (ne : i ≠ j) :
    3 ≤ Y.arc w i j ∧ (Rapid G w (Y.v i) → Rapid G w (Y.v j) → 4 ≤ Y.arc w i j) := by
  have lo : 3 ≤ min (Y.arc w i j) (Y.arc w j i) := by
    by_contra! h
    exact apart _ bi _ bj ⟨n,Y,sm,i,j,rfl,rfl,ne,.inl (by omega)⟩
  refine ⟨by omega,?_⟩
  intro hi hj
  by_contra! h
  exact apart _ bi _ bj ⟨n,Y,sm,i,j,rfl,rfl,ne,.inr ⟨by omega,hi,hj⟩⟩

theorem spread_of_apart (hw : Weights w)
    (apart : ∀ x ∈ B, ∀ y ∈ B, ¬Turnable G w x y) (S : Mark G w) :
    2 * (B ∩ S.val.toFinset).card ≤ Nat.card S.val := by
  obtain ⟨n,Y,sm,eq⟩ := S.property
  let I := Finset.univ.filter (fun i => Y.v i ∈ B)
  have im : I.image Y.v = B ∩ S.val.toFinset := by
    ext v
    rw [Finset.mem_image,Finset.mem_inter,Set.mem_toFinset,← eq]
    constructor
    · rintro ⟨i,h,rfl⟩
      exact ⟨(Finset.mem_filter.mp h).2,Y.vertex i⟩
    · rintro ⟨h,i,rfl⟩
      exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩
  have dis : Disjoint I (I.image nxt) := by
    refine Finset.disjoint_left.mpr ?_
    intro j hj h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    have ne : i ≠ nxt i := fun e => (Y.adj i).ne (congrArg Y.v e)
    have lb := (apart_arc sm apart (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2 ne).1
    have ub := (Y.path i (nxt i)).cost_le hw
    rw [Ring.path_cost,gap_one Y.three] at ub
    omega
  have inj : Function.Injective (nxt : Fin n → Fin n) := fun i j e =>
    by simpa using congrArg prv e
  have sz := Finset.card_le_univ (I ∪ I.image nxt)
  rw [Finset.card_union_of_disjoint dis,Finset.card_image_of_injective _ inj,
    Fintype.card_fin] at sz
  rw [← im,Finset.card_image_of_injective _ Y.inj,← eq,Y.vertex_count]
  omega

theorem triple_of_apart (hw : Weights w) (ha : Avoids G w)
    (apart : ∀ x ∈ B, ∀ y ∈ B, ¬Turnable G w x y) (S : Mark G w)
    (six : Nat.card S.val = 6) (three : (B ∩ S.val.toFinset).card = 3) :
    (B.filter (Rapid G w) ∩ S.val.toFinset).card ≤ 1 := by
  by_contra! big
  obtain ⟨x,hx,y,hy,ne⟩ := Finset.one_lt_card.mp big
  obtain ⟨hx,sx⟩ := Finset.mem_inter.mp hx
  obtain ⟨hy,sy⟩ := Finset.mem_inter.mp hy
  obtain ⟨bx,rx⟩ := Finset.mem_filter.mp hx
  obtain ⟨by',ry⟩ := Finset.mem_filter.mp hy
  have smaller : ({x,y} : Finset V).card < (B ∩ S.val.toFinset).card := by
    rw [three]; simp [ne]
  obtain ⟨z,hz,dist⟩ := Finset.exists_mem_notMem_of_card_lt_card smaller
  obtain ⟨bz,sz⟩ := Finset.mem_inter.mp hz
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at dist
  obtain ⟨n,Y,sm,eq⟩ := S.property
  rw [← eq,Y.vertex_count] at six
  rw [Set.mem_toFinset,← eq] at sx sy sz
  obtain ⟨i,rfl⟩ := sx
  obtain ⟨j,rfl⟩ := sy
  obtain ⟨k,rfl⟩ := sz
  have ij : i ≠ j := fun e => ne (congrArg Y.v e)
  have ki : k ≠ i := fun e => dist.1 (congrArg Y.v e)
  have kj : k ≠ j := fun e => dist.2 (congrArg Y.v e)
  have a := (apart_arc sm apart bx by' ij).2 rx ry
  have b := (apart_arc sm apart by' bx ij.symm).2 ry rx
  have c := (apart_arc sm apart bx bz ki.symm).1
  have d := (apart_arc sm apart by' bz kj.symm).1
  have e := (apart_arc sm apart bz bx ki).1
  have f := (apart_arc sm apart bz by' kj).1
  have := short_cases hw ha Y sm
  have := Y.arc_add w ij
  have := Y.arc_add w ki
  rcases le_total (gap i k) (gap i j) with h|h <;> have := Y.arc_concat w h <;> omega

theorem scheme_or_core (hw : Weights w) (ha : Avoids G w) :
    (∃ B W, Scheme G w B W) ∨ ∃ A, Core G w A := by
  rcases peel (Finset.Subset.refl (ports G w)) with ⟨B,sub,free,apart⟩|core
  · left
    refine ⟨B,B.filter (Rapid G w),sub,Finset.filter_subset ..,?_,?_,
      spread_of_apart hw apart,triple_of_apart hw ha apart⟩
    · intro x hx y hy
      obtain ⟨m,e,d⟩ := direct_iff.mp hy
      refine Finset.mem_filter.mpr ⟨?_,x,direct_iff.mpr ⟨(Finset.mem_sdiff.mp hx).1,e.symm,
        fun S sy sx => d S sx sy⟩⟩
      by_contra h
      exact free x hx y (Finset.mem_sdiff.mpr ⟨m,h⟩) (.inl ⟨e,d⟩)
    · intro x hx y hy ne a b xa yb p hp lp out
      exact free x hx y hy (.inr ⟨ne,a,b,xa,yb,p,hp,lp,out⟩)
  · exact .inr core

#print axioms scheme_or_core
end Hobbs.Expansion
end FileEndpoints

-- Hobbs.R2.EFlow
section FileEFlow
/-! Alternating chains in the graph itself. There is no disjointness condition
on different exterior paths at this stage. Cutting at intersections is allowed. -/
open SimpleGraph
namespace Hobbs.Expansion
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V → V → ℕ}
variable {x y z a b : V} {A : Finset V} {S T : Mark G w}
variable {r t d e s : ℕ}
open scoped Classical

/-- An exterior leg with its exact length. Interior vertices are not ports. -/
structure Road (G : SimpleGraph V) (w : V → V → ℕ) (x y : V) (r : ℕ) : Prop where
  src : x ∈ ports G w
  dst : y ∈ ports G w
  ne : x ≠ y
  cap : r ≤ 10
  path : (r = 1 ∧ G.Adj x y ∧ Different G w x y) ∨
    ∃ a b, G.Adj x a ∧ G.Adj y b ∧ ∃ p : G.Walk a b,
      p.IsPath ∧ p.length + 2 = r ∧ Outside w p

theorem Road.symm (h : Road G w x y r) : Road G w y x r := by
  refine ⟨h.dst,h.src,h.ne.symm,h.cap,?_⟩
  rcases h.path with ⟨eq,f,q⟩|⟨a,b,f,g,p,hp,lp,out⟩
  · exact .inl ⟨eq,f.symm,fun S sy sx => q S sx sy⟩
  · exact .inr ⟨b,a,g,f,p.reverse,hp.reverse,by simpa,
      fun v hv => out _ (by simpa using hv)⟩

theorem Link.road (h : Link G w x y) (hx : x ∈ ports G w) (hy : y ∈ ports G w) :
    ∃ r, Road G w x y r ∧ r ≤ 6 := by
  rcases h with ⟨f,q⟩|⟨ne,a,b,f,g,p,hp,lp,out⟩
  · exact ⟨1,⟨hx,hy,f.ne,by decide,.inl ⟨rfl,f,q⟩⟩,by decide⟩
  · exact ⟨_,⟨hx,hy,ne,by show p.length+2 ≤ 10; omega,
      .inr ⟨a,b,f,g,p,hp,rfl,out⟩⟩,by omega⟩

theorem Road.positive (h : Road G w x y r) : 1 ≤ r := by
  rcases h.path with ⟨eq,_⟩|⟨_,_,_,_,_,_,eq,_⟩ <;> omega

section
variable [DecidableRel G.Adj]
theorem Road.rapid (cubic : ∀ v, G.degree v = 3)
    (h : Road G w x y r) (rx : Rapid G w x) : r = 1 := by
  obtain ⟨z,hz⟩ := rx
  obtain ⟨mz,xz,dif⟩ := direct_iff.mp hz
  obtain ⟨S,sx⟩ := port_iff.mp h.src
  rcases h.path with ⟨eq,_⟩ | ⟨a,b,xa,_,p,_,_,out⟩
  · exact eq
  · have oa := out a p.start_mem_support
    have eq := outside_unique cubic sx xz xa (dif S sx) (fun sa => oa (port_iff.mpr ⟨S,sa⟩))
    exact (oa (eq ▸ mz)).elim

/-- A return at the departure port allows the two exterior legs to be
joined at the unique external neighbor. Erase loops only inside the exterior. -/
theorem Road.merge (cubic : ∀ v, G.degree v = 3)
    (h : Road G w x y r) (k : Road G w x z t) (ne : y ≠ z)
    (hr : r ≤ 6) (ht : t ≤ 6) :
    ∃ u, Road G w y z u ∧ u+2 ≤ r+t := by
  obtain ⟨S,sx⟩ := port_iff.mp h.src
  rcases h.path with ⟨eq,xy,dy⟩ | ⟨a,b,xa,yb,p,hp,lp,out⟩
  · rcases k.path with ⟨_,xz,dz⟩|⟨c,_,xc,_,q,_,_,oc⟩
    · exact (ne (outside_unique cubic sx xy xz (dy S sx) (dz S sx))).elim
    · have nc := oc c q.start_mem_support
      have eq := outside_unique cubic sx xy xc (dy S sx) (fun sc => nc (port_iff.mpr ⟨S,sc⟩))
      exact (nc (eq ▸ h.dst)).elim
  have na := out a p.start_mem_support
  rcases k.path with ⟨_,xz,dz⟩|⟨c,d,xc,zd,q,hq,lq,oc⟩
  · have eq := outside_unique cubic sx xz xa (dz S sx) (fun sa => na (port_iff.mpr ⟨S,sa⟩))
    exact (na (eq ▸ k.dst)).elim
  have nc := oc c q.start_mem_support
  have eq := outside_unique cubic sx xa xc (fun sa => na (port_iff.mpr ⟨S,sa⟩))
    (fun sc => nc (port_iff.mpr ⟨S,sc⟩))
  subst c
  let v := p.reverse.append q
  have le := v.length_bypass_le_length
  have len : v.length = p.length + q.length := by simp [v]
  refine ⟨v.bypass.length+2,⟨h.dst,k.dst,ne,by omega,
    .inr ⟨b,d,yb,zd,v.bypass,v.bypass_isPath,rfl,?_⟩⟩,by omega⟩
  intro u hu
  rcases (Walk.mem_support_append_iff ..).mp (v.support_bypass_subset_support hu) with l | l
  · exact out u (by simpa using l)
  · exact oc u l

omit [DecidableRel G.Adj] in
theorem Road.different (hw : Weights w) (ha : Avoids G w)
    (h : Road G w x y r) (hr : r ≤ 6) : Different G w x y := by
  rcases h.path with ⟨_,_,dif⟩|⟨a,b,f,g,p,hp,lp,out⟩
  · exact dif
  intro S sx sy
  obtain ⟨n,Y,sm,eq⟩ := S.property
  rw [← eq] at sx sy
  obtain ⟨i,rfl⟩ := sx
  obtain ⟨j,rfl⟩ := sy
  have miss (v : V) (hv : v ∈ ports G w) : v ∉ p.support := fun t => out v t hv
  have path : (Walk.cons f (p.concat g.symm)).IsPath := by
    apply (Walk.cons_isPath_iff ..).mpr
    refine ⟨hp.concat (miss _ h.dst) _,?_⟩
    simp [Walk.support_concat, miss _ h.src,h.ne]
  have leaves : a ∉ Y.vertices := fun t => out a p.start_mem_support (port_iff.mpr ⟨S,eq ▸ t⟩)
  have same : i = j := leave hw ha sm path (by simp only [Walk.length_cons,Walk.length_concat]; omega)
    (by simpa using leaves) (Walk.end_mem_support _)
  exact h.ne (congrArg Y.v same)
end

structure Pass (S : Mark G w) (x y : V) (d : ℕ) : Prop where
  src : x ∈ S.val
  dst : y ∈ S.val
  ne : x ≠ y
  cap : d ≤ 1
  ordinary : d = 0 → Turnable G w x y

theorem Turnable.pass (h : Turnable G w x y) :
    ∃ S : Mark G w, Pass S x y 0 := by
  have th := h
  obtain ⟨n,Y,sm,i,j,rfl,rfl,ne,_⟩ := h
  exact ⟨Mark.ofRing sm,Y.vertex i,Y.vertex j,Y.inj.ne ne,by decide,fun _ => th⟩

/-- The state records whether the next step is a passage through a marked
circle (left) or an exterior segment (right). The three counters are the
number of unrestricted turns, the number of long segments, and total segment length. -/
def excess (r : ℕ) : ℕ := if r ≤ 6 then 0 else 1

inductive Flow (G : SimpleGraph V) (w : V → V → ℕ) :
    V ⊕ V → V ⊕ V → List (Mark G w) → ℕ → ℕ → ℕ → Prop where
  | nil (p : V ⊕ V) : Flow G w p p [] 0 0 0
  | turn {S x y q L a d e s} : Pass (G := G) (w := w) S x y a →
      Flow G w (.inr y) q L d e s → Flow G w (.inl x) q (S::L) (a+d) e s
  | road {x y q L r d e s} : Road G w x y r →
      Flow G w (.inl y) q L d e s → Flow G w (.inr x) q L d (excess r+e) (r+s)

namespace Flow
variable {p q u : V ⊕ V} {L M : List (Mark G w)} {d' e' s' : ℕ}

theorem join (h : Flow G w p q L d e s) (k : Flow G w q u M d' e' s') :
    Flow G w p u (L ++ M) (d+d') (e+e') (s+s') := by
  induction h with
  | nil => simpa
  | turn f _ ih =>
    simp only [List.cons_append,Nat.add_assoc]
    exact .turn f (ih k)
  | road f _ ih =>
    simp only [Nat.add_assoc]
    exact .road f (ih k)

theorem pass (h : Pass S x y d) : Flow G w (.inl x) (.inr y) [S] d 0 0 := by
  simpa using Flow.turn h (.nil (.inr y))

theorem leg (h : Road G w x y r) :
    Flow G w (.inr x) (.inl y) [] 0 (excess r) r := by
  simpa using Flow.road h (.nil (.inl y))

theorem rev (h : Flow G w p q L d e s) : Flow G w q.swap p.swap L.reverse d e s := by
  induction h with
  | nil => exact .nil _
  | turn f _ ih =>
    have h := ih.join (pass ⟨f.dst,f.src,f.ne.symm,f.cap,fun h => (f.ordinary h).symm⟩)
    simpa [Nat.add_comm] using h
  | road f _ ih => simpa [Nat.add_comm] using ih.join (leg f.symm)

theorem arrival (h : Flow G w p (.inr y) L d e s) (non : L ≠ []) :
    ∃ S ∈ L, y ∈ S.val := by
  have v := h.rev
  change Flow G w (.inl y) p.swap L.reverse d e s at v
  generalize hL : L.reverse = M at v
  generalize hp : p.swap = q at v
  cases v with
  | nil => exact (non (by simpa using hL)).elim
  | @turn S _ _ _ _ _ _ _ _ f _ =>
    exact ⟨S,List.mem_reverse.mp (by rw [hL]; simp),f.src⟩

theorem ends [DecidableRel G.Adj] (cubic : ∀ v, G.degree v = 3)
    (hw : Weights w) (ha : Avoids G w)
    (h : Flow G w (.inl x) (.inr y) L d e s) (nd : L.Nodup) :
    L ≠ [] ∧ x ≠ y := by
  cases h with
  | @turn S _ z _ M _ _ _ _ f k =>
    refine ⟨by simp,?_⟩
    by_cases non : M = []
    · subst M
      cases k with
      | nil => exact f.ne
      | road g l => cases l
    obtain ⟨T,tm,ty⟩ := k.arrival non
    have ne : S ≠ T := fun eq => (List.nodup_cons.mp nd).1 (eq.symm ▸ tm)
    exact fun eq => Set.disjoint_left.mp (Mark.disjoint (fun v => (cubic v).le) hw ha ne)
      f.src (eq.symm ▸ ty)

/-- Split off the last exterior leg of a nonempty path supporting a turn. -/
theorem last_leg (h : Flow G w (.inl x) (.inl y) L d e s) (non : L ≠ []) :
    ∃ z r e' s', Road G w z y r ∧ Flow G w (.inl x) (.inr z) L d e' s' ∧
      e = excess r + e' ∧ s = r+s' := by
  have v := h.rev
  change Flow G w (.inr y) (.inr x) L.reverse d e s at v
  generalize hL : L.reverse = M at v
  cases v with
  | nil => exact (non (by simpa using hL)).elim
  | @road _ z _ _ r _ e' s' f k =>
    exact ⟨z,r,e',s',f.symm,by simpa [← hL] using k.rev,rfl,rfl⟩

/-- When a mark is known to occur, discard the portion preceding it. -/
theorem suffix (h : Flow G w p (.inl y) L d e s) (hd : d = 0) (he : e = 0)
    (nd : L.Nodup) (mem : S ∈ L) :
    ∃ z M t, z ∈ S.val ∧ S ∉ M ∧ M.Nodup ∧ Flow G w (.inr z) (.inl y) M 0 0 t := by
  generalize hq : Sum.inl (β := V) y = q at h
  induction h with
  | nil => simp at mem
  | @turn T _ z _ M a d e t f k ih =>
    rcases List.mem_cons.mp mem with eq|later
    · subst T
      obtain ⟨no,nd'⟩ := List.nodup_cons.mp nd
      rw [he, show d = 0 by omega] at k
      exact ⟨z,M,t,f.dst,no,nd',k⟩
    · exact ih (by omega) he (List.nodup_cons.mp nd).2 later hq
  | road _ _ ih => exact ih hd (by omega) nd mem hq

end Flow

/-- A closed alternating chain, before enforcing disjoint exterior interiors. -/
def Circuit (G : SimpleGraph V) (w : V → V → ℕ) (k e s : ℕ) : Prop :=
  ∃ p L d, Flow G w p p L d e s ∧ L.Nodup ∧ L ≠ [] ∧ L.length = k ∧ d + e ≤ 1

theorem excess_zero (r : ℕ) : excess r = 0 ↔ r ≤ 6 := by
  simp [excess]

section
variable [DecidableRel G.Adj] (cubic : ∀ v, G.degree v = 3)
    (hw : Weights w) (ha : Avoids G w)
include cubic hw ha

theorem close_here {L : List (Mark G w)} {d e : ℕ}
    (h : Flow G w (.inr x) (.inl y) L d e s) (zero : d = 0) (short : e = 0)
    (nd : L.Nodup) (sx : x ∈ S.val) (sy : y ∈ S.val) (miss : S ∉ L) :
    ∃ k e s, Circuit G w k e s := by
  by_cases ne : y ≠ x
  · subst d e
    have turn : Pass S y x 1 := ⟨sy,sx,ne,le_rfl,by simp⟩
    exact ⟨_,_,_,_,_,_,.turn turn h,List.nodup_cons.mpr ⟨miss,nd⟩,by simp,rfl,by decide⟩
  obtain rfl := not_ne_iff.mp ne
  cases h with
  | @road _ a _ M r d e s h k =>
    have hr := (excess_zero r).mp (by omega)
    have non : L ≠ [] := by
      rintro rfl
      cases k with
      | nil => exact h.ne rfl
    obtain ⟨b,t,e',s',f,g,ef,_⟩ := k.last_leg non
    have ht := (excess_zero t).mp (by omega)
    have ne := (g.ends cubic hw ha nd).2
    obtain ⟨u,v,_⟩ := Road.merge cubic h f.symm ne hr ht
    refine ⟨_,_,_,_,_,_,.road v.symm g,nd,non,rfl,?_⟩
    unfold excess
    split <;> omega

/-- If the two-sided core is nonempty, a successive walk must revisit a
mark. Taking the suffix from that mark avoids any other repeated mark. -/
theorem Core.circuit (h : Core G w A) : ∃ k e s, Circuit G w k e s := by
  by_contra no
  obtain ⟨x,hx⟩ := h.some
  have go (n : ℕ) : ∃ y ∈ A, ∃ L s, Flow G w (.inl x) (.inl y) L 0 0 s ∧
      L.Nodup ∧ L.length = n := by
    induction n with
    | zero => exact ⟨x,hx,[],0,.nil _,by simp,rfl⟩
    | succ n ih =>
      obtain ⟨y,hy,L,s,f,nd,len⟩ := ih
      obtain ⟨z,hz,t⟩ := h.turn y hy
      obtain ⟨S,u⟩ := t.pass
      have miss : S ∉ L := by
        intro mem
        obtain ⟨b,M,t,sb,sm,nm,k⟩ := f.suffix rfl rfl nd mem
        exact no (close_here cubic hw ha k rfl rfl nm sb u.src sm)
      obtain ⟨v,hv,l⟩ := h.link z hz
      obtain ⟨r,g,hr⟩ := l.road (h.marked hz) (h.marked hv)
      refine ⟨v,hv,L ++ [S],s+r,?_,?_,by simp [len]⟩
      · have chain := f.join (Flow.turn u (Flow.leg g))
        simpa [(excess_zero _).mpr hr] using chain
      · simpa [List.nodup_append',nd] using miss
  obtain ⟨_,_,L,_,_,nd,len⟩ := go (Fintype.card (Mark G w)+1)
  have ub := Finset.card_le_univ L.toFinset
  rw [List.toFinset_card_of_nodup nd] at ub
  omega

end

structure Minimal (G : SimpleGraph V) (w : V → V → ℕ) (k e s : ℕ) : Prop where
  closed : Circuit G w k e s
  optimal : ∀ {l f t}, Circuit G w l f t →
    k ≤ l ∧ (k = l → e ≤ f ∧ (e = f → s ≤ t))

theorem least_circuit (existsC : ∃ k e s, Circuit G w k e s) :
    ∃ k e s, Minimal G w k e s := by
  let k := Nat.find existsC
  have ex : ∃ e s, Circuit G w k e s := Nat.find_spec existsC
  let e := Nat.find ex
  have ex' : ∃ s, Circuit G w k e s := Nat.find_spec ex
  refine ⟨k,e,Nat.find ex',Nat.find_spec ex',?_⟩
  intro l f t h
  refine ⟨Nat.find_min' existsC ⟨f,t,h⟩,?_⟩
  rintro rfl
  refine ⟨Nat.find_min' ex ⟨t,h⟩,?_⟩
  rintro rfl
  exact Nat.find_min' ex' h

theorem scheme_or_minimal [DecidableRel G.Adj] (cubic : ∀ v, G.degree v = 3)
    (hw : Weights w) (ha : Avoids G w) :
    (∃ B W, Scheme G w B W) ∨ ∃ k e s, Minimal G w k e s := by
  exact (scheme_or_core hw ha).imp_right (fun ⟨_,h⟩ => least_circuit (h.circuit cubic hw ha))

#print axioms scheme_or_minimal
end Hobbs.Expansion
end FileEFlow

-- Hobbs.R2.ECuts
section FileECuts
/-! Shortcuts at a minimal circuit. All shortcuts may use exterior paths
outside the original set of connections. -/
open SimpleGraph
namespace Hobbs.Expansion
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V → V → ℕ}
variable {x y z a b c u v : V} {S T : Mark G w} {L M : List (Mark G w)}
variable {r t d e s k i j h f g l m n : ℕ}
open scoped Classical

/-- A shortcut may meet or cross another exterior leg at an interior vertex. -/
def InsideLeg (G : SimpleGraph V) (w : V → V → ℕ) (x y : V) (r : ℕ) (z : V) :=
  ∃ i j, Trace G w x z i ∧ Trace G w y z j ∧ i+j+2 = r

theorem inside_leg {p : G.Walk a b} (xa : G.Adj x a) (yb : G.Adj y b)
    (out : Outside w p) (mem : z ∈ p.support) :
    InsideLeg G w x y (p.length+2) z := by
  have le := p.length_takeUntil_le_length mem
  refine ⟨(p.takeUntil z mem).length,(p.dropUntil z mem).length,
    ⟨a,xa,_,le_rfl,fun v hv => out v (p.support_takeUntil_subset_support mem hv)⟩,
    ⟨b,yb,(p.dropUntil z mem).reverse,by simp,
      fun v hv => out v (p.support_dropUntil_subset_support mem (by simpa using hv))⟩,?_⟩
  rw [Walk.length_takeUntil] at le
  rw [Walk.length_takeUntil,Walk.length_dropUntil]
  omega

theorem Trace.stitch (tx : Trace G w x a i) (ty : Trace G w y b j)
    (mx : x ∈ ports G w) (my : y ∈ ports G w) (ne : x ≠ y)
    (touch : a = b ∨ G.Adj a b) (bound : i+j+3 ≤ 10) :
    ∃ r, Road G w x y r ∧ r ≤ i+j+3 := by
  have tx' : Trace G w x b (i+1) := by
    rcases touch with rfl|e
    · exact tx.mono (by omega)
    · exact tx.extend e ty.out
  obtain ⟨u,xu,p,lp,op⟩ := tx'
  obtain ⟨v,yv,q,lq,oq⟩ := ty
  let t := p.append q.reverse
  have len : t.length = p.length+q.length := by simp [t]
  have le := t.length_bypass_le_length
  refine ⟨t.bypass.length+2,⟨mx,my,ne,by omega,
    .inr ⟨u,v,xu,yv,_,t.bypass_isPath,rfl,?_⟩⟩,by omega⟩
  intro z hz
  rcases (Walk.mem_support_append_iff ..).mp (t.support_bypass_subset_support hz) with h|h
  · exact op z h
  · exact oq z (by simpa using h)

theorem Trace.exit (tx : Trace G w x a i) (mx : x ∈ ports G w) (my : y ∈ ports G w)
    (ne : x ≠ y) (edge : G.Adj y a) (bound : i+2 ≤ 10) :
    ∃ r, Road G w x y r ∧ r ≤ i+2 := by
  obtain ⟨u,xu,p,lp,op⟩ := tx
  have le := p.length_bypass_le_length
  exact ⟨p.bypass.length+2,⟨mx,my,ne,by omega,
    .inr ⟨u,a,xu,edge,p.bypass,p.bypass_isPath,rfl,fun z hz => op z (p.support_bypass_subset_support hz)⟩⟩,
    by omega⟩

namespace Minimal

/-- Every exterior leg is shortest among all paths with the same endpoints. -/
theorem tight (min : Minimal G w k f n)
    (_road : Road G w x y r) (back : Flow G w (.inl y) (.inr x) L d e s)
    (nd : L.Nodup) (size : k = L.length) (long : f = excess r + e)
    (total : n = r+s) (budget : d+f ≤ 1) (alt : Road G w x y t) :
    r ≤ t := by
  have non : L ≠ [] := by rintro rfl; cases back
  by_contra! lt
  have le : excess t ≤ excess r := by unfold excess; split_ifs <;> omega
  have cand : Circuit G w k (excess t+e) (t+s) :=
    ⟨_,_,_,.road alt back,nd,non,size.symm,by omega⟩
  obtain ⟨_,h⟩ := (min.optimal cand).2 rfl
  have := (min.optimal cand).2 rfl
  have := h (by omega)
  omega

theorem short_cut (min : Minimal G w k f n) (back : Flow G w (.inl y) (.inr x) L d e s)
    (nd : L.Nodup) (smaller : L.length < k)
    (road : Road G w x y r) (budget : d + (excess r + e) ≤ 1) : False := by
  have non : L ≠ [] := by rintro rfl; cases back
  have cand : Circuit G w L.length (excess r + e) (r+s) :=
    ⟨_,_,_,.road road back,nd,non,rfl,budget⟩
  exact smaller.not_ge (min.optimal cand).1

section
variable [DecidableRel G.Adj] (cubic : ∀ v, G.degree v = 3)
    (hw : Weights w) (ha : Avoids G w)
include cubic hw ha

/-- An exterior vertex cannot be close enough to close a shorter circuit. -/
theorem cannot_join (min : Minimal G w k f n)
    (back : Flow G w (.inl y) (.inr x) L d e s)
    (nd : L.Nodup) (smaller : L.length < k)
    (mx : x ∈ ports G w) (my : y ∈ ports G w)
    (tx : Trace G w x a i) (ty : Trace G w y b j)
    (touch : a = b ∨ G.Adj a b) (bound : i+j+3 ≤ 10)
    (budget : d+e+excess (i+j+3) ≤ 1) : False := by
  have ne := (back.ends cubic hw ha nd).2
  obtain ⟨r,road,le⟩ := tx.stitch ty mx my ne.symm touch bound
  have small : excess r ≤ excess (i+j+3) := by unfold excess; split_ifs <;> omega
  exact min.short_cut back nd smaller road (by omega)

/-- The two possible joins together cost at most r+t+2. In particular
distinct exterior legs have disjoint interiors and no edge between them. -/
theorem roads_separate (min : Minimal G w k f n)
    (r₁ : Road G w x y r) (r₂ : Road G w u v t)
    (left : Flow G w (.inl y) (.inr u) L d e s)
    (right : Flow G w (.inl v) (.inr x) M h g l)
    (dl : L.Nodup) (dr : M.Nodup) (size : k = L.length + M.length)
    (budget : d+e+h+g+excess r+excess t ≤ 1)
    (ix : InsideLeg G w x y r a) (iu : InsideLeg G w u v t b)
    (touch : a = b ∨ G.Adj a b) : False := by
  obtain ⟨i,j,tx,ty,ij⟩ := ix
  obtain ⟨p,q,tu,tv,pq⟩ := iu
  have nl := List.length_pos_iff_ne_nil.mpr (left.ends cubic hw ha dl).1
  have nr := List.length_pos_iff_ne_nil.mpr (right.ends cubic hw ha dr).1
  have split : ((p+j+3 ≤ 10) ∧ d + e + excess (p+j+3) ≤ 1) ∨
      ((i+q+3 ≤ 10) ∧ h + g + excess (i+q+3) ≤ 1) := by
    have := r₁.cap
    have := r₂.cap
    unfold excess at *
    split_ifs at * <;> omega
  rcases split with ⟨le,cost⟩ | ⟨le,cost⟩
  · exact min.cannot_join cubic hw ha left dl (by omega) r₂.src r₁.dst tu ty
      (touch.imp Eq.symm Adj.symm) le cost
  · exact min.cannot_join cubic hw ha right dr (by omega) r₁.src r₂.dst tx tv touch le cost
end
end Minimal

theorem Flow.empty_in (path : Flow G w (.inl y) (.inl a) L d e s) (nil : L.length = 0) :
    y = a ∧ d = 0 ∧ e = 0 ∧ s = 0 := by
  have := List.length_eq_zero_iff.mp nil
  subst L
  cases path
  exact ⟨rfl,rfl,rfl,rfl⟩

section
variable [DecidableRel G.Adj] (cubic : ∀ v, G.degree v = 3)
    (hw : Weights w) (ha : Avoids G w)
include cubic hw ha

theorem Flow.avoids_port (path : Flow G w (.inl y) (.inl a) L d e s)
    (miss : S ∉ L) (sc : c ∈ S.val) (ne : c ≠ a) : c ≠ y := by
  cases path with
  | nil => exact ne
  | @turn T _ _ _ _ _ _ _ _ f _ =>
    have diff : S ≠ T := fun eq => miss (by simp [eq])
    exact fun eq => Set.disjoint_left.mp (Mark.disjoint (fun v => (cubic v).le) hw ha diff)
      sc (eq.symm ▸ f.src)

theorem Minimal.cannot_land (min : Minimal G w k f n)
    (left : Flow G w (.inl y) (.inl a) L d e s)
    (dl : L.Nodup) (miss : S ∉ L) (my : y ∈ ports G w)
    (sa : a ∈ S.val) (sc : c ∈ S.val) (ne : c ≠ a)
    (ty : Trace G w y z j) (edge : G.Adj c z)
    (free : d+e = 0) (le : j+2 ≤ 6)
    (better : L.length + 1 < k ∨ (L.length + 1 = k ∧ 0 < f)) : False := by
  obtain ⟨r,leg,bnd⟩ := ty.exit my (port_iff.mpr ⟨S,sc⟩)
    (left.avoids_port cubic hw ha miss sc ne).symm edge (by omega)
  have turn : Pass S a c 1 := ⟨sa,sc,ne.symm,le_rfl,by simp⟩
  have path := (Flow.road leg.symm left).join (Flow.pass turn)
  have ex : excess r = 0 := (excess_zero _).mpr (by omega)
  rw [ex, show e = 0 by omega] at path
  have cand : Circuit G w (L.length + 1) 0 (r+s) :=
    ⟨_,_,_,path,by simpa [List.nodup_append',dl] using miss,by simp,by simp,by omega⟩
  obtain ⟨lb,eq⟩ := min.optimal cand
  rcases better with lt | ⟨same,pos⟩
  · omega
  · have := (eq same.symm).1; omega

/-- A chord from a leg interior to an unused port of any visited mark
cuts off a shorter chain, or removes the exceptional long leg. -/
theorem Minimal.leg_mark (min : Minimal G w k f n)
    (leg : Road G w x y r)
    (left : Flow G w (.inl y) (.inl a) L d e s)
    (right : Flow G w (.inr b) (.inr x) M h g l)
    (dl : L.Nodup) (dr : M.Nodup) (sl : S ∉ L) (sr : S ∉ M)
    (size : k = L.length + M.length + 1) (long : f = excess r + e + g)
    (budget : d+h+f ≤ 1)
    (sa : a ∈ S.val) (sb : b ∈ S.val)
    (sc : c ∈ S.val) (na : c ≠ a) (nb : c ≠ b)
    (iz : InsideLeg G w x y r z) (edge : G.Adj c z) : False := by
  obtain ⟨i,j,tx,ty,ij⟩ := iz
  have rev : Flow G w (.inl x) (.inl b) M.reverse h g l := right.rev
  have lm := left.empty_in
  have rm := rev.empty_in
  rw [List.length_reverse] at rm
  have many : r ≤ 6 → 2 ≤ k := by
    intro hr
    by_contra! small
    have ya := (lm (by omega)).1
    have xb := (rm (by omega)).1
    exact leg.different hw ha hr S (xb.symm ▸ sb) (ya.symm ▸ sa)
  have either : (d+e = 0 ∧ j+2 ≤ 6 ∧
      (L.length+1 < k ∨ (L.length+1 = k ∧ 0 < f))) ∨
      (h+g = 0 ∧ i+2 ≤ 6 ∧
      (M.length+1 < k ∨ (M.length+1 = k ∧ 0 < f))) := by
    have := leg.cap
    unfold excess at long
    split at long <;> omega
  rcases either with ⟨free,le,better⟩ | ⟨free,le,better⟩
  · exact min.cannot_land cubic hw ha left dl sl leg.dst sa sc na ty edge free le better
  · exact min.cannot_land cubic hw ha rev (by simpa using dr) (by simpa) leg.src sb sc nb tx edge
      free le (by simpa)

end

/-- A shortest exterior leg has no chord between its interior vertices. -/
theorem Minimal.internal_distance (min : Minimal G w k f n)
    (leg : Road G w x y r) (back : Flow G w (.inl y) (.inr x) L d e s)
    (nd : L.Nodup) (size : k = L.length) (long : f = excess r + e)
    (total : n = r+s) (budget : d+f ≤ 1)
    (tx : Trace G w x a i) (ty : Trace G w y b j)
    (edge : G.Adj a b) : r ≤ i+j+3 := by
  by_contra! h
  have := leg.cap
  obtain ⟨t,v,le⟩ := tx.stitch ty leg.src leg.dst leg.ne (.inr edge) (by omega)
  exact h.not_ge ((min.tight leg back nd size long total budget v).trans le)

#print axioms Minimal.roads_separate
#print axioms Minimal.leg_mark
#print axioms Minimal.internal_distance

end Hobbs.Expansion
end FileECuts

-- Hobbs.R2.ESides
section FileESides
/-! Two side ports of long arcs on different marks. -/
open SimpleGraph
namespace Hobbs.Expansion
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → V → ℕ}
variable {x y z a b c u v : V} {S T : Mark G w} {L M : List (Mark G w)}
variable {r t d e s k i j h f g l m n : ℕ}
open scoped Classical

def toll (w : V → V → ℕ) : {x y : V} → G.Walk x y → ℕ
  | _,_,.nil => 0
  | x,_,.cons (v := y) _ p => w x y + toll w p

theorem chain_walk (w : V → V → ℕ) (P : Chain G n) :
    ∃ p : G.Walk P.start P.finish, p.IsPath ∧ p.length = n ∧ toll w p = P.cost w ∧
      ∀ v ∈ p.support, ∃ j, P.v j = v := by
  induction n with
  | zero =>
    have eq : P.finish = P.start := congrArg P.v (show Fin.last 0 = 0 from rfl)
    rw [eq]
    refine ⟨.nil,by simp,by simp,by simp [toll,Chain.cost],?_⟩
    intro v hv
    exact ⟨0,by simpa [Chain.start] using (show v = P.start by simpa using hv).symm⟩
  | succ n ih =>
    obtain ⟨p,hp,len,wt,sub⟩ := ih P.tail
    have first : G.Adj P.start P.tail.start := P.adj 0
    rw [show P.finish = P.tail.finish from rfl]
    refine ⟨Walk.cons first p,?_,by simp [len],?_,?_⟩
    · refine (Walk.cons_isPath_iff ..).mpr ⟨hp,?_⟩
      intro mem
      obtain ⟨j,hj⟩ := sub _ mem
      have eq : j.succ = 0 := P.inj hj
      simp at eq
    · rw [toll,wt,P.cost_tail]
    · intro v hv
      rcases List.mem_cons.mp hv with eq | mem
      · exact ⟨0,eq.symm⟩
      · obtain ⟨j,hj⟩ := sub _ mem
        exact ⟨j.succ,hj⟩

theorem mark_adjacent (hw : Weights w) (ha : Avoids G w)
    (src : x ∈ S.val) (dst : y ∈ S.val) (edge : G.Adj x y)
    [Fintype V] : Turnable G w x y := by
  obtain ⟨n,Y,sm,eq⟩ := S.property
  rw [← eq] at src dst
  obtain ⟨i,rfl⟩ := src
  obtain ⟨j,rfl⟩ := dst
  have ne : i ≠ j := fun eq => edge.ne (congrArg Y.v eq)
  refine ⟨n,Y,sm,i,j,rfl,rfl,ne,.inl ?_⟩
  rcases Ring.induced_marked hw ha sm edge with p|p
  · have := (Y.path i j).cost_le hw
    rw [Ring.path_cost,p,gap_one Y.three] at this
    exact (min_le_left ..).trans (by simpa [p] using this)
  · have := (Y.path j i).cost_le hw
    have e : i = nxt j := by rw [p,nxt_prv]
    rw [Ring.path_cost,show gap j i = 1 by rw [e,gap_one Y.three]] at this
    exact (min_le_right ..).trans this

theorem small_path (hw : Weights w) (ha : Avoids G w)
    (sx : x ∈ S.val) (sy : y ∈ S.val) :
    ∃ p : G.Walk x y, p.IsPath ∧ p.length ≤ 3 ∧ ∀ v ∈ p.support, v ∈ S.val := by
  obtain ⟨n,Y,sm,eq⟩ := S.property
  rw [← eq] at sx sy
  obtain ⟨i,rfl⟩ := sx
  obtain ⟨j,rfl⟩ := sy
  have arc (i j : Fin n) : ∃ p : G.Walk (Y.v i) (Y.v j),
      p.IsPath ∧ p.length = gap i j ∧ ∀ v ∈ p.support, v ∈ S.val := by
    have t := chain_walk w (Y.path i j)
    rw [show (Y.path i j).start = Y.v i from Y.path_first i j,
        show (Y.path i j).finish = Y.v j from Y.path_last i j] at t
    obtain ⟨q,hq,len,_,sub⟩ := t
    refine ⟨q,hq,len,?_⟩
    intro v hv
    obtain ⟨k,eq'⟩ := sub v hv
    rw [← eq]
    exact ⟨_,eq'⟩
  by_cases le : gap i j ≤ 3
  · obtain ⟨q,hq,len,sub⟩ := arc i j
    exact ⟨q,hq,len.le.trans le,sub⟩
  · have ne : i ≠ j := by rintro rfl; simp at le
    have := gap_add ne
    have := short_cases hw ha Y sm
    obtain ⟨q,hq,len,sub⟩ := arc j i
    exact ⟨q.reverse,hq.reverse,by rw [Walk.length_reverse]; omega,
      fun v hv => sub v (by simpa using hv)⟩

section
variable [Fintype V] [DecidableRel G.Adj]
variable (cubic : ∀ v, G.degree v = 3) (hw : Weights w) (ha : Avoids G w)
include cubic hw ha

theorem double_direct (diff : S ≠ T)
    (sx : x ∈ S.val) (sy : y ∈ S.val) (ta : a ∈ T.val) (tb : b ∈ T.val)
    (xa : G.Adj x a) (yb : G.Adj y b) : x = y := by
  by_contra ne
  obtain ⟨p,hp,lp,sub⟩ := small_path hw ha ta tb
  have sep := Set.disjoint_left.mp (Mark.disjoint (fun v => (cubic v).le) hw ha diff)
  have nx : x ∉ p.support := fun hx => sep sx (sub _ hx)
  have ny : y ∉ p.support := fun hy => sep sy (sub _ hy)
  obtain ⟨n,Y,sm,eq⟩ := S.property
  have out : a ∉ Y.vertices := fun t => sep (eq ▸ t) ta
  rw [← eq] at sx sy
  obtain ⟨i,rfl⟩ := sx
  obtain ⟨j,rfl⟩ := sy
  have path : (Walk.cons xa (p.concat yb.symm)).IsPath :=
    (Walk.cons_isPath_iff ..).mpr ⟨hp.concat ny _,by simp [Walk.support_concat,nx,ne]⟩
  have same : i = j := leave hw ha sm path
    (by simp only [Walk.length_cons,Walk.length_concat]; omega)
    (by simpa using out) (Walk.end_mem_support _)
  exact ne (congrArg Y.v same)

omit cubic hw ha [DecidableRel G.Adj] in
theorem Flow.between (h : Flow G w (.inr b) (.inl c) L d e s) (empty : L.length = 0) :
    Road G w b c s := by
  cases h with
  | road r k =>
    obtain ⟨eq,_,_,len⟩ := k.empty_in empty
    rw [len,Nat.add_zero,← eq]
    exact r

theorem Minimal.side_cut (min : Minimal G w k f n)
    {z : V} (diff : S ≠ T)
    (sa : a ∈ S.val) (tz : z ∈ T.val)
    (pu : Pass S u b i) (pv : Pass T c v j)
    (ua : u ≠ a) (edge : G.Adj u v)
    (left : Flow G w (.inr b) (.inl c) L d e s)
    (right : Flow G w (.inr z) (.inl a) M h g l)
    (dl : L.Nodup) (sl : S ∉ L) (tl : T ∉ L)
    (size : k = L.length + M.length + 2)
    (long : f = e + g) (total : n = s + l)
    (budget : d + e + i + j ≤ 1) : False := by
  have direct : Road G w v u 1 := by
    refine ⟨port_iff.mpr ⟨T,pv.dst⟩,port_iff.mpr ⟨S,pu.src⟩,edge.ne',by decide,
      .inl ⟨rfl,edge.symm,?_⟩⟩
    intro U uv uu
    have eq : U = T := by
      by_contra ne
      exact Set.disjoint_left.mp (Mark.disjoint (fun v => (cubic v).le) hw ha ne) uv pv.dst
    exact Set.disjoint_left.mp (Mark.disjoint (fun v => (cubic v).le) hw ha diff) pu.src (eq ▸ uu)
  have route := (Flow.turn pu left).join (Flow.turn pv (Flow.leg direct))
  have nd : (S::L ++ [T]).Nodup := by
    simp [List.nodup_append',dl,sl,tl,diff]
  have cand : Circuit G w (L.length+2) e (s+1) :=
    ⟨_,_,_,route,nd,by simp,by simp,by omega⟩
  obtain ⟨le,cost⟩ := min.optimal cand
  have ml : M.length = 0 := by omega
  have r := right.between ml
  have := r.positive
  obtain ⟨ll,ss⟩ := cost (by omega)
  have := ss (by omega)
  have one : l = 1 := by omega
  rcases r.path with ⟨_,za,_⟩|⟨_,_,_,_,_,_,eq,_⟩
  · exact ua (double_direct cubic hw ha diff pu.src sa pv.dst tz edge za.symm)
  · omega

omit cubic [DecidableRel G.Adj] in
theorem side_pass (sa : a ∈ S.val) (sb : b ∈ S.val) (su : u ∈ S.val)
    (ua : u ≠ a) (ub : u ≠ b) (side : G.Adj a u ∨ G.Adj u b) :
    ∃ i j, Pass S a u i ∧ Pass S u b j ∧ i+j ≤ 1 := by
  rcases side with au|ub'
  · exact ⟨0,1,⟨sa,su,ua.symm,by decide,fun _ => mark_adjacent hw ha sa su au⟩,
      ⟨su,sb,ub,by decide,by simp⟩,by decide⟩
  · exact ⟨1,0,⟨sa,su,ua.symm,by decide,by simp⟩,
      ⟨su,sb,ub,by decide,fun _ => mark_adjacent hw ha su sb ub'⟩,by decide⟩

/-- At each side vertex, one orientation of the new turn is adjacent
on the mark. The combined cost on the two sides is at most three. -/
theorem Minimal.sides (min : Minimal G w k f n)
    (diff : S ≠ T)
    (sa : a ∈ S.val) (sb : b ∈ S.val) (tc : c ∈ T.val) (tz : z ∈ T.val)
    (su : u ∈ S.val) (tv : v ∈ T.val)
    (ua : u ≠ a) (ub : u ≠ b) (vc : v ≠ c) (vz : v ≠ z)
    (side₁ : G.Adj a u ∨ G.Adj u b) (side₂ : G.Adj c v ∨ G.Adj v z)
    (edge : G.Adj u v)
    (left : Flow G w (.inr b) (.inl c) L d e s)
    (right : Flow G w (.inr z) (.inl a) M h g l)
    (dl : L.Nodup) (sl : S ∉ L) (tl : T ∉ L)
    (dr : M.Nodup) (sr : S ∉ M) (tr : T ∉ M)
    (size : k = L.length + M.length + 2)
    (long : f = e + g) (total : n = s + l)
    (budget : d + h + f ≤ 1) : False := by
  obtain ⟨i,j,pa,pb,ij⟩ := side_pass hw ha sa sb su ua ub side₁
  obtain ⟨p,q,pc,pz,pq⟩ := side_pass hw ha tc tz tv vc vz side₂
  by_cases affordable : d + e + j + p ≤ 1
  · exact min.side_cut cubic hw ha diff sa tz pb pc ua edge left right dl sl tl
      size long total affordable
  · exact min.side_cut cubic hw ha diff.symm tc sb pz pa vc edge.symm right left dr tr sr
      (by omega) (by omega) (by omega) (by omega)

#print axioms Minimal.sides

end
end Hobbs.Expansion
end FileESides

-- Hobbs.R2.EBlocks
section FileEBlocks
/-! Realizations of turns and legs, with both choices of arc on every mark. -/
open SimpleGraph HobbsExact.Marked
namespace Hobbs.Expansion
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → V → ℕ}
variable {x y z a b c u v : V} {S T : Mark G w} {L M : List (Mark G w)}
variable {r t d e s k i j h f g l m n : ℕ}
open scoped Classical

theorem toll_append (w : V → V → ℕ) (p : G.Walk x y) (q : G.Walk y z) :
    toll w (p.append q) = toll w p + toll w q := by
  induction p with
  | nil => simp [toll]
  | cons _ _ ih => simp [toll,ih,Nat.add_assoc]

theorem toll_bounds (hw : Weights w) (p : G.Walk x y) :
    p.length ≤ toll w p ∧ toll w p ≤ 2*p.length := by
  induction p with
  | nil => simp [toll]
  | @cons x y z f p ih =>
    have := hw.cases x y
    rw [Walk.length_cons,toll]
    omega

theorem toll_reverse (hw : Weights w) (p : G.Walk x y) :
    toll w p.reverse = toll w p := by
  induction p with
  | nil => simp [toll]
  | @cons x y z f p ih =>
    rw [Walk.reverse_cons,toll_append,ih]
    simp [toll,hw.symm y x,Nat.add_comm]

structure Arcs (S : Mark G w) (x y : V) where
  lo : G.Walk x y
  hi : G.Walk x y
  simple_lo : lo.IsPath
  simple_hi : hi.IsPath
  mark_lo : ∀ v ∈ lo.support, v ∈ S.val
  mark_hi : ∀ v ∈ hi.support, v ∈ S.val
  range_lo : 1 ≤ toll w lo ∧ toll w lo ≤ 4
  range_mass : 9 ≤ toll w lo + toll w hi ∧ toll w lo + toll w hi ≤ 10
  single : G.Adj x y → w x y = 1 → toll w lo = 1

theorem arcs_of_ring (hw : Weights w) (ha : Avoids G w)
    (Y : Ring G n) (sm : Y.mass w ≤ 16) (eq : Y.vertices = S.val)
    (i j : Fin n) (ne : i ≠ j) :
    ∃ A : Arcs S (Y.v i) (Y.v j), toll w A.lo = min (Y.arc w i j) (Y.arc w j i) := by
  have path (a b : Fin n) : ∃ p : G.Walk (Y.v a) (Y.v b),
      p.IsPath ∧ toll w p = Y.arc w a b ∧ ∀ v ∈ p.support, v ∈ S.val := by
    have t := chain_walk w (Y.path a b)
    rw [show (Y.path a b).start = Y.v a from Y.path_first a b,
        show (Y.path a b).finish = Y.v b from Y.path_last a b,Ring.path_cost] at t
    obtain ⟨q,hq,_,wt,sub⟩ := t
    refine ⟨q,hq,wt,?_⟩
    intro v hv
    obtain ⟨r,eq'⟩ := sub v hv
    rw [← eq]
    exact ⟨_,eq'⟩
  have one (a : Fin n) : Y.arc w a (nxt a) = w (Y.v a) (Y.v (nxt a)) := by
    have ar : arcSet a (nxt a) = {a} := by
      ext z
      rw [mem_arcSet,gap_one Y.three,Finset.mem_singleton]
      constructor
      · intro hh
        exact gap_injective a (by rw [gap_self]; omega)
      · rintro rfl; simp
    simp [Ring.arc,ar,Ring.edge]
  have mass := Y.arc_add w ne
  have pi := Y.arc_pos hw ne
  have pj := Y.arc_pos hw ne.symm
  have cases := short_cases hw ha Y sm
  have small : min (Y.arc w i j) (Y.arc w j i) ≤ 4 := by
    by_cases h : Y.mass w = 10
    · have := Ring.arc_even hw ha h ne
      have := Ring.arc_even hw ha h ne.symm
      omega
    · omega
  have unit (ad : G.Adj (Y.v i) (Y.v j)) (un : w (Y.v i) (Y.v j) = 1) :
      min (Y.arc w i j) (Y.arc w j i) = 1 := by
    rcases Ring.induced_marked hw ha sm ad with h|h
    · have q : Y.arc w i j = 1 := by rw [h,one,← h,un]
      omega
    · have e : i = nxt j := by rw [h,nxt_prv]
      have q : Y.arc w j i = 1 := by rw [e,one,← e,hw.symm,un]
      omega
  obtain ⟨p,hp,cp,sp⟩ := path i j
  obtain ⟨q,hq,cq,sq⟩ := path j i
  have rev := (toll_reverse hw q).trans cq
  have sq' : ∀ z ∈ q.reverse.support, z ∈ S.val := fun z hz => sq _ (by simpa using hz)
  rcases le_total (Y.arc w i j) (Y.arc w j i) with le | le
  · exact ⟨⟨p,q.reverse,hp,hq.reverse,sp,sq',by omega,by omega,
      fun a b => by have := unit a b; omega⟩,by dsimp; omega⟩
  · exact ⟨⟨q.reverse,p,hq.reverse,hp,sq',sp,by omega,by omega,
      fun a b => by have := unit a b; omega⟩,by dsimp; omega⟩

variable [Fintype V]

theorem Pass.arcs [DecidableRel G.Adj] (cubic : ∀ v, G.degree v = 3)
    (hw : Weights w) (ha : Avoids G w)
    (turn : Pass S x y d) :
    ∃ A : Arcs S x y, d = 0 → (toll w A.lo ≤ 2 ∨
      (toll w A.lo = 3 ∧ Rapid G w x ∧ Rapid G w y)) := by
  by_cases h : d = 0
  · obtain ⟨n,Y,sm,i,j,xi,yj,ne,ok⟩ := turn.ordinary h
    have same : Mark.ofRing sm = S := by
      by_contra dif
      exact Set.disjoint_left.mp (Mark.disjoint (fun v => (cubic v).le) hw ha dif) ⟨i,xi⟩ turn.src
    subst x y
    obtain ⟨A,eq⟩ := arcs_of_ring hw ha Y sm (congrArg Subtype.val same) i j ne
    exact ⟨A,fun _ => by rw [eq]; exact ok⟩
  · obtain ⟨n,Y,sm,eq⟩ := S.property
    obtain ⟨i,hi⟩ := (show x ∈ Y.vertices from eq.symm ▸ turn.src)
    obtain ⟨j,hj⟩ := (show y ∈ Y.vertices from eq.symm ▸ turn.dst)
    subst x y
    obtain ⟨A,_⟩ := arcs_of_ring hw ha Y sm (S := S) eq i j
      (fun e => turn.ne (congrArg Y.v e))
    exact ⟨A,fun hh => (h hh).elim⟩

theorem Road.walk (leg : Road G w x y r) :
    ∃ p : G.Walk x y, p.IsPath ∧ p.length = r ∧
      ∀ v ∈ p.support, v ≠ x → v ≠ y → v ∉ ports G w := by
  rcases leg.path with ⟨eq,xy,_⟩ | ⟨a,b,xa,yb,p,hp,len,out⟩
  · exact ⟨.cons xy .nil,by simp [xy.ne],eq.symm,by simp⟩
  · have nx : x ∉ p.support := fun mem => out x mem leg.src
    have ny : y ∉ p.support := fun mem => out y mem leg.dst
    refine ⟨.cons xa (p.concat yb.symm), (Walk.cons_isPath_iff ..).mpr
      ⟨hp.concat ny _,by simp [Walk.support_concat,nx,leg.ne]⟩,
      by simpa [Walk.length_concat],?_⟩
    intro v hv vx vy
    simp only [Walk.support_cons,Walk.support_concat,List.mem_cons,List.mem_append,
      List.mem_nil_iff,or_false] at hv
    exact out v ((hv.resolve_left vx).resolve_right vy)

structure Block (G : SimpleGraph V) (w : V → V → ℕ) where
  S : Mark G w
  x : V
  y : V
  z : V
  d : ℕ
  r : ℕ
  turn : Pass S x y d
  leg : Road G w y z r
  arc : Arcs S x y
  allowed : d = 0 → toll w arc.lo ≤ 2 ∨ (toll w arc.lo = 3 ∧ Rapid G w x ∧ Rapid G w y)
  p : G.Walk y z
  simple : p.IsPath
  len : p.length = r
  out : ∀ v ∈ p.support, v ≠ y → v ≠ z → v ∉ ports G w

namespace Block
variable (B : Block G w)

def num : Turn :=
  ⟨toll w B.arc.lo,toll w B.arc.lo + toll w B.arc.hi,B.arc.hi.length,B.r,2*B.r-toll w B.p⟩

theorem valid (hw : Weights w) : B.num.Valid := by
  have := toll_bounds hw B.arc.hi
  have := toll_bounds hw B.p
  have := B.len
  have := B.arc.range_lo
  have := B.arc.range_mass
  have := B.leg.positive
  simp only [Turn.Valid,num]
  omega

theorem first [DecidableRel G.Adj] (cubic : ∀ v, G.degree v = 3)
    (hw : Weights w) (cost : B.d + excess B.r ≤ 1) :
    B.num.First := by
  refine ⟨B.valid hw,?_⟩
  by_cases h : B.r ≤ 6
  · exact .inl h
  have ex : excess B.r = 1 := if_neg h
  refine .inr ⟨by change 7 ≤ B.r; omega,B.leg.cap,?_⟩
  exact (B.allowed (by omega)).resolve_right (fun k => h (by rw [B.leg.rapid cubic k.2.2]; decide))

theorem ordinary [DecidableRel G.Adj] (cubic : ∀ v, G.degree v = 3)
    (hw : Weights w) (prev : Road G w x B.x r) (cost : B.d + excess B.r = 0) :
    B.num.Ordinary r := by
  refine ⟨B.valid hw,(excess_zero _).mp (show excess B.r = 0 by omega),?_⟩
  exact (B.allowed (by omega)).imp_right
    (fun k => ⟨k.1,prev.symm.rapid cubic k.2.1,B.leg.rapid cubic k.2.2⟩)

theorem numeric (hw : Weights w) :
    B.num.short = toll w B.arc.lo + toll w B.p ∧
    B.num.long = toll w B.arc.hi + toll w B.p ∧
    B.num.edges = B.arc.hi.length + B.r := by
  have := (toll_bounds hw B.p).2
  have := B.len
  simp only [num,Turn.short,Turn.long,Turn.edges]
  refine ⟨by omega, by omega,trivial⟩

end Block
end Hobbs.Expansion
end FileEBlocks

-- Hobbs.R2.ERun
section FileERun
/-! Closed sequences of realized blocks, and cuts at specified occurrences. -/
open SimpleGraph HobbsExact.Marked
namespace Hobbs.Expansion
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V → V → ℕ}
variable {x y z a b : V} {S : Mark G w} {L : List (Mark G w)}
variable {d e s k : ℕ} {B C : Block G w} {P Q R : List (Block G w)}
open scoped Classical

def marks (P : List (Block G w)) := P.map Block.S
def turns (P : List (Block G w)) := (P.map Block.d).sum
def longs (P : List (Block G w)) := (P.map fun b => excess b.r).sum
def lengths (P : List (Block G w)) := (P.map Block.r).sum

@[simp] theorem mark_length : (marks P).length = P.length := by simp [marks]
@[simp] theorem marks_cons : marks (B::P) = B.S::marks P := rfl
@[simp] theorem turns_cons : turns (B::P) = B.d+turns P := by simp [turns]
@[simp] theorem longs_cons : longs (B::P) = excess B.r+longs P := by simp [longs]
@[simp] theorem lengths_cons : lengths (B::P) = B.r+lengths P := by simp [lengths]
@[simp] theorem marks_append : marks (P++Q) = marks P++marks Q := by simp [marks]
@[simp] theorem turns_append : turns (P++Q) = turns P+turns Q := by simp [turns]
@[simp] theorem longs_append : longs (P++Q) = longs P+longs Q := by simp [longs]
@[simp] theorem lengths_append : lengths (P++Q) = lengths P+lengths Q := by simp [lengths]

inductive Run : V → V → List (Block G w) → Prop where
  | nil (x : V) : Run x x []
  | step (B : Block G w) {y P} : Run B.z y P → Run B.x y (B::P)

namespace Run
theorem flow (h : Run x y P) :
    Flow G w (.inl x) (.inl y) (marks P) (turns P) (longs P) (lengths P) := by
  induction h with
  | nil => exact .nil _
  | step B _ ih =>
    simp only [marks_cons,turns_cons,longs_cons,lengths_cons]
    exact .turn B.turn (.road B.leg ih)

theorem road (h : Run B.z y P) :
    Flow G w (.inr B.y) (.inl y) (marks P) (turns P)
      (excess B.r + longs P) (B.r + lengths P) := .road B.leg h.flow

theorem arrival (h : Run x B.x P) :
    Flow G w (.inl x) (.inr B.y) (marks P ++ [B.S]) (turns P + B.d)
      (longs P) (lengths P) := by
  simpa using h.flow.join (Flow.pass B.turn)

theorem join (h : Run x y P) (k : Run y z Q) : Run x z (P++Q) := by
  induction h with
  | nil => exact k
  | step B _ ih => exact .step B (ih k)

theorem split (h : Run x y (P++Q)) : ∃ z, Run x z P ∧ Run z y Q := by
  induction P generalizing x with
  | nil => exact ⟨_,.nil _,h⟩
  | cons B P ih =>
    cases h with
    | step B u =>
      obtain ⟨z,p,q⟩ := ih u
      exact ⟨z,.step B p,q⟩

theorem uncons (h : Run x y (B::P)) : x = B.x ∧ Run B.z y P := by
  cases h
  exact ⟨rfl,by assumption⟩

theorem ordinary [DecidableRel G.Adj] (cubic : ∀ v, G.degree v = 3) (hw : Weights w)
    (h : Run B.z y P) (budget : turns P + longs P = 0) :
    OrdinaryTail B.num.r (P.map Block.num) := by
  induction P generalizing B with
  | nil => trivial
  | cons C P ih =>
    obtain ⟨eq,rest⟩ := h.uncons
    simp only [turns_cons,longs_cons] at budget
    exact ⟨C.ordinary cubic hw (eq ▸ B.leg : Road G w B.y C.x B.r) (by omega),
      ih rest (by omega)⟩

end Run

theorem Flow.real [DecidableRel G.Adj] (cubic : ∀ v, G.degree v = 3) (hw : Weights w)
    (ha : Avoids G w) (h : Flow G w (.inl x) (.inl y) L d e s) :
    ∃ P : List (Block G w), Run x y P ∧ marks P = L ∧ turns P = d ∧ longs P = e ∧ lengths P = s := by
  induction L generalizing x d e s with
  | nil =>
    cases h
    exact ⟨[],.nil _,rfl,rfl,rfl,rfl⟩
  | cons S L ih =>
    cases h with
    | @turn _ _ b _ _ a _ _ _ f u =>
      cases u with
      | @road _ z _ _ r _ _ _ l u =>
        obtain ⟨arc,allowed⟩ := f.arcs cubic hw ha
        obtain ⟨p,hp,len,out⟩ := l.walk
        obtain ⟨P,t,ms,ds,es,ss⟩ := ih u
        let B : Block G w := ⟨S,x,b,z,a,r,f,l,arc,allowed,p,hp,len,out⟩
        exact ⟨B::P,.step B t,by simp [B,ms],by simp [B,ds],by simp [B,es],by simp [B,ss]⟩

/-- A rotation-invariant presentation of the selected circuit. -/
structure Loop (P : List (Block G w)) : Prop where
  travel : ∃ x, Run x x P
  simple : (marks P).Nodup
  nonempty : P ≠ []
  budget : turns P + longs P ≤ 1
  minimal : Minimal G w P.length (longs P) (lengths P)

theorem Minimal.real [DecidableRel G.Adj] (cubic : ∀ v, G.degree v = 3) (hw : Weights w)
    (ha : Avoids G w) (min : Minimal G w k e s) : ∃ P : List (Block G w), Loop P := by
  obtain ⟨p,L,d,flow,nd,ne,len,budget⟩ := min.closed
  have ex : ∃ x, Flow G w (.inl x) (.inl x) L d e s := by
    cases p with
    | inl x => exact ⟨x,flow⟩
    | inr x =>
      cases flow with
      | nil => contradiction
      | @road _ y _ _ _ _ _ _ f k =>
        exact ⟨y,by simpa [Nat.add_comm] using k.join (Flow.leg f)⟩
  obtain ⟨x,loop⟩ := ex
  obtain ⟨P,t,ms,ds,es,ss⟩ := loop.real cubic hw ha
  refine ⟨P,⟨x,t⟩,by rwa [ms],?_,by rwa [ds,es],?_⟩
  · rintro rfl; exact ne ms.symm
  · rw [es,ss,← mark_length,ms,len]
    exact min

namespace Loop
theorem rotate (h : Loop (P ++ Q)) : Loop (Q ++ P) := by
  obtain ⟨⟨x,hx⟩,nd,ne,budget,min⟩ := h
  obtain ⟨z,p,q⟩ := hx.split
  rw [marks_append] at nd
  simp only [List.length_append,turns_append,longs_append,lengths_append] at budget min
  refine ⟨⟨z,q.join p⟩,?_,?_,?_,?_⟩
  · rw [marks_append]
    exact (List.perm_append_comm.nodup_iff).mp nd
  · intro eq
    exact ne (by simpa [List.append_eq_nil_iff] using
      (And.symm (List.append_eq_nil_iff.mp eq)))
  · rw [turns_append,longs_append,Nat.add_comm (turns Q),Nat.add_comm (longs Q)]
    exact budget
  · rw [List.length_append,longs_append,lengths_append,Nat.add_comm Q.length,
      Nat.add_comm (longs Q),Nat.add_comm (lengths Q)]
    exact min

theorem start (h : Loop (B::P)) : Run B.z B.x P := by
  obtain ⟨x,f⟩ := h.travel
  obtain ⟨rfl,k⟩ := f.uncons
  exact k

theorem focus (h : Loop P) (mem : B ∈ P) :
    ∃ Q, Loop (B::Q) ∧ P.Perm (B::Q) := by
  obtain ⟨L,R,rfl⟩ := List.append_of_mem mem
  exact ⟨R++L,h.rotate,List.perm_append_comm⟩

theorem first (h : Loop P) : ∃ B : Block G w, ∃ Q, Loop (B::Q) ∧ turns Q + longs Q = 0 := by
  by_cases ex : ∃ B ∈ P, 0 < B.d + excess B.r
  · obtain ⟨B,mem,pos⟩ := ex
    obtain ⟨Q,g,_⟩ := h.focus mem
    have bound := g.budget
    rw [turns_cons,longs_cons] at bound
    exact ⟨B,Q,g,by omega⟩
  · have all (R : List (Block G w)) (sub : R ⊆ P) : turns R + longs R = 0 := by
      induction R with
      | nil => rfl
      | cons B R ih =>
        have zero : ¬0 < B.d + excess B.r := fun pos => ex ⟨B,sub (by simp),pos⟩
        have := ih (fun x hx => sub (by simp [hx]))
        rw [turns_cons,longs_cons]
        omega
    cases P with
    | nil => exact (h.nonempty rfl).elim
    | cons B P => exact ⟨B,P,h,all P (by simp)⟩

theorem pair (h : Loop P) (mb : B ∈ P) (mc : C ∈ P) (ne : B ≠ C) :
    ∃ L R, Loop (B::(L ++ C::R)) := by
  obtain ⟨Q,g,perm⟩ := h.focus mb
  have hc := (List.mem_cons.mp (perm.mem_iff.mp mc)).resolve_left ne.symm
  obtain ⟨L,R,rfl⟩ := List.append_of_mem hc
  exact ⟨L,R,g⟩

theorem runs (h : Loop (B::(P ++ C::Q))) :
    Run B.z C.x P ∧ Run C.z B.x Q := by
  obtain ⟨z,p,q⟩ := h.start.split
  obtain ⟨rfl,v⟩ := q.uncons
  exact ⟨p,v⟩

theorem unique_marks (h : Loop (B::(P ++ C::Q))) :
    B.S ≠ C.S ∧ B.S ∉ marks P ∧ C.S ∉ marks P ∧ B.S ∉ marks Q ∧ C.S ∉ marks Q ∧
    (marks P).Nodup ∧ (marks Q).Nodup := by
  have nd := h.simple
  simp only [marks_cons,marks_append,List.nodup_cons,List.mem_append,List.mem_cons,
    not_or,List.nodup_append'] at nd
  exact ⟨nd.1.2.1,nd.1.1,fun m => nd.2.2.2 m (by simp),nd.1.2.2,nd.2.2.1.1,
    nd.2.1,nd.2.2.1.2⟩

end Loop
end Hobbs.Expansion
end FileERun

-- Hobbs.R2.ELocal
section FileELocal
/-! All forbidden contacts, stated directly for the blocks of a circuit. -/
open SimpleGraph
namespace Hobbs.Expansion
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V → V → ℕ}
variable {x y z a b : V} {B C : Block G w} {P Q : List (Block G w)}
open scoped Classical

namespace Loop

theorem local_distance (h : Loop P) (mem : B ∈ P)
    {i j : ℕ} (tx : Trace G w B.y a i) (ty : Trace G w B.z b j) (edge : G.Adj a b) :
    B.r ≤ i+j+3 := by
  obtain ⟨Q,g,_⟩ := h.focus mem
  have nd := g.simple
  rw [marks_cons,List.nodup_cons] at nd
  have bound := g.budget
  rw [turns_cons,longs_cons] at bound
  exact g.minimal.internal_distance B.leg (g.start.arrival (B := B))
    (by simpa [List.nodup_append',nd.2] using nd.1)
    (by simp) (by simp) (by simp) (by rw [longs_cons]; omega) tx ty edge

section
variable [DecidableRel G.Adj] (cubic : ∀ v, G.degree v = 3)
    (hw : Weights w) (ha : Avoids G w)
include cubic hw ha

theorem no_touch (h : Loop P) (mb : B ∈ P) (mc : C ∈ P) (ne : B ≠ C)
    (ix : InsideLeg G w B.y B.z B.r a) (iy : InsideLeg G w C.y C.z C.r b)
    (touch : a = b ∨ G.Adj a b) : False := by
  obtain ⟨L,R,g⟩ := h.pair mb mc ne
  obtain ⟨_,bs,cs,br,cr,dl,dr⟩ := g.unique_marks
  have bound := g.budget
  simp only [turns_cons,turns_append,longs_cons,longs_append] at bound
  exact g.minimal.roads_separate cubic hw ha B.leg C.leg
    (g.runs.1.arrival (B := C)) (g.runs.2.arrival (B := B))
    (by simpa [List.nodup_append',dl] using cs)
    (by simpa [List.nodup_append',dr] using br)
    (by simp; omega) (by omega) ix iy touch

theorem no_leg_mark (h : Loop P) (mb : B ∈ P) (mc : C ∈ P)
    (ix : InsideLeg G w B.y B.z B.r a) (sc : b ∈ C.S.val) (nx : b ≠ C.x) (ny : b ≠ C.y)
    (edge : G.Adj b a) : False := by
  by_cases eq : B = C
  · subst C
    obtain ⟨Q,g,_⟩ := h.focus mb
    have nd := List.nodup_cons.mp g.simple
    have bound := g.budget
    rw [turns_cons,longs_cons] at bound
    exact g.minimal.leg_mark cubic hw ha B.leg g.start.flow (.nil (.inr B.y))
      nd.2 (by simp) nd.1 (by simp) (by simp) (by simp)
      (by rw [longs_cons]; omega) B.turn.src B.turn.dst sc nx ny ix edge
  obtain ⟨L,R,g⟩ := h.pair mb mc eq
  obtain ⟨ne,_,cs,br,cr,dl,dr⟩ := g.unique_marks
  have bound := g.budget
  simp only [turns_cons,turns_append,longs_cons,longs_append] at bound
  exact g.minimal.leg_mark cubic hw ha B.leg g.runs.1.flow
    (.road C.leg (g.runs.2.arrival (B := B))) dl
    (by simpa [List.nodup_append',dr] using br) cs (by simp [cr,ne.symm])
    (by simp) (by simp; omega)
    (by simp only [longs_cons,longs_append]; omega)
    C.turn.src C.turn.dst sc nx ny ix edge

theorem no_sides (h : Loop P) (mb : B ∈ P) (mc : C ∈ P) (ne : B ≠ C)
    (sa : a ∈ B.S.val) (sb : b ∈ C.S.val)
    (ax : a ≠ B.x) (ay : a ≠ B.y) (bx : b ≠ C.x) (by' : b ≠ C.y)
    (side₁ : G.Adj B.x a ∨ G.Adj a B.y) (side₂ : G.Adj C.x b ∨ G.Adj b C.y)
    (edge : G.Adj a b) : False := by
  obtain ⟨L,R,g⟩ := h.pair mb mc ne
  obtain ⟨dif,bs,cs,br,cr,dl,dr⟩ := g.unique_marks
  have bound := g.budget
  simp only [turns_cons,turns_append,longs_cons,longs_append] at bound
  exact g.minimal.sides cubic hw ha dif B.turn.src B.turn.dst C.turn.src C.turn.dst
    sa sb ax ay bx by' side₁ side₂ edge (g.runs.1.road (B := B)) (g.runs.2.road (B := C))
    dl bs cs dr br cr (by simp; omega) (by simp; omega) (by simp; omega)
    (by simp only [longs_cons,longs_append]; omega)

end
end Loop
end Hobbs.Expansion
end FileELocal

-- Hobbs.R2.EWalk
section FileEWalk
/-! The actual simple cycles obtained by choosing arcs independently. -/
open SimpleGraph
namespace Hobbs.Expansion
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V → V → ℕ}
variable {x y z a b : V} {B C : Block G w} {P Q : List (Block G w)}
open scoped Classical

def Inner (p : G.Walk x y) (z : V) := z ∈ p.support ∧ z ≠ x ∧ z ≠ y

omit [Fintype V] in
theorem inner_index {p : G.Walk x y} (h : Inner p z) :
    ∃ i, 0 < i ∧ i < p.length ∧ p.getVert i = z := by
  obtain ⟨i,eq,le⟩ := Walk.mem_support_iff_exists_getVert.mp h.1
  refine ⟨i,?_,?_,eq⟩
  · by_contra! l
    exact h.2.1 (by rw [← eq,show i = 0 by omega,Walk.getVert_zero])
  · exact lt_of_le_of_ne le (fun e => h.2.2 (by rw [← eq,e,Walk.getVert_length]))

theorem trace_prefix {p : G.Walk x y} (hp : p.IsPath)
    (out : ∀ v ∈ p.support, v ≠ x → v ≠ y → v ∉ ports G w)
    {i : ℕ} (l : 0 < i) (u : i < p.length) : Trace G w x (p.getVert i) (i-1) := by
  have miss (j : ℕ) (lo : 0 < j) (hi : j < p.length) : p.getVert j ∉ ports G w := by
    refine out _ (p.getVert_mem_support j) ?_ ?_
    · intro e
      have eq : j = 0 := hp.getVert_injOn hi.le (Nat.zero_le _) (by simpa)
      omega
    · intro e
      have eq : j = p.length := hp.getVert_injOn hi.le (Nat.le_refl p.length) (by simpa)
      omega
  induction i with
  | zero => omega
  | succ i ih =>
    have step := p.adj_getVert_succ (show i < p.length by omega)
    by_cases h : i = 0
    · subst i
      rw [Walk.getVert_zero] at step
      exact ⟨_,step,.nil,le_rfl,by simpa [Outside] using miss 1 l u⟩
    · have t := (ih (by omega) (by omega)).extend step (miss _ l u)
      exact t.mono (by omega)

omit [Fintype V] in
theorem drop_data {p : G.Walk x y} (hp : p.IsPath) :
    p.support.dropLast.Nodup ∧ ∀ z ∈ p.support.dropLast, z ∈ p.support ∧ z ≠ y := by
  have h := hp.support_nodup
  rw [← p.dropLast_support_concat,List.nodup_append'] at h
  refine ⟨h.1,?_⟩
  intro z hz
  exact ⟨by rw [← p.dropLast_support_concat]; exact List.mem_append.mpr (.inl hz),fun eq => h.2.2 hz (by simp [eq])⟩

omit [Fintype V] in
theorem append_drop (p : G.Walk x y) (q : G.Walk y z) :
    (p.append q).support.dropLast = p.support.dropLast ++ q.support.dropLast := by
  rw [Walk.support_append_eq_support_dropLast_append,
    List.dropLast_append_of_ne_nil q.support_ne_nil]

namespace Block
variable (B : Block G w)

theorem distances {i : ℕ} (lo : 0 < i) (hi : i < B.p.length) (eq : B.p.getVert i = z) :
    Trace G w B.y z (i-1) ∧ Trace G w B.z z (B.p.length-i-1) := by
  subst z
  refine ⟨trace_prefix B.simple B.out lo hi,?_⟩
  have h := trace_prefix (w := w) B.simple.reverse
    (fun v hv vz vy => B.out v (by simpa using hv) vy vz)
    (show 0 < B.p.length-i by omega) (by rw [Walk.length_reverse]; omega)
  rw [Walk.getVert_reverse,show B.p.length-(B.p.length-i) = i by omega] at h
  exact h

theorem inside (h : Inner B.p z) : InsideLeg G w B.y B.z B.r z := by
  obtain ⟨i,lo,hi,eq⟩ := inner_index h
  have := B.len
  obtain ⟨a,b⟩ := B.distances lo hi eq
  exact ⟨_,_,a,b,by omega⟩

theorem outside (h : Inner B.p z) : z ∉ ports G w := B.out _ h.1 h.2.1 h.2.2

variable (D : Finset (Block G w))
noncomputable def chosen : G.Walk B.x B.y := if B ∈ D then B.arc.hi else B.arc.lo
noncomputable def walk : G.Walk B.x B.z := (B.chosen D).append B.p

theorem chosen_simple : (B.chosen D).IsPath := by
  unfold chosen
  split
  · exact B.arc.simple_hi
  · exact B.arc.simple_lo

theorem chosen_mark {v : V} (hv : v ∈ (B.chosen D).support) : v ∈ B.S.val := by
  unfold chosen at hv
  split at hv
  · exact B.arc.mark_hi _ hv
  · exact B.arc.mark_lo _ hv

theorem walk_nodup : (B.walk D).support.dropLast.Nodup := by
  rw [walk,append_drop,List.nodup_append']
  obtain ⟨h₁,u⟩ := drop_data (B.chosen_simple D)
  obtain ⟨h₂,v⟩ := drop_data B.simple
  refine ⟨h₁,h₂,?_⟩
  intro x hx hy
  exact B.out x (v x hy).1 (u x hx).2 (v x hy).2
    (port_iff.mpr ⟨B.S,B.chosen_mark D (u x hx).1⟩)

theorem owns {v : V} (hv : v ∈ (B.walk D).support.dropLast) :
    v ∈ (B.chosen D).support ∨ Inner B.p v := by
  rw [walk,append_drop] at hv
  rcases List.mem_append.mp hv with arc|leg
  · exact .inl ((drop_data (B.chosen_simple D)).2 v arc).1
  by_cases eq : v = B.y
  · exact .inl (eq.symm ▸ (B.chosen D).end_mem_support)
  obtain ⟨mem,ne⟩ := (drop_data B.simple).2 v leg
  exact .inr ⟨mem,eq,ne⟩

theorem walk_length : 1 + B.r ≤ (B.walk D).length := by
  have pos : 1 ≤ (B.chosen D).length := by
    by_contra! bad
    have same := (B.chosen D).getVert_of_length_le (i := 0) (by omega)
    exact B.turn.ne (by simpa using same)
  rw [walk,Walk.length_append,B.len]
  omega

end Block

theorem Loop.separate [DecidableRel G.Adj] (cubic : ∀ v, G.degree v = 3)
    (hw : Weights w) (ha : Avoids G w) (h : Loop P) (D : Finset (Block G w))
    (mb : B ∈ P) (mc : C ∈ P) (ne : B ≠ C) :
    List.Disjoint (B.walk D).support.dropLast (C.walk D).support.dropLast := by
  intro v hv hv'
  rcases B.owns D hv with b|b <;> rcases C.owns D hv' with c|c
  · obtain ⟨_,_,g⟩ := h.pair mb mc ne
    exact Set.disjoint_left.mp (Mark.disjoint (fun v => (cubic v).le) hw ha g.unique_marks.1)
      (B.chosen_mark D b) (C.chosen_mark D c)
  · exact C.outside c (port_iff.mpr ⟨_,B.chosen_mark D b⟩)
  · exact B.outside b (port_iff.mpr ⟨_,C.chosen_mark D c⟩)
  · exact h.no_touch cubic hw ha mb mc ne (B.inside b) (C.inside c) (.inl rfl)

noncomputable def expense (P : List (Block G w)) (D : Finset (Block G w)) :=
  (P.map fun B => toll w (B.walk D)).sum
noncomputable def steps (P : List (Block G w)) (D : Finset (Block G w)) :=
  (P.map fun B => (B.walk D).length).sum

@[simp] theorem expense_cons (D : Finset (Block G w)) :
    expense (B::P) D = toll w (B.walk D) + expense P D := by simp [expense]
@[simp] theorem steps_cons (D : Finset (Block G w)) :
    steps (B::P) D = (B.walk D).length + steps P D := by simp [steps]

theorem Run.pack [DecidableRel G.Adj] (cubic : ∀ v, G.degree v = 3)
    (hw : Weights w) (ha : Avoids G w) (h : Loop P) (D : Finset (Block G w))
    (r : Run x y Q) (sub : Q ⊆ P) (nd : (marks Q).Nodup) :
    ∃ p : G.Walk x y, p.support.dropLast.Nodup ∧ p.length = steps Q D ∧ toll w p = expense Q D ∧
      (∀ B ∈ Q, (B.walk D).edges ⊆ p.edges) ∧
      (∀ v ∈ p.support.dropLast, ∃ B ∈ Q, v ∈ (B.walk D).support.dropLast) := by
  induction r with
  | nil => exact ⟨.nil,by simp,rfl,rfl,by simp,by simp⟩
  | @step B y Q tail ih =>
    have mb := sub (show B ∈ B::Q by simp)
    have sub' : Q ⊆ P := fun C hc => sub (by simp [hc])
    obtain ⟨miss,nd'⟩ := List.nodup_cons.mp nd
    obtain ⟨q,hq,len,cost,edges,owns⟩ := ih sub' nd'
    refine ⟨(B.walk D).append q,?_,by rw [Walk.length_append,len,steps_cons],
      by rw [toll_append,cost,expense_cons],?_,?_⟩
    · rw [append_drop,List.nodup_append']
      refine ⟨B.walk_nodup D,hq,?_⟩
      intro v hb hv
      obtain ⟨C,mc,hc⟩ := owns v hv
      have ne : B ≠ C := fun eq => miss (List.mem_map.mpr ⟨C,mc,congrArg Block.S eq.symm⟩)
      exact h.separate cubic hw ha D mb (sub' mc) ne hb hc
    · intro C hc e he
      rw [Walk.edges_append,List.mem_append]
      rcases List.mem_cons.mp hc with rfl|mem
      · exact .inl he
      · exact .inr (edges C mem he)
    · intro v hv
      rw [append_drop,List.mem_append] at hv
      rcases hv with b|v'
      · exact ⟨B,by simp,b⟩
      · obtain ⟨C,mc,hc⟩ := owns v v'
        exact ⟨C,by simp [mc],hc⟩

theorem Loop.three (h : Loop P) (D : Finset (Block G w)) : 3 ≤ steps P D := by
  cases P with
  | nil => exact (h.nonempty rfl).elim
  | cons B P =>
    have one := B.walk_length D
    have lb := B.leg.positive
    rw [steps_cons]
    cases P with
    | nil =>
      have same : B.z = B.x := by
        have q := h.start.flow
        exact (q.empty_in rfl).1
      have two : 2 ≤ B.r := by
        rcases B.leg.path with ⟨_,_,dif⟩|⟨_,_,_,_,p,_,eq,_⟩
        · exact (dif B.S B.turn.dst (same.symm ▸ B.turn.src)).elim
        · omega
      omega
    | cons C Q =>
      rw [steps_cons]
      have := C.walk_length D
      omega

end Hobbs.Expansion
end FileEWalk

-- Hobbs.R2.EReal
section FileEReal
/-! Indexed simple cycles realizing a complete choice of arcs. -/
open SimpleGraph
namespace Hobbs.Expansion
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → V → ℕ}
variable {x y z a b : V} {n : ℕ} {Y : Ring G n}
open scoped Classical

theorem toll_sum (w : V → V → ℕ) (p : G.Walk x y) :
    toll w p = ∑ i : Fin p.length, w (p.getVert i.val) (p.getVert (i.val+1)) := by
  induction p with
  | nil => rw [toll,Walk.length_nil,Fin.sum_univ_zero]
  | @cons x y z f p ih =>
    rw [toll,ih,Walk.length_cons,Fin.sum_univ_succ]
    simp

theorem ofWalk_step {p : G.Walk x x} (hp : p.IsCycle) (i : Fin p.length) :
    (Ring.ofWalk hp).v (nxt i) = p.getVert (i.val+1) := by
  change p.getVert (nxt i).val = _
  rw [val_nxt]
  split
  · rfl
  · rw [Walk.getVert_zero,Walk.getVert_of_length_le _ (by omega)]

theorem ofWalk_mass (w : V → V → ℕ) {p : G.Walk x x} (hp : p.IsCycle) :
    (Ring.ofWalk hp).mass w = toll w p := by
  rw [toll_sum,Ring.mass]
  apply Finset.sum_congr rfl
  intro i _
  rw [ofWalk_step]
  rfl

def Along (Y : Ring G n) (a b : V) := ∃ i, s(Y.v i,Y.v (nxt i)) = s(a,b)
theorem Along.symm (h : Along Y a b) : Along Y b a := by
  obtain ⟨i,e⟩ := h
  exact ⟨i,e.trans (Sym2.eq_swap ..)⟩

theorem Along.vertex (h : Along Y a b) : a ∈ Y.vertices := by
  obtain ⟨i,e⟩ := h
  rcases Sym2.eq_iff.mp e with l|l
  · exact ⟨_,l.1⟩
  · exact ⟨_,l.2⟩

theorem Along.no_chord {i j : Fin n}
    (h : Along Y (Y.v i) (Y.v j)) (ch : Y.Chord w i j) : False := by
  obtain ⟨r,e⟩ := h
  rcases Sym2.eq_iff.mp e with ⟨a,b⟩|⟨a,b⟩
  · exact ch.2.1 ((Y.inj b).symm.trans (congrArg nxt (Y.inj a)))
  · exact ch.2.2.1 ((Y.inj a).symm.trans (by rw [← Y.inj b,prv_nxt]))

variable [Fintype V] {B : Block G w} {P : List (Block G w)} {D : Finset (Block G w)}
structure Model (P : List (Block G w)) (D : Finset (Block G w)) (Y : Ring G n) : Prop where
  size : n = steps P D
  mass : Y.mass w = expense P D
  owner : ∀ i, ∃ B ∈ P, Y.v i ∈ (B.chosen D).support ∨ Inner B.p (Y.v i)
  used : ∀ B ∈ P, ∀ {a b}, s(a,b) ∈ (B.walk D).edges → Along Y a b

theorem Loop.model [DecidableRel G.Adj] (cubic : ∀ v, G.degree v = 3)
    (hw : Weights w) (ha : Avoids G w) (h : Loop P) (D : Finset (Block G w)) :
    ∃ n, ∃ Y : Ring G n, Model P D Y := by
  obtain ⟨x,r⟩ := h.travel
  obtain ⟨p,nd,len,cost,edges,owns⟩ := r.pack cubic hw ha h D (by simp) h.simple
  have hp : p.IsCycle := by
    have lo := h.three D
    refine Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨Walk.IsPath.mk' ?_,by omega⟩
    rw [p.support_tail_of_not_nil (fun hk => by have := hk.length_eq_zero; omega)]
    exact p.tail_support_perm_dropLast_support.nodup_iff.mpr nd
  refine ⟨_,Ring.ofWalk hp,len,(ofWalk_mass w hp).trans cost,?_,?_⟩
  · intro i
    have mem : p.getVert i.val ∈ p.support.dropLast := by
      have small : i.val < p.support.dropLast.length := by simp [Walk.length_support]
      rw [p.getVert_eq_support_getElem i.isLt.le]
      simpa using List.getElem_mem small
    obtain ⟨B,mb,v⟩ := owns _ mem
    exact ⟨B,mb,B.owns D v⟩
  · intro B mb a b he
    obtain ⟨i,hi,eq⟩ := (p.mk_mem_edges_iff_exists).mp (edges B mb he)
    refine ⟨⟨i,hi⟩,?_⟩
    rw [ofWalk_step]
    exact eq

theorem Run.last {Q : List (Block G w)} (h : Run x y Q) :
    (Q = [] ∧ x = y) ∨ ∃ B ∈ Q, B.z = y := by
  induction h with
  | nil => exact .inl ⟨rfl,rfl⟩
  | step B _ ih =>
    right
    rcases ih with ⟨_,eq⟩|⟨C,mc,eq⟩
    · exact ⟨B,by simp,eq⟩
    · exact ⟨C,by simp [mc],eq⟩

theorem Loop.predecessor (h : Loop P) (mb : B ∈ P) : ∃ C ∈ P, C.z = B.x := by
  obtain ⟨Q,g,perm⟩ := h.focus mb
  rcases g.start.last with ⟨_,eq⟩ | ⟨C,mc,eq⟩
  · exact ⟨B,mb,eq⟩
  · exact ⟨C,perm.mem_iff.mpr (by simp [mc]),eq⟩

theorem Road.neighbor {r : ℕ} (hw : Weights w) (ha : Avoids G w)
    (leg : Road G w x y r) {S : Mark G w} (sx : x ∈ S.val)
    (p : G.Walk x y) (len : p.length = r) (hp : p.IsPath)
    (out : ∀ v ∈ p.support, v ≠ x → v ≠ y → v ∉ ports G w) :
    ∃ v, G.Adj x v ∧ v ∉ S.val ∧ s(x,v) ∈ p.edges := by
  have := leg.positive
  refine ⟨p.getVert 1,by simpa using p.adj_getVert_succ (show 0 < p.length by omega),?_,
    p.mk_mem_edges_iff_exists.mpr ⟨0,by omega,by simp⟩⟩
  by_cases one : r = 1
  · rw [← one,← len,Walk.getVert_length]
    exact leg.different hw ha (by omega) S sx
  · have t := trace_prefix hp out (i := 1) (by decide) (by omega)
    exact fun mem => t.out (port_iff.mpr ⟨S,mem⟩)

namespace Model

theorem exterior (model : Model P D Y) (mb : B ∈ P) (he : s(a,b) ∈ B.p.edges) :
    Along Y a b := by
  apply model.used B mb
  rw [Block.walk,Walk.edges_append,List.mem_append]
  exact .inr he

theorem arc (model : Model P D Y) (mb : B ∈ P)
    (he : s(a,b) ∈ (B.chosen D).edges) : Along Y a b := by
  apply model.used B mb
  rw [Block.walk,Walk.edges_append,List.mem_append]
  exact .inl he

theorem exit (hw : Weights w) (ha : Avoids G w) (model : Model P D Y) (mb : B ∈ P) :
    ∃ v, G.Adj B.y v ∧ v ∉ B.S.val ∧ Along Y B.y v := by
  obtain ⟨v,edge,off,he⟩ := B.leg.neighbor hw ha B.turn.dst B.p B.len B.simple B.out
  exact ⟨v,edge,off,model.exterior mb he⟩

theorem entry (hw : Weights w) (ha : Avoids G w) (h : Loop P)
    (model : Model P D Y) (mb : B ∈ P) :
    ∃ v, G.Adj B.x v ∧ v ∉ B.S.val ∧ Along Y B.x v := by
  obtain ⟨C,mc,eq⟩ := h.predecessor mb
  have sx : C.z ∈ B.S.val := eq.symm ▸ B.turn.src
  obtain ⟨v,edge,off,he⟩ := C.leg.symm.neighbor hw ha sx C.p.reverse (by simp [C.len])
    C.simple.reverse (fun v hv vz vy => C.out v (by simpa using hv) vy vz)
  rw [← eq]
  exact ⟨v,edge,off,model.exterior mc (by simpa using he)⟩

theorem large [DecidableRel G.Adj] (cubic : ∀ v, G.degree v = 3)
    (hw : Weights w) (ha : Avoids G w) (h : Loop P) (model : Model P D Y) :
    17 ≤ Y.mass w := by
  obtain ⟨B,mb⟩ := List.exists_mem_of_ne_nil _ h.nonempty
  obtain ⟨v,_,off,on⟩ := model.exit hw ha mb
  by_contra! small
  have sm : Y.mass w ≤ 16 := by omega
  have eq : Mark.ofRing sm = B.S := by
    by_contra ne
    exact Set.disjoint_left.mp (Mark.disjoint (fun v => (cubic v).le) hw ha ne)
      on.vertex B.turn.dst
  exact off (show v ∈ B.S.val from eq ▸ (show v ∈ (Mark.ofRing sm).val from on.symm.vertex))
end Model
end Hobbs.Expansion
end FileEReal

-- Hobbs.R2.EChord
section FileEChord
/-! A vertex cover of all unit chords on the all-long cycle. -/
open SimpleGraph HobbsExact.Marked
namespace Hobbs.Expansion
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V → V → ℕ}
variable {x y z a b u v : V} {n : ℕ} {Y : Ring G n}
variable {B C : Block G w} {P : List (Block G w)} {D : Finset (Block G w)}
open scoped Classical

namespace Block
variable (B : Block G w)

def EndPort (v : V) := v = B.x ∨ v = B.y

noncomputable def charge :=
  ((Finset.range (B.arc.hi.length-3)).image (fun i => B.arc.hi.getVert (i+2))) ∪
    (if toll w B.arc.lo = 1 then {B.x} else ∅)

theorem charge_count (hw : Weights w) : B.charge.card ≤ B.num.cap := by
  unfold charge
  apply le_trans (Finset.card_union_le ..)
  have le := Finset.card_image_le (s := Finset.range (B.arc.hi.length-3))
    (f := fun i => B.arc.hi.getVert (i+2))
  rw [Finset.card_range] at le
  have big := (B.valid hw).2.2.2.2.1
  change 3 ≤ B.arc.hi.length at big
  simp only [Turn.cap,num]
  by_cases h : toll w B.arc.lo = 1
  · simp only [h,if_true,Finset.card_singleton]
    exact (Nat.add_le_add_right le 1).trans (by omega)
  · simp only [if_neg h,Finset.card_empty,Nat.add_zero]
    exact le.trans (Nat.sub_le_sub_right (Nat.le_add_right ..) 3)

theorem uncharged (iv : Inner B.arc.hi v) (free : v ∉ B.charge) :
    G.Adj B.x v ∨ G.Adj v B.y := by
  obtain ⟨i,lo,hi,eq⟩ := inner_index iv
  by_cases first : i = 1
  · subst i
    exact .inl (by simpa [eq] using B.arc.hi.adj_getVert_succ (show 0 < B.arc.hi.length by omega))
  by_cases last : i+1 = B.arc.hi.length
  · exact .inr (by simpa [eq,last] using B.arc.hi.adj_getVert_succ hi)
  exact (free (Finset.mem_union.mpr (.inl (Finset.mem_image.mpr
    ⟨i-2,Finset.mem_range.mpr (by omega),by rw [show i-2+2 = i by omega,eq]⟩)))).elim

theorem charge_end (ea : B.EndPort a) (eb : B.EndPort b)
    (adj : G.Adj a b) (unit : w a b = 1) (hw : Weights w) :
    a ∈ B.charge ∨ b ∈ B.charge := by
  have hit (xy : G.Adj B.x B.y) (one : w B.x B.y = 1) : B.x ∈ B.charge := by
    simp [charge,B.arc.single xy one]
  rcases ea with rfl|rfl <;> rcases eb with rfl|rfl
  · exact (adj.ne rfl).elim
  · exact .inl (hit adj unit)
  · exact .inr (hit adj.symm (by rwa [hw.symm]))
  · exact (adj.ne rfl).elim
end Block

omit [Fintype V] in
theorem at_most_two (hw : Weights w) (ha : Avoids G w) {S : Mark G w}
    (sa : a ∈ S.val) (sb : b ∈ S.val) (su : u ∈ S.val) (sv : v ∈ S.val)
    (ab : G.Adj a b) (au : G.Adj a u) (av : G.Adj a v) (ne : u ≠ v) :
    b = u ∨ b = v := by
  obtain ⟨n,Y,sm,eq⟩ := S.property
  rw [← eq] at sa sb su sv
  obtain ⟨i,rfl⟩ := sa
  obtain ⟨j,rfl⟩ := sb
  obtain ⟨k,rfl⟩ := su
  obtain ⟨l,rfl⟩ := sv
  have h := Ring.induced_marked hw ha sm ab
  have g := Ring.induced_marked hw ha sm au
  have f := Ring.induced_marked hw ha sm av
  rcases h with rfl|rfl <;> rcases g with rfl|rfl <;> rcases f with rfl|rfl <;> simp_all

namespace Model
theorem between_road (h : Loop P) (model : Model P D Y) (mb : B ∈ P)
    (ia : Inner B.p a) (ib : Inner B.p b) (adj : G.Adj a b) :
    Along Y a b := by
  obtain ⟨i,li,hi,eqi⟩ := inner_index ia
  obtain ⟨j,lj,hj,eqj⟩ := inner_index ib
  obtain ⟨first,last⟩ := B.distances li hi eqi
  obtain ⟨first',last'⟩ := B.distances lj hj eqj
  have lb := h.local_distance mb first last' adj
  have ub := h.local_distance mb first' last adj.symm
  have len := B.len
  have ne : i ≠ j := fun eq => adj.ne (eqi.symm.trans ((congrArg B.p.getVert eq).trans eqj))
  refine model.exterior mb (B.p.mk_mem_edges_iff_exists.mpr ?_)
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact ⟨i,hi,by rw [show i+1 = j by omega,eqi,eqj]⟩
  · exact ⟨j,hj,by rw [show j+1 = i by omega,eqi,eqj,Sym2.eq_swap]⟩

theorem on_arc (hw : Weights w) (ha : Avoids G w) (model : Model P D Y)
    (mb : B ∈ P) (ia : Inner (B.chosen D) a) (sb : b ∈ B.S.val) (ab : G.Adj a b) :
    Along Y a b := by
  let p := B.chosen D
  have hp := B.chosen_simple D
  obtain ⟨i,li,hi,eq⟩ := inner_index ia
  have prev : G.Adj a (p.getVert (i-1)) := by
    have adj := p.adj_getVert_succ (show i-1 < p.length from lt_of_le_of_lt (Nat.sub_le i 1) hi)
    rw [show i-1+1 = i by omega,eq] at adj
    exact adj.symm
  have next : G.Adj a (p.getVert (i+1)) := by
    rw [← eq]
    exact p.adj_getVert_succ hi
  have ne : p.getVert (i-1) ≠ p.getVert (i+1) := by
    intro equal
    have h : i-1 = i+1 := hp.getVert_injOn (Nat.le_trans (Nat.sub_le i 1) hi.le) hi equal
    omega
  have choice := at_most_two hw ha (B.chosen_mark D ia.1) sb
    (B.chosen_mark D (p.getVert_mem_support _)) (B.chosen_mark D (p.getVert_mem_support _))
    ab prev next ne
  refine model.arc mb (p.mk_mem_edges_iff_exists.mpr ?_)
  rcases choice with l|r
  · exact ⟨i-1,lt_of_le_of_lt (Nat.sub_le i 1) hi,by rw [show i-1+1 = i by omega,eq,l,Sym2.eq_swap]⟩
  · exact ⟨i,hi,by rw [eq,r]⟩

section
variable [DecidableRel G.Adj] (cubic : ∀ v, G.degree v = 3)
    (hw : Weights w) (ha : Avoids G w)
include cubic hw ha

theorem from_end (h : Loop P) (model : Model P D Y)
    (mb : B ∈ P) (ea : B.EndPort a) (out : b ∉ B.S.val) (ab : G.Adj a b) :
    Along Y a b := by
  have nb : ∃ v, G.Adj a v ∧ v ∉ B.S.val ∧ Along Y a v := by
    rcases ea with rfl|rfl
    · exact model.entry hw ha h mb
    · exact model.exit hw ha mb
  have sa : a ∈ B.S.val := ea.elim (fun eq => eq.symm ▸ B.turn.src)
    (fun eq => eq.symm ▸ B.turn.dst)
  obtain ⟨v,av,off,along⟩ := nb
  exact (outside_unique cubic sa av ab off out) ▸ along

theorem mixed (h : Loop P) (model : Model P D Y)
    (mb : B ∈ P) (mc : C ∈ P)
    (aa : a ∈ (B.chosen D).support) (ib : Inner C.p b)
    (ab : G.Adj a b) : Along Y a b := by
  by_cases ea : B.EndPort a
  · exact model.from_end cubic hw ha h mb ea
      (fun sb => C.outside ib (port_iff.mpr ⟨_,sb⟩)) ab
  exact (h.no_leg_mark cubic hw ha mc mb (C.inside ib) (B.chosen_mark D aa)
    (fun eq => ea (.inl eq)) (fun eq => ea (.inr eq)) ab).elim

theorem both_marks (h : Loop P) (model : Model P D Y)
    (mb : B ∈ P) (mc : C ∈ P) (db : B ∈ D) (dc : C ∈ D)
    (aa : a ∈ (B.chosen D).support) (bb : b ∈ (C.chosen D).support)
    (ab : G.Adj a b) (unit : w a b = 1)
    (free₁ : a ∉ B.charge) (free₂ : b ∉ C.charge) : Along Y a b := by
  have sa := B.chosen_mark D aa
  have sb := C.chosen_mark D bb
  have inner {B : Block G w} {v : V} (mem : v ∈ (B.chosen D).support)
      (ne : ¬B.EndPort v) : Inner (B.chosen D) v :=
    ⟨mem,fun h => ne (.inl h),fun h => ne (.inr h)⟩
  by_cases eq : B = C
  · subst C
    by_cases ea : B.EndPort a
    · by_cases eb : B.EndPort b
      · exact ((B.charge_end ea eb ab unit hw).elim free₁ free₂).elim
      · exact (model.on_arc hw ha mb (inner bb eb) sa ab.symm).symm
    · exact model.on_arc hw ha mb (inner aa ea) sb ab
  obtain ⟨_,_,g⟩ := h.pair mb mc eq
  have sep := Set.disjoint_left.mp (Mark.disjoint (fun v => (cubic v).le) hw ha g.unique_marks.1)
  by_cases ea : B.EndPort a
  · exact model.from_end cubic hw ha h mb ea (fun t => sep t sb) ab
  by_cases eb : C.EndPort b
  · exact (model.from_end cubic hw ha h mc eb (sep sa) ab.symm).symm
  have ia := inner aa ea
  have ib := inner bb eb
  rw [Block.chosen,if_pos db] at ia
  rw [Block.chosen,if_pos dc] at ib
  exact (h.no_sides cubic hw ha mb mc eq sa sb ia.2.1 ia.2.2 ib.2.1 ib.2.2
    (B.uncharged ia free₁) (C.uncharged ib free₂) ab).elim

end
end Model

noncomputable def charges (P : List (Block G w)) := P.toFinset.biUnion Block.charge

theorem charges_count (hw : Weights w) (P : List (Block G w)) :
    (charges P).card ≤ total Turn.cap (P.map Block.num) := by
  induction P with
  | nil => simp [charges,total]
  | cons B P ih =>
    have eq : charges (B::P) = B.charge ∪ charges P := by simp [charges]
    rw [eq,List.map_cons,total_cons]
    exact (Finset.card_union_le ..).trans (Nat.add_le_add (B.charge_count hw) ih)

theorem Model.cover [DecidableRel G.Adj] (cubic : ∀ v, G.degree v = 3)
    (hw : Weights w) (ha : Avoids G w) (h : Loop P)
    (model : Model P P.toFinset Y) (i j : Fin n) (ch : Y.Chord w i j) :
    Y.v i ∈ charges P ∨ Y.v j ∈ charges P := by
  by_contra! no
  obtain ⟨B,mb,aa⟩ := model.owner i
  obtain ⟨C,mc,bb⟩ := model.owner j
  have db := List.mem_toFinset.mpr mb
  have dc := List.mem_toFinset.mpr mc
  have free₁ : Y.v i ∉ B.charge := fun e => no.1 (Finset.mem_biUnion.mpr ⟨B,db,e⟩)
  have free₂ : Y.v j ∉ C.charge := fun e => no.2 (Finset.mem_biUnion.mpr ⟨C,dc,e⟩)
  have ab := ch.2.2.2.1
  refine Along.no_chord ?_ ch
  rcases aa with aa|aa <;> rcases bb with bb|bb
  · exact model.both_marks cubic hw ha h mb mc db dc aa bb ab ch.2.2.2.2 free₁ free₂
  · exact model.mixed cubic hw ha h mb mc aa bb ab
  · exact (model.mixed cubic hw ha h mc mb bb aa ab.symm).symm
  · by_cases eq : B = C
    · subst C
      exact model.between_road h mb aa bb ab
    exact (h.no_touch cubic hw ha mb mc eq (B.inside aa) (C.inside bb) (.inr ab)).elim

#print axioms Model.cover
end Hobbs.Expansion
end FileEChord

-- Hobbs.R2.FChords
section FileFChords
/-! Chord endpoints are pairwise distinct. A vertex cover for the unit
chords thus bounds their number without any hypothesis on the weights. -/
open SimpleGraph
namespace Hobbs.Ring
universe u
variable {V : Type u} {G : SimpleGraph V} {n : ℕ} {i j : Fin n}
variable {Y : Ring G n} {w : V → V → ℕ}

theorem Chord.off_edge (h : Y.Chord w i j) : Y.off.Adj (Y.v i) (Y.v j) := by
  refine ⟨h.2.2.2.1, ?_, ?_⟩
  · intro a e
    rw [Y.inj e]
    exact Y.inj.ne h.2.1.symm
  · intro a e eq
    rw [Y.inj e] at eq
    exact h.2.2.1 (by rw [← Y.inj eq, prv_nxt])

variable [Fintype V] [DecidableRel G.Adj] (Y : Ring G n) (w : V → V → ℕ)
    (sub : ∀ x, G.degree x ≤ 3)
include sub

theorem chords_fst_inj : Set.InjOn Prod.fst (↑(Y.chords w) : Set (Fin n × Fin n)) := by
  rintro ⟨a,b⟩ h ⟨c,d⟩ e (rfl : a = c)
  have x := ((Y.mem_chords w).mp h).off_edge
  have y := ((Y.mem_chords w).mp e).off_edge
  exact Prod.ext rfl (Y.inj (off_unique sub x y))

theorem chords_snd_inj : Set.InjOn Prod.snd (↑(Y.chords w) : Set (Fin n × Fin n)) := by
  rintro ⟨a,b⟩ h ⟨c,d⟩ e (rfl : b = d)
  have x := ((Y.mem_chords w).mp h).off_edge
  have y := ((Y.mem_chords w).mp e).off_edge
  exact Prod.ext (Y.inj (off_unique sub x.symm y.symm)) rfl

theorem chords_separate {a b : Fin n × Fin n}
    (h : a ∈ Y.chords w) (e : b ∈ Y.chords w) : a.1 ≠ b.2 := by
  rcases a with ⟨i,j⟩
  rcases b with ⟨k,l⟩
  rintro (rfl : i = l)
  have x := (Y.mem_chords w).mp h
  have y := (Y.mem_chords w).mp e
  have := Y.inj (off_unique sub x.off_edge y.off_edge.symm)
  exact (lt_asymm x.1 (this.symm ▸ y.1))

theorem twice_chords_le : 2 * (Y.chords w).card ≤ n := by
  have dis : Disjoint ((Y.chords w).image Prod.fst) ((Y.chords w).image Prod.snd) := by
    rw [Finset.disjoint_left]
    intro t h e
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨b,hb,hb'⟩ := Finset.mem_image.mp e
    exact Y.chords_separate w sub ha hb hb'.symm
  have l := Finset.card_le_univ (((Y.chords w).image Prod.fst) ∪ ((Y.chords w).image Prod.snd))
  rw [Finset.card_union_of_disjoint dis, Finset.card_image_of_injOn (Y.chords_fst_inj w sub),
    Finset.card_image_of_injOn (Y.chords_snd_inj w sub), Fintype.card_fin] at l
  omega

theorem chords_le_cover (B : Finset V)
    (hb : ∀ i j, Y.Chord w i j → Y.v i ∈ B ∨ Y.v j ∈ B) :
    (Y.chords w).card ≤ B.card := by
  classical
  let f := fun p : Fin n × Fin n => if Y.v p.1 ∈ B then p.1 else p.2
  refine Finset.card_le_card_of_injOn (Y.v ∘ f) ?_ ?_
  · rintro ⟨a,b⟩ hp
    have h := hb a b ((Y.mem_chords w).mp hp)
    simp only [Function.comp_apply, f, Finset.mem_coe]
    split <;> tauto
  · intro a ha b hb e
    have eq : f a = f b := Y.inj e
    unfold f at eq
    split_ifs at eq
    · exact Y.chords_fst_inj w sub ha hb eq
    · exact (Y.chords_separate w sub ha hb eq).elim
    · exact (Y.chords_separate w sub hb ha eq.symm).elim
    · exact Y.chords_snd_inj w sub ha hb eq

end Hobbs.Ring
end FileFChords

-- Hobbs.R2.EFinish
section FileEFinish
/-! Section E. The all-short and all-long cycles are connected by single
arc replacements. Their bounds rule out the minimal circuit. -/
open SimpleGraph HobbsExact.Marked
namespace Hobbs.Expansion
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V → V → ℕ}
variable {B : Block G w} {P : List (Block G w)} {D : Finset (Block G w)}
open scoped Classical

theorem extremes (hw : Weights w) (all : ∀ B ∈ P, B ∈ D) :
    expense P ∅ = total Turn.short (P.map Block.num) ∧
    expense P D = total Turn.long (P.map Block.num) ∧
    steps P D = total Turn.edges (P.map Block.num) := by
  induction P with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons B P ih =>
    obtain ⟨x,y,z⟩ := ih (fun C m => all C (by simp [m]))
    have mb := all B (by simp)
    obtain ⟨u,v,l⟩ := B.numeric hw
    simp only [List.map_cons,expense_cons,steps_cons,x,y,z,total_cons,u,v,l]
    simp [Block.walk,Block.chosen,mb,toll_append,B.len]

theorem expense_off (miss : B ∉ P) (D : Finset (Block G w)) :
    expense P (insert B D) = expense P D := by
  unfold expense
  apply congrArg List.sum
  apply List.map_congr_left
  intro C mc
  have ne : C ≠ B := fun eq => miss (eq ▸ mc)
  simp [Block.walk,Block.chosen,ne]

theorem flip_cost (B : Block G w) (D : Finset (Block G w)) (nd : (marks P).Nodup) :
    expense P (insert B D) ≤ expense P D + 8 := by
  induction P with
  | nil => exact Nat.zero_le _
  | cons C P ih =>
    obtain ⟨miss,tail⟩ := List.nodup_cons.mp nd
    rw [expense_cons,expense_cons]
    by_cases eq : C = B
    · subst C
      have out : B ∉ P := fun m => miss (List.mem_map.mpr ⟨B,m,rfl⟩)
      rw [expense_off out]
      have := B.arc.range_lo
      have := B.arc.range_mass
      simp only [Block.walk,Block.chosen,toll_append,Finset.mem_insert_self,if_true]
      split <;> omega
    · have same : C.walk (insert B D) = C.walk D := by simp [Block.walk,Block.chosen,eq]
      rw [same]
      have := ih tail
      omega

theorem use_flip {a b c : ℕ} (first : Flips a b) (last : Flips b c) : Flips a c := by
  induction first with
  | done => exact last
  | step h u v j e _ ih => exact .step h u v j e (ih last)

section
variable [DecidableRel G.Adj] (cubic : ∀ v, G.degree v = 3)
    (hw : Weights w) (ha : Avoids G w)
include cubic hw ha

theorem Loop.avoids (h : Loop P) (D : Finset (Block G w)) (j : ℕ) (hj : 2 ≤ j) :
    expense P D ≠ 2^j := by
  obtain ⟨_,Y,m⟩ := h.model cubic hw ha D
  intro eq
  have same := m.mass.trans eq
  have := ha Y j hj same.le
  omega

theorem Loop.flips (h : Loop P) (D : Finset (Block G w)) :
    Flips (expense P ∅) (expense P D) := by
  induction D using Finset.induction_on with
  | empty => exact .done _
  | @insert B D _ ih =>
    obtain ⟨n,Y,m⟩ := h.model cubic hw ha D
    apply use_flip ih
    refine Flips.step (h := n) (q := (Y.chords w).card) ?_
      (Y.twice_chords_le w (fun v => (cubic v).le)) ?_ (flip_cost B D h.simple)
      (h.avoids cubic hw ha _) (.done _)
    · rw [← m.mass]; exact (Y.mass_bounds w hw).2
    · rw [← m.mass]
      intro j hj le
      have := ha Y j hj le
      omega

theorem Loop.impossible (h : Loop P) : False := by
  obtain ⟨B,Q,g,tail⟩ := h.first
  let R := B::Q
  let A := R.toFinset
  have bound := g.budget
  rw [turns_cons,longs_cons] at bound
  have first := B.first cubic hw (by omega)
  have regular := g.start.ordinary (B := B) cubic hw tail
  obtain ⟨lo,hi,len⟩ := extremes hw (P := R) (D := A) (fun _ m => List.mem_toFinset.mpr m)
  obtain ⟨_,Y,my⟩ := g.model cubic hw ha ∅
  obtain ⟨n,Z,mz⟩ := g.model cubic hw ha A
  have large := my.large cubic hw ha g
  have cap := Z.chords_le_cover w (fun v => (cubic v).le) (charges R)
    (mz.cover cubic hw ha g)
  have flip := g.flips cubic hw ha A
  have avoid := g.avoids cubic hw ha ∅
  rw [my.mass,lo] at large
  rw [lo,hi] at flip
  rw [lo] at avoid
  refine no_chain (q := (Z.chords w).card) first regular large flip
    (cap.trans (charges_count hw R)) ?_ avoid
  change Gap (total Turn.long (R.map Block.num)) (total Turn.edges (R.map Block.num)) _
  rw [← hi,← len,← mz.mass,← mz.size]
  intro j hj le
  have := ha Z j hj le
  omega

/-- Existence of the designated ports, including all geometric conditions. -/
theorem scheme : ∃ B W, Scheme G w B W := by
  rcases scheme_or_minimal cubic hw ha with ok | ⟨_,_,_,min⟩
  · exact ok
  obtain ⟨_,loop⟩ := min.real cubic hw ha
  exact (loop.impossible cubic hw ha).elim

/-- The estimate needed in the global count. -/
theorem few_marks : FewMarks G w := by
  obtain ⟨_,_,ok⟩ := scheme cubic hw ha
  exact ok.few cubic hw ha

/-- The full section E estimate: every pentagonal mark costs twelve
vertices, and every hexagonal mark costs fourteen. -/
theorem weighted_few_marks :
    12 * (Finset.univ.filter (fun S : Mark G w => Nat.card S.val = 5)).card +
    14 * (Finset.univ.filter (fun S : Mark G w => Nat.card S.val = 6)).card ≤
      Fintype.card V := by
  obtain ⟨B,W,ok⟩ := scheme cubic hw ha
  have each (S : Mark G w) :
      (if Nat.card S.val = 5 then 12 else 0) + (if Nat.card S.val = 6 then 14 else 0) +
      10*(B ∩ S.val.toFinset).card + 4*(W ∩ S.val.toFinset).card ≤
      8 * ((ports G w) ∩ S.val.toFinset).card := by
    have small : W ∩ S.val.toFinset ⊆ B ∩ S.val.toFinset :=
      Finset.inter_subset_inter ok.part (Finset.Subset.refl _)
    have sub : S.val.toFinset ⊆ ports G w :=
      fun _ m => port_iff.mpr ⟨S,Set.mem_toFinset.mp m⟩
    rw [Finset.inter_eq_right.mpr sub,Set.toFinset_card,← Nat.card_eq_fintype_card]
    have shape := Mark.card hw ha S
    have bound := HobbsExact.Ports.tree_budget shape (ok.spread S)
      (Finset.card_le_card small) (ok.triple S)
    split_ifs at * <;> omega
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun S _ => each S)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_filter,Finset.sum_const,
    smul_eq_mul] at sum
  rw [parts cubic hw ha ok.marked,parts cubic hw ha (ok.part.trans ok.marked),
    parts cubic hw ha (Finset.Subset.refl _)] at sum
  have := ok.global_count cubic hw ha
  omega

end

#print axioms scheme
#print axioms few_marks
#print axioms weighted_few_marks
end Hobbs.Expansion
end FileEFinish

-- Hobbs.R2.FLine
section FileFLine
/-! The complementary path of a short excursion follows one of the two
oriented arcs. This also fixes its exact vertex set and edge count. -/
open SimpleGraph
namespace Hobbs.Forks
universe u
variable {V : Type u} {G H : SimpleGraph V} {w : V → V → ℕ}
variable {n m : ℕ} {a b : Fin n} {i j : Fin m} {S : Ring G n} {Y : Ring G m}

def Directed (S : Ring G n) (P : Chain G m) :=
  ∀ s : Fin m, ∃ t, P.v s.castSucc = S.v t ∧ P.v s.succ = S.v (nxt t)

theorem either_way (hw : Weights w) (ha : Avoids G w) (sm : S.mass w ≤ 16)
    (P : Chain G m) (onS : ∀ t, P.v t ∈ S.vertices) :
    Directed S P ∨ Directed S P.rev := by
  have both : Directed S P ∨
      (∀ s : Fin m, ∃ t, P.v s.succ = S.v t ∧ P.v s.castSucc = S.v (nxt t)) := by
    induction m with
    | zero => exact .inl (fun i => Fin.elim0 i)
    | succ m ih =>
      obtain ⟨x,hx⟩ := onS 0
      obtain ⟨y,hy⟩ := onS (Fin.succ 0)
      have e : G.Adj (S.v x) (S.v y) := by rw [hx,hy]; exact P.adj 0
      rcases Ring.induced_marked hw ha sm e with rfl|rfl
      · refine .inl ?_
        refine fun s => Fin.cases ⟨x,hx.symm,hy.symm⟩ (fun i => ?_) s
        rcases ih P.tail (fun j => onS j.succ) with d|r
        · exact d i
        have nz := i.pos
        obtain ⟨z,u,v⟩ := r ⟨0,nz⟩
        have eq : nxt x = nxt z := S.inj (hy.trans v)
        have xz := congrArg prv eq
        simp only [prv_nxt] at xz
        subst z
        have bad : P.v (Fin.succ (Fin.succ (⟨0,nz⟩ : Fin m))) = P.v 0 := u.trans hx
        have := congrArg Fin.val (P.inj bad)
        simp at this
      · refine .inr ?_
        refine fun s => Fin.cases ⟨prv x,hy.symm,by rw [nxt_prv]; exact hx.symm⟩
          (fun i => ?_) s
        rcases ih P.tail (fun j => onS j.succ) with d|r
        · have nz := i.pos
          obtain ⟨z,u,v⟩ := d ⟨0,nz⟩
          have eq : prv x = z := S.inj (hy.trans u)
          subst z
          rw [nxt_prv] at v
          have bad : P.v (Fin.succ (Fin.succ (⟨0,nz⟩ : Fin m))) = P.v 0 := v.trans hx
          have := congrArg Fin.val (P.inj bad)
          simp at this
        · exact r i
  rcases both with h|h
  · exact .inl h
  · refine .inr (fun i => ?_)
    simpa [Chain.rev, Fin.rev_castSucc, Fin.rev_succ] using h i.rev

theorem directed_pos {P : Chain G m} (d : Directed S P) (x : P.start = S.v a)
    (j : Fin (m+1)) : ∃ t, P.v j = S.v t ∧ gap a t = j.val := by
  have bound : m < n := by
    have cover (i : Fin (m+1)) : P.v i ∈ S.vertices := by
      refine Fin.cases ⟨a,x.symm⟩ (fun s => ?_) i
      obtain ⟨t,_,e⟩ := d s
      exact ⟨_,e.symm⟩
    choose f hf using cover
    have inj : Function.Injective f := fun i j eq => P.inj
      ((hf i).symm.trans ((congrArg S.v eq).trans (hf j)))
    simpa using Fintype.card_le_of_injective f inj
  induction j using Fin.induction with
  | zero => exact ⟨a,x,gap_self _⟩
  | succ j ih =>
    obtain ⟨t,h,r⟩ := ih
    obtain ⟨u,e,l⟩ := d j
    have := S.inj (h.symm.trans e)
    subst u
    rw [Fin.val_castSucc] at r
    exact ⟨_,l,by rw [gap_nxt (by omega),r, Fin.val_succ]⟩

theorem directed_arc {P : Chain G m} (d : Directed S P) (x : P.start = S.v a)
    (y : P.finish = S.v b) : ∀ (R : {l : ℕ} → Chain G l → Prop),
    R P → R (S.path a b) := by
  obtain ⟨t,e,u⟩ := directed_pos d x (Fin.last m)
  have : t = b := S.inj (e.symm.trans y)
  subst t
  rw [Fin.val_last] at u
  subst m
  have h : P.v = (S.path a b).v := by
    funext i
    obtain ⟨t,hi,f⟩ := directed_pos d x i
    have eq : t = seg a b i := gap_injective a (by rw [f,gap_seg])
    rw [hi,eq]
    rfl
  have eq : P = S.path a b := by
    cases P
    cases e : S.path a b
    rw [e] at h
    simp only [Chain.mk.injEq]
    exact h
  intro R h
  rwa [← eq]

end Hobbs.Forks
end FileFLine

-- Hobbs.R2.FCat
section FileFCat
/-! Concatenation of simple paths with a single common endpoint. -/
open SimpleGraph
namespace Hobbs.Chain
universe u
variable {V : Type u} {G : SimpleGraph V} {n m : ℕ} {x : V}

def prepend (A : Chain G n) (h : ∀ i, x ≠ A.v i) (e : G.Adj x A.start) :
    Chain G (n+1) where
  v := Fin.cons (α := fun _ => V) x A.v
  inj := by
    intro i j
    refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j <;>
      simp [h, Ne.symm (h _), A.inj.eq_iff]
  adj i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [start] using e
    · change G.Adj (Fin.cons (α := fun _ => V) x A.v j.castSucc.succ) (Fin.cons (α := fun _ => V) x A.v j.succ.succ)
      simpa using A.adj j

theorem splice (A : Chain G n) (B : Chain G m) (w : V → V → ℕ)
    (matchAt : A.finish = B.start)
    (sep : ∀ i j, A.v i = B.v j → A.v i = A.finish) :
    ∃ k, ∃ U : Chain G k, k = n+m ∧ U.start = A.start ∧ U.finish = B.finish ∧
      U.cost w = A.cost w + B.cost w ∧
      ∀ i, (∃ a, U.v i = A.v a) ∨ (∃ b, U.v i = B.v b) := by
  induction n with
  | zero =>
    refine ⟨_,B,by omega,matchAt.symm,rfl,by simp [cost],fun i => .inr ⟨i,rfl⟩⟩
  | succ n ih =>
    obtain ⟨k,U,len,u,v,t,mem⟩ := ih A.tail matchAt (fun i j eq => sep i.succ j eq)
    have dis (i) : A.start ≠ U.v i := by
      intro eq
      rcases mem i with ⟨a,ha⟩ | ⟨b,hb⟩
      · have ee : (0 : Fin (n+1+1)) = a.succ := A.inj (eq.trans ha)
        simpa using congrArg Fin.val ee
      · have ee : (0 : Fin (n+1+1)) = Fin.last _ := A.inj (sep 0 b (eq.trans hb))
        simpa using congrArg Fin.val ee
    have edge : G.Adj A.start U.start := by rw [u]; exact A.adj 0
    let P := U.prepend dis edge
    have tail : P.tail = U := by
      cases U
      simp [P,prepend,tail]
    have start : P.start = A.start := by simp [P,prepend,start]
    refine ⟨_,P,by omega,start,?_,?_,?_⟩
    · rw [← v,← tail]
      rfl
    · rw [cost_tail P, start, tail, u, t, cost_tail A, Nat.add_assoc]
    · intro i
      refine Fin.cases (.inl ⟨0,start⟩) (fun j => ?_) i
      have hj : P.v j.succ = U.v j := congrArg (fun T => T.v j) tail
      rw [hj]
      rcases mem j with ⟨a,ha⟩ | h
      · exact .inl ⟨a.succ,ha⟩
      · exact .inr h

end Hobbs.Chain
end FileFCat

-- Hobbs.R2.Forks
section FileForks
/-! Two paths determining different short excursions at a marked cycle
    cannot use a common port or meet away from it. -/
open SimpleGraph
namespace Hobbs.Forks
open scoped Classical
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → V → ℕ}
variable {n : ℕ} {i j k l : Fin n} {x y z : V} {S : Ring G n}

/-- The last common point seen while walking backwards from x.
The two initial pieces form a simple path. -/
theorem fork (P : G.Walk x z) (Q : G.Walk y z) (hp : P.IsPath) (hq : Q.IsPath) :
    ∃ t, ∃ (A : G.Walk x t) (B : G.Walk y t) (U T : G.Walk t z),
      P = A.append U ∧ Q = B.append T ∧ (A.append B.reverse).IsPath := by
  induction P with
  | nil => exact ⟨_,.nil,Q,.nil,.nil,rfl,by simp,by simpa using hq.reverse⟩
  | @cons x a z e P ih =>
    by_cases h : x ∈ Q.support
    · obtain ⟨B,T,eq⟩ := Q.mem_support_iff_exists_append.mp h
      subst Q
      exact ⟨x,.nil,B,.cons e P,T,rfl,rfl,by simpa using hq.of_append_left.reverse⟩
    obtain ⟨t,A,B,U,T,aa,bb,simple⟩ := ih Q (Walk.cons_isPath_iff .. |>.mp hp).1 hq
    subst P Q
    refine ⟨t,.cons e A,B,U,T,rfl,rfl,(Walk.cons_isPath_iff ..).mpr ⟨simple,?_⟩⟩
    intro hx
    rcases (Walk.mem_support_append_iff ..).mp hx with l | r
    · exact (Walk.cons_isPath_iff .. |>.mp hp).2 ((Walk.mem_support_append_iff ..).mpr (.inl l))
    · exact h ((Walk.mem_support_append_iff ..).mpr (.inl (by simpa using r)))

/-- Two different length-seven geodesics cannot form a tripod all of
whose endpoint paths with at most fourteen edges have length seven. -/
theorem no_odd_tripod (P : G.Walk x z) (Q : G.Walk y z) (hp : P.IsPath) (hq : Q.IsPath)
    (lp : P.length = 7) (lq : Q.length = 7)
    (xz : ∀ L : G.Walk x z, 7 ≤ L.length)
    (yz : ∀ L : G.Walk y z, 7 ≤ L.length)
    (xy : ∀ L : G.Walk x y, L.IsPath → L.length ≤ 14 → L.length = 7) : False := by
  obtain ⟨t,A,B,U,T,a,b,simple⟩ := fork P Q hp hq
  have a' := xz (A.append T)
  have b' := yz (B.append U)
  rw [a,Walk.length_append] at lp
  rw [b,Walk.length_append] at lq
  rw [Walk.length_append] at a' b'
  have c := xy _ simple (by rw [Walk.length_append,Walk.length_reverse]; omega)
  rw [Walk.length_append,Walk.length_reverse] at c
  omega

/-- Existence of a route of weight at most 28. A marked rim will force
its shortest route to have weight at most 15. -/
def Linked (S : Ring G n) (w : V → V → ℕ) (i j : Fin n) : Prop :=
  i ≠ j ∧ ∃ P : S.off.Walk (S.v i) (S.v j), route w P ≤ 28

theorem Linked.rev (h : Linked S w i j) (hw : Weights w) : Linked S w j i := by
  obtain ⟨ne,P,le⟩ := h
  exact ⟨ne.symm,P.reverse,by rw [route_reverse hw]; exact le⟩

section
variable [Fintype V] [DecidableRel G.Adj] (sub : ∀ v, G.degree v ≤ 3)
    (hw : Weights w) (ha : Avoids G w) (small : S.mass w ≤ 16)
include sub hw ha small

theorem exterior (ne : i ≠ j) (P : S.off.Walk (S.v i) (S.v j)) (hp : P.IsPath) :
    S.Excursion i j (Chain.ofPath S.off_le P hp) := by
  have sto : P.getVert 0 = S.v i := by simp
  have en : P.getVert P.length = S.v j := by simp
  refine ⟨ne,?_,sto,en,fun s => Ring.off_away sub (Chain.ofPath le_rfl P hp) s⟩
  have pos : 0 < P.length := by
    by_contra! h
    rw [show P.length = 0 by omega,sto] at en
    exact ne (S.inj en)
  by_contra! lo
  have e := P.adj_getVert_succ pos
  rw [show P.length = 1 by omega] at en
  rw [sto,show 0+1=1 by rfl,en] at e
  rcases Ring.induced_marked hw ha small e.1 with h|h
  · exact (Ring.off_not_sides e).2 (congrArg S.v h.symm)
  · exact (Ring.off_not_sides e).1 (congrArg S.v h.symm)

theorem outside_table (ne : i ≠ j) (P : S.off.Walk (S.v i) (S.v j)) (hp : P.IsPath)
    (le : route w P ≤ 28) :
    let d := min (S.arc w i j) (S.arc w j i)
    3 ≤ d ∧ d ≤ 4 ∧ 13 ≤ route w P ∧ route w P ≤ 15 ∧
    (d = 3 → route w P = 14) ∧
    route w P + S.arc w i j + P.length + gap i j ≤ 31 ∧
    route w P + S.arc w j i + P.length + gap j i ≤ 31 := by
  have out := exterior sub hw ha small ne P hp
  have tb := out.table sub hw ha small le
  change (S.mass w = 9 ∧ _ ∧ route w P = 14) ∨
    (S.mass w = 9 ∧ _ ∧ 13 ≤ route w P ∧ route w P ≤ 15) ∨
    (S.mass w = 10 ∧ _ ∧ 13 ≤ route w P ∧ route w P ≤ 14) at tb
  obtain ⟨⟨Y,e⟩,⟨Z,f⟩⟩ := out.cycles hw
  change Y.mass w = route w P + S.arc w i j at e
  change Z.mass w = route w P + S.arc w j i at f
  have := S.arc_add w ne
  have := (Ring.low32 sub hw ha Y (by omega)).1
  have := (Ring.low32 sub hw ha Z (by omega)).1
  dsimp only
  omega

theorem Linked.shortest (h : Linked S w i j) :
    ∃ P : S.off.Walk (S.v i) (S.v j), P.IsPath ∧ route w P ≤ 15 := by
  obtain ⟨ne,P,cap⟩ := h
  have le := (route_bypass w P).trans cap
  exact ⟨P.bypass,P.bypass_isPath,
    (outside_table sub hw ha small ne _ P.bypass_isPath le).2.2.2.1⟩

theorem Linked.spacing (h : Linked S w i j) :
    3 ≤ S.arc w i j ∧ 2 ≤ gap i j := by
  obtain ⟨P,hp,le⟩ := h.shortest sub hw ha small
  have d := (outside_table sub hw ha small h.1 P hp (by omega)).1
  have u := (S.path i j).cost_le hw
  rw [Ring.path_cost] at u
  omega

end

theorem common_start [Fintype V] [DecidableRel G.Adj] (sub : ∀ v, G.degree v ≤ 3)
    {a b : V} (na : S.v i ≠ a) (nb : S.v i ≠ b)
    (P : S.off.Walk (S.v i) a) (Q : S.off.Walk (S.v i) b)
    (hx : Weights w) (lp : route w P ≤ 15) (lq : route w Q ≤ 15) :
    ∃ U : S.off.Walk a b, route w U ≤ 28 := by
  cases P with
  | nil => exact (na rfl).elim
  | @cons _ u _ e P =>
    cases Q with
    | nil => exact (nb rfl).elim
    | @cons _ v _ f Q =>
      have same := Ring.off_unique sub e f
      subst v
      refine ⟨P.reverse.append Q,?_⟩
      rw [route_append, route_reverse hx]
      rw [route_darts,Walk.darts_cons,List.map_cons,List.sum_cons,← route_darts] at lp lq
      have := hx.cases (S.v i) u
      change w (S.v i) u + route w P ≤ 15 at lp
      change w (S.v i) u + route w Q ≤ 15 at lq
      omega

section
variable [Fintype V] [DecidableRel G.Adj] (sub : ∀ v, G.degree v ≤ 3)
    (hw : Weights w) (ha : Avoids G w) (small : S.mass w ≤ 16)
include sub hw ha small

theorem tripod_shape (a : Linked S w i j) (b : Linked S w i k) (c : Linked S w j k) :
    (S.arc w i j = 3 ∧ S.arc w j i = 6 ∧ gap j i = 4) ∨
    (S.arc w j i = 3 ∧ S.arc w i j = 6 ∧ gap i j = 4) := by
  have ab := a.spacing sub hw ha small
  have ba := (a.rev hw).spacing sub hw ha small
  have ac := b.spacing sub hw ha small
  have ca := (b.rev hw).spacing sub hw ha small
  have bc := c.spacing sub hw ha small
  have cb := (c.rev hw).spacing sub hw ha small
  have m := short_cases hw ha S small
  have ij := S.arc_add w a.1
  have ik := S.arc_add w b.1
  have gj := gap_add a.1
  have gk := gap_add b.1
  have nn : S.mass w = 9 := by
    by_contra ne
    have ten : S.mass w = 10 := by omega
    have := Ring.arc_even hw ha ten a.1
    have := Ring.arc_even hw ha ten b.1
    have := Ring.arc_even hw ha ten c.1
    have := Ring.arc_even hw ha ten c.1.symm
    rcases le_total (gap i j) (gap i k) with h|h <;> have := S.arc_concat w h <;> omega
  rcases le_total (gap i j) (gap i k) with h|h <;>
    have := S.arc_concat w h <;> have := gap_concat h <;> omega

theorem tripod_length (a : Linked S w i j) (b : Linked S w i k) (c : Linked S w j k)
    (P : S.off.Walk (S.v i) (S.v j)) (hp : P.IsPath) (lp : route w P ≤ 28) :
    P.length = 7 := by
  have := tripod_shape sub hw ha small a b c
  have := outside_table sub hw ha small a.1 P hp lp
  have := route_bounds hw P
  omega

theorem tripod_min (a : Linked S w i j) (b : Linked S w i k) (c : Linked S w j k)
    (P : S.off.Walk (S.v i) (S.v j)) : 7 ≤ P.length := by
  classical
  by_contra! low
  have le := P.length_bypass_le_length
  have := route_bounds hw P.bypass
  have := tripod_length sub hw ha small a b c _ P.bypass_isPath (by omega)
  omega

/-- The short external pairs on a marked ring form a matching. -/
theorem matching (a : Linked S w i j) (b : Linked S w i k) : j = k := by
  by_contra ne
  obtain ⟨P,hp,lp⟩ := a.shortest sub hw ha small
  obtain ⟨Q,hq,lq⟩ := b.shortest sub hw ha small
  have c : Linked S w j k :=
    ⟨ne,common_start sub (S.inj.ne a.1) (S.inj.ne b.1) P Q hw lp lq⟩
  have p7 := tripod_length sub hw ha small a b c P hp (by omega)
  have q7 := tripod_length sub hw ha small b a (c.rev hw) Q hq (by omega)
  refine no_odd_tripod P.reverse Q.reverse hp.reverse hq.reverse
    (by simpa) (by simpa) (tripod_min sub hw ha small (a.rev hw) c b)
    (tripod_min sub hw ha small (b.rev hw) (c.rev hw) a) ?_
  intro L hl len
  have := route_bounds hw L
  exact tripod_length sub hw ha small c (a.rev hw) (b.rev hw) L hl (by omega)

/-- A crossing in the interiors would give a third short link by joining
two initial pieces or two terminal pieces of the original routes. -/
theorem separate {P : S.off.Walk (S.v i) (S.v j)} {Q : S.off.Walk (S.v k) (S.v l)}
    (ij : i ≠ j) (_kl : k ≠ l) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l)
    (lp : route w P ≤ 15) (lq : route w Q ≤ 15)
    {u : V} (hu : u ∈ P.support) (hv : u ∈ Q.support) : False := by
  obtain ⟨A,B,rfl⟩ := P.mem_support_iff_exists_append.mp hu
  obtain ⟨T,U,rfl⟩ := Q.mem_support_iff_exists_append.mp hv
  have a : Linked S w i j := ⟨ij,A.append B,by omega⟩
  rw [route_append] at lp lq
  by_cases h : route w A + route w T ≤ 28
  · exact jk (matching sub hw ha small a ⟨ik,A.append T.reverse,by
      rw [route_append,route_reverse hw]; exact h⟩)
  · exact il (matching sub hw ha small (a.rev hw) ⟨jl,B.reverse.append U,by
      rw [route_append,route_reverse hw]; omega⟩)

end

#print axioms Hobbs.Forks.matching
#print axioms Hobbs.Forks.separate

end Hobbs.Forks
end FileForks

-- Hobbs.R2.FThrough
section FileFThrough
/-! Two disjoint rim arcs joined by two disjoint external routes. -/
open SimpleGraph
namespace Hobbs.Forks
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → V → ℕ}
variable {n m k t h : ℕ} {a b c d : Fin n} {S : Ring G n}

theorem through (hw : Weights w) {P : Chain G m} {Q : Chain G k}
    (ep : S.Excursion a b P) (eq : S.Excursion c d Q)
    (pq : ∀ s t, P.v s ≠ Q.v t) (X : Chain G t) (Y : Chain G h)
    (ax : X.start = S.v a) (cx : X.finish = S.v c)
    (dy : Y.start = S.v d) (by' : Y.finish = S.v b)
    (xs : ∀ i, X.v i ∈ S.vertices) (ys : ∀ i, Y.v i ∈ S.vertices)
    (xy : ∀ i j, X.v i ≠ Y.v j) :
    ∃ Z : Ring G (m+t+k+h), Z.mass w = P.cost w + Q.cost w + X.cost w + Y.cost w := by
  have sep (i j) (e : X.v i = Q.v j) : X.v i = X.finish := by
    rcases (show j.val = 0 ∨ j.val = k ∨ (0 < j.val ∧ j.val < k) by omega) with u|u|u
    · rw [e, show j = 0 from Fin.ext u]
      exact eq.first.trans cx.symm
    · have aux := eq.last.trans dy.symm
      rw [show j = Fin.last k from Fin.ext u] at e
      exact (xy i 0 (e.trans aux)).elim
    · exact (eq.away j u.1 u.2 (e ▸ xs i)).elim
  obtain ⟨r,U,lr,su,fu,wu,mu⟩ := X.splice Q w (cx.trans eq.first.symm) sep
  have sep' (i j) (e : U.v i = Y.v j) : U.v i = U.finish := by
    rcases mu i with ⟨s,g⟩|⟨s,g⟩
    · exact (xy s j (g.symm.trans e)).elim
    rcases (show s.val = 0 ∨ s.val = k ∨ (0 < s.val ∧ s.val < k) by omega) with u|u|u
    · rw [show s = 0 from Fin.ext u] at g
      exact (xy (Fin.last _) j (cx.trans (eq.first.symm.trans (g.symm.trans e)))).elim
    · rw [g,show s = Fin.last k from Fin.ext u,fu]
      rfl
    · exact (eq.away s u.1 u.2 ((g.symm.trans e).symm ▸ ys j)).elim
  obtain ⟨r',T,lt,st,ft,wt,mt⟩ := U.splice Y w (fu.trans (eq.last.trans dy.symm)) sep'
  have out : P.Outside T := by
    intro i j lo hi e
    rcases mt j with ⟨s,g⟩ | ⟨s,g⟩
    · rcases mu s with ⟨u,f⟩|⟨u,f⟩
      · exact ep.away i lo hi ((e.trans (g.trans f)).symm ▸ xs u)
      · exact pq i u (e.trans (g.trans f))
    · exact ep.away i lo hi ((e.trans g).symm ▸ ys s)
  have := eq.long
  rw [show m+t+k+h = m+r' by omega]
  obtain ⟨Z,z⟩ := P.two_paths hw T ep.long (by omega)
    (ep.first.trans (st.trans (su.trans ax)).symm) (ep.last.trans (ft.trans by').symm) out
  exact ⟨Z,by omega⟩

structure Order (a b c d : Fin n) : Prop where
  first : a ≠ b
  next : gap a b < gap a c
  last : gap a c < gap a d

namespace Order
variable (o : Order a b c d)
include o

theorem ne : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  obtain ⟨h,i,j⟩ := o
  refine ⟨?_,?_,?_,?_,?_⟩ <;> rintro rfl <;> (try simp only [gap_self] at *) <;> omega

theorem rotate : Order b c d a := by
  obtain ⟨_,_,x,_,_⟩ := o.ne
  obtain ⟨h,i,j⟩ := o
  have := gap_add h
  have := gap_concat i.le
  have := gap_concat (i.trans j).le
  have := gap_lt a d
  exact ⟨x,by omega,by omega⟩

theorem split_mass (S : Ring G n) (w : V → V → ℕ) :
    S.arc w a b + S.arc w b c + S.arc w c d + S.arc w d a = S.mass w := by
  rw [S.arc_concat w o.next.le,S.arc_concat w o.last.le, S.arc_add w o.ne.2.1]

theorem apart (S : Ring G n) (i j) : (S.path a b).v i ≠ (S.path c d).v j := by
  intro e
  have eq : seg a b i = seg c d j := S.inj e
  have x : gap a (seg a b i) ≤ gap a b := by rw [gap_seg]; omega
  have y : gap c (seg a b i) ≤ gap c d := by rw [eq,gap_seg]; omega
  have := o.next
  have := o.last
  have := gap_concat (show gap a (seg a b i) ≤ gap a c by omega)
  have := gap_concat o.last.le
  have := gap_add (show seg a b i ≠ c by intro h; rw [h] at x; omega)
  have := gap_lt a d
  omega

end Order


structure Outer (S : Ring G n) (w : V → V → ℕ) (a b : Fin n) where
  walk : S.off.Walk (S.v a) (S.v b)
  distinct : a ≠ b
  path : walk.IsPath
  bound : route w walk ≤ 15

namespace Outer

def rev (P : Outer S w a b) (hw : Weights w) : Outer S w b a :=
  ⟨P.walk.reverse,P.distinct.symm,P.path.reverse,by rw [route_reverse hw]; exact P.bound⟩

def chain (P : Outer S w a b) := Chain.ofPath S.off_le P.walk P.path

def wt (P : Outer S w a b) := route w P.walk

theorem link (P : Outer S w a b) : Linked S w a b :=
  ⟨P.distinct,P.walk,P.bound.trans (by decide)⟩

theorem rev_wt (P : Outer S w a b) (hw : Weights w) : (P.rev hw).wt = P.wt :=
  route_reverse hw _

section
variable [Fintype V] [DecidableRel G.Adj] (sub : ∀ v, G.degree v ≤ 3)
    (hw : Weights w) (ha : Avoids G w) (small : S.mass w ≤ 16)
include sub hw ha small

theorem extpath (P : Outer S w a b) : S.Excursion a b P.chain :=
  exterior sub hw ha small P.distinct P.walk P.path

theorem info (P : Outer S w a b) : 13 ≤ P.wt ∧ P.wt ≤ 15 ∧
    P.wt + S.arc w a b ≤ 20 ∧ P.wt + S.arc w b a ≤ 20 ∧
    3 ≤ S.arc w a b ∧ 3 ≤ S.arc w b a ∧
    P.wt + S.arc w a b + P.walk.length + gap a b ≤ 31 ∧
    P.wt + S.arc w b a + P.walk.length + gap b a ≤ 31 := by
  have bnd := P.bound
  obtain ⟨⟨Y,x⟩,⟨Z,y⟩⟩ := (P.extpath sub hw ha small).cycles hw
  have := outside_table sub hw ha small P.distinct P.walk P.path (by omega)
  have := S.arc_add w P.distinct
  have := short_cases hw ha S small
  change Y.mass w = route w P.walk + S.arc w a b at x
  change Z.mass w = route w P.walk + S.arc w b a at y
  have := (Ring.low32 sub hw ha Y (by omega)).2
  have := (Ring.low32 sub hw ha Z (by omega)).2
  unfold wt
  omega

theorem dis (P : Outer S w a b) (Q : Outer S w c d)
    (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) :
    ∀ i j, P.chain.v i ≠ Q.chain.v j := by
  intro i j h
  have mem : Q.chain.v j ∈ Q.walk.support := Q.walk.getVert_mem_support _
  rw [← h] at mem
  exact separate sub hw ha small P.distinct Q.distinct ac ad bc bd P.bound Q.bound
    (P.walk.getVert_mem_support _) mem

theorem nested_impossible (o : Order a b c d) (P : Outer S w a d) (Q : Outer S w b c) :
    False := by
  obtain ⟨ac,_,_,bd,cd⟩ := o.ne
  obtain ⟨Z,mass⟩ := through hw (P.extpath sub hw ha small) (Q.extpath sub hw ha small)
    (P.dis sub hw ha small Q o.first ac bd.symm cd.symm) (S.path a b) (S.path c d)
    (S.path_first ..) (S.path_last ..) (S.path_first ..) (S.path_last ..)
    (fun i => S.vertex _) (fun i => S.vertex _) (o.apart S)
  rw [Ring.path_cost, Ring.path_cost] at mass
  change Z.mass w = P.wt + Q.wt + S.arc w a b + S.arc w c d at mass
  have p := P.info sub hw ha small
  have q := Q.info sub hw ha small
  have := o.split_mass S w
  have := S.arc_add w Q.distinct
  have := S.arc_add w P.distinct
  have := S.arc_pos hw o.first
  have := S.arc_pos hw cd
  have := short_cases hw ha S small
  have := Ring.low32 sub hw ha Z (by omega)
  omega

theorem alternating (o : Order a b c d) (P : Outer S w a c) (Q : Outer S w b d) :
    33 ≤ P.wt + Q.wt + S.arc w a b + S.arc w c d := by
  obtain ⟨_,ad,bc,_,cd⟩ := o.ne
  obtain ⟨Z,mass⟩ := through hw (P.extpath sub hw ha small) (Q.extpath sub hw ha small)
    (P.dis sub hw ha small Q o.first ad bc.symm cd) (S.path a b) (S.path c d).rev
    (S.path_first ..) (S.path_last ..)
    (by rw [Chain.rev_start]; exact S.path_last ..)
    (by rw [Chain.rev_finish]; exact S.path_first ..)
    (fun i => S.vertex _) (fun i => S.vertex _) (fun i j => o.apart S i j.rev)
  rw [Chain.cost_rev _ hw,Ring.path_cost, Ring.path_cost] at mass
  change Z.mass w = P.wt + Q.wt + S.arc w a b + S.arc w c d at mass
  have := (P.info sub hw ha small).1
  have := (Q.info sub hw ha small).1
  have := S.arc_pos hw o.first
  have := S.arc_pos hw cd
  by_contra! h
  have := Ring.low32 sub hw ha Z (by omega)
  omega

theorem combined (o : Order a b c d) (P : Outer S w a c) (Q : Outer S w b d) :
    66 ≤ 2*(P.wt+Q.wt) + S.mass w := by
  have first := alternating sub hw ha small o P Q
  have second := alternating sub hw ha small o.rotate Q (P.rev hw)
  rw [rev_wt] at second
  have := o.split_mass S w
  omega
end
end Outer

end Hobbs.Forks
end FileFThrough

-- Hobbs.R2.FTriple
section FileFTriple
/-! Three disjoint external paths are impossible on a marked ring.
Two-path cycles force total external weight 45. A phase of the
three-path cycle then reaches 64 via the chord matching inequality. -/
open SimpleGraph
namespace Hobbs
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → V → ℕ} {n m k : ℕ}

theorem Chain.triangle (w : V → V → ℕ) (P : Chain G n) (Q : Chain G m) (R : Chain G k)
    (h : 1 ≤ n) (pq : ∀ i j, P.v i ≠ Q.v j) (qr : ∀ i j, Q.v i ≠ R.v j)
    (pr : ∀ i j, P.v i ≠ R.v j)
    (a : G.Adj P.finish Q.start) (b : G.Adj Q.finish R.start) (c : G.Adj R.finish P.start) :
    ∃ Y : Ring G (n+m+k+3), Y.mass w = P.cost w + Q.cost w + R.cost w +
      w P.finish Q.start + w Q.finish R.start + w R.finish P.start := by
  let U := Q.prepend (x := P.finish) (pq (Fin.last n)) a
  have tail : U.tail = Q := by cases Q; simp [U,Chain.prepend,Chain.tail]
  have start : U.start = P.finish := by simp [U,Chain.prepend,Chain.start]
  have fin : U.finish = Q.finish := by rw [← tail]; rfl
  have each (j) : U.v j = P.finish ∨ ∃ s, U.v j = Q.v s := by
    refine Fin.cases (.inl start) (fun i => .inr ⟨i,?_⟩) j
    exact congrArg (fun A => A.v i) tail
  obtain ⟨l,T,len,st,ft,wt,mt⟩ := P.splice U w start.symm (by
    intro i j e
    rcases each j with g|⟨s,g⟩
    · exact e.trans g
    · exact (pq i s (e.trans g)).elim)
  have sep (i j) : T.v i ≠ R.v j := by
    intro e
    rcases mt i with ⟨s,t⟩|⟨s,t⟩
    · exact pr s j (t.symm.trans e)
    rcases each s with g|⟨r,g⟩
    · exact pr (Fin.last _) j ((t.trans g).symm.trans e)
    · exact qr r j ((t.trans g).symm.trans e)
  rw [fin] at ft
  have e : G.Adj T.finish R.start := ft.symm ▸ b
  have f : G.Adj R.finish T.start := st.symm ▸ c
  obtain ⟨Y,u⟩ := T.joined R w (by omega) sep e f
  change Y.mass w = T.cost w + R.cost w + w T.finish R.start + w R.finish T.start at u
  rw [wt,ft,st,Chain.cost_tail U,tail,start] at u
  rw [show n+m+k+3=l+1+(k+1) by omega]
  exact ⟨Y,by omega⟩

namespace Forks
variable {a b c d e f : Fin n} {S : Ring G n}

theorem single_arc (S : Ring G n) (w : V → V → ℕ) (h : gap a b = 1) :
    G.Adj (S.v a) (S.v b) ∧ S.arc w a b = w (S.v a) (S.v b) := by
  have eq := gap_injective a (h.trans (gap_one S.three a).symm)
  have s : arcSet a b = {a} := by
    ext i
    rw [mem_arcSet,h,Finset.mem_singleton]
    exact ⟨fun t => gap_injective a (by rw [gap_self]; omega), by rintro rfl; simp⟩
  rw [Ring.arc,s, Finset.sum_singleton,eq]
  exact ⟨S.adj a,rfl⟩

structure Six (a b c d e f : Fin n) : Prop where
  size : n = 6
  b1 : gap a b = 1
  c2 : gap a c = 2
  d3 : gap a d = 3
  e4 : gap a e = 4
  f5 : gap a f = 5

namespace Six
variable (s : Six a b c d e f)
include s

theorem step : gap a b = 1 ∧ gap b c = 1 ∧ gap c d = 1 ∧ gap d e = 1 ∧ gap e f = 1 ∧
    gap f a = 1 := by
  obtain ⟨sz,x,y,z,t,u⟩ := s
  have := gap_concat (show gap a b ≤ gap a c by omega)
  have := gap_concat (show gap a c ≤ gap a d by omega)
  have := gap_concat (show gap a d ≤ gap a e by omega)
  have := gap_concat (show gap a e ≤ gap a f by omega)
  have := gap_add (show a ≠ f by intro h; rw [h,gap_self] at u; omega)
  omega

theorem rotate : Six b c d e f a := by
  obtain ⟨sz,x,y,z,t,u⟩ := s
  have := gap_concat (show gap a b ≤ gap a c by omega)
  have := gap_concat (show gap a b ≤ gap a d by omega)
  have := gap_concat (show gap a b ≤ gap a e by omega)
  have := gap_concat (show gap a b ≤ gap a f by omega)
  have := gap_add (show a ≠ b by intro h; rw [h,gap_self] at x; omega)
  exact ⟨sz,by omega,by omega,by omega,by omega,by omega⟩

theorem quad : Order a b d e := by
  obtain ⟨sz,x,y,z,t,u⟩ := s
  exact ⟨fun h => by rw [h,gap_self] at x; omega,by omega,by omega⟩

theorem total (S : Ring G n) (w : V → V → ℕ) :
    S.arc w a b + S.arc w b c + S.arc w c d + S.arc w d e + S.arc w e f +
    S.arc w f a = S.mass w := by
  obtain ⟨sz,x,y,z,t,u⟩ := s
  rw [S.arc_concat w (show gap a b ≤ gap a c by omega),
    S.arc_concat w (show gap a c ≤ gap a d by omega),
    S.arc_concat w (show gap a d ≤ gap a e by omega),
    S.arc_concat w (show gap a e ≤ gap a f by omega),
    S.arc_add w (show a ≠ f by intro h; rw [h,gap_self] at u; omega)]

end Six

namespace Outer
section
variable [Fintype V] [DecidableRel G.Adj] (sub : ∀ v, G.degree v ≤ 3)
    (hw : Weights w) (ha : Avoids G w) (small : S.mass w ≤ 16)
include sub hw ha small

theorem phase (s : Six a b c d e f) (P : Outer S w a d) (Q : Outer S w b e)
    (R : Outer S w c f) : S.arc w a b + S.arc w c d + S.arc w e f ≤ 4 := by
  have order := s.total S w
  have := S.arc_pos hw s.quad.first
  have m := short_cases hw ha S small
  have := s.size
  have p := P.bound
  have q := Q.bound
  have r := R.bound
  have i := alternating sub hw ha small s.quad P Q
  have j := alternating sub hw ha small s.rotate.quad Q R
  have l := alternating sub hw ha small s.rotate.rotate.quad R (P.rev hw)
  rw [rev_wt] at l
  have weights : P.wt = 15 ∧ Q.wt = 15 ∧ R.wt = 15 := by
    unfold wt at *
    omega
  have len : 27 ≤ P.walk.length + R.walk.length + (Q.rev hw).walk.length + 3 := by
    have := (route_bounds hw P.walk).2
    have := (route_bounds hw Q.walk).2
    have := (route_bounds hw R.walk).2
    change 27 ≤ _ + Q.walk.reverse.length + 3
    rw [Walk.length_reverse]
    unfold wt at weights
    omega
  have ep := P.extpath sub hw ha small
  have er := R.extpath sub hw ha small
  have eq := (Q.rev hw).extpath sub hw ha small
  have o : Order a c d f := by
    obtain ⟨_,_,u,v,_,x⟩ := s
    exact ⟨by intro g; rw [g,gap_self] at u; omega,by omega,by omega⟩
  have pr := P.dis sub hw ha small R o.first o.ne.2.1 o.ne.2.2.1.symm o.ne.2.2.2.2
  have pq := P.dis sub hw ha small (Q.rev hw)
    s.quad.ne.2.1 s.quad.first s.quad.ne.2.2.2.2 s.quad.ne.2.2.1.symm
  have rq := R.dis sub hw ha small (Q.rev hw)
    s.rotate.quad.ne.2.2.1 s.rotate.quad.first.symm
    s.rotate.quad.ne.2.2.2.2.symm s.rotate.quad.ne.2.1.symm
  obtain ⟨ab,x⟩ := single_arc S w s.b1
  obtain ⟨cd,y⟩ := single_arc S w s.step.2.2.1
  obtain ⟨ef,z⟩ := single_arc S w s.step.2.2.2.2.1
  obtain ⟨Y,ym⟩ := Chain.triangle w P.chain R.chain (Q.rev hw).chain
    (by have := ep.long; omega) pr rq pq
    (by rw [ep.last, er.first]; exact cd.symm)
    (by rw [er.last, eq.first]; exact ef.symm)
    (by rw [eq.last, ep.first]; exact ab.symm)
  rw [ep.last,er.first,er.last,eq.first,eq.last,ep.first,hw.symm (S.v d) (S.v c),
    hw.symm (S.v f) (S.v e),hw.symm (S.v b) (S.v a),← x,← y,← z] at ym
  change Y.mass w = P.wt + R.wt + (Q.rev hw).wt + _ + _ + _ at ym
  rw [rev_wt] at ym
  have le : Y.mass w ≤ 2^6 := by omega
  have h := ha Y 6 (by decide) le
  have := Y.twice_chords_le w sub
  omega

theorem no_three (s : Six a b c d e f) (P : Outer S w a d) (Q : Outer S w b e)
    (R : Outer S w c f) : False := by
  have := phase sub hw ha small s P Q R
  have := phase sub hw ha small s.rotate Q R (P.rev hw)
  have := s.total S w
  have := weighted_girth hw ha S
  omega

end
end Outer

end Forks
end Hobbs
end FileFTriple

-- Hobbs.R2.FPairs
section FileFPairs
/-! In an arbitrary cyclic ordering, at most two short pairs occur. -/
open SimpleGraph
namespace Hobbs.Forks
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → V → ℕ}
variable {n : ℕ} {a b c d e f : Fin n} {S : Ring G n}

section
variable [Fintype V] [DecidableRel G.Adj] (sub : ∀ v, G.degree v ≤ 3)
    (hw : Weights w) (ha : Avoids G w) (small : S.mass w ≤ 16)
include sub hw ha small

theorem Linked.realize (h : Linked S w a b) : Nonempty (Outer S w a b) := by
  obtain ⟨P,hp,le⟩ := h.shortest sub hw ha small
  exact ⟨⟨P,h.1,hp,le⟩⟩

theorem Linked.cross (h : Linked S w a b) (g : Linked S w c d) (ac : a ≠ c) (ad : a ≠ d) :
    Order a c b d ∨ Order a d b c := by
  have bc : b ≠ c := by
    rintro rfl
    exact ad (matching sub hw ha small (h.rev hw) g)
  have bd : b ≠ d := by
    rintro rfl
    exact ac (matching sub hw ha small (h.rev hw) (g.rev hw))
  obtain ⟨P⟩ := h.realize sub hw ha small
  obtain ⟨Q⟩ := g.realize sub hw ha small
  have x := (gap_injective a).ne bc
  have y := (gap_injective a).ne bd
  have z := (gap_injective a).ne g.1
  by_cases p : gap a c < gap a d
  · by_cases q : gap a c < gap a b
    · by_cases r : gap a b < gap a d
      · exact .inl ⟨ac,q,r⟩
      · exact (Outer.nested_impossible sub hw ha small
          (show Order a c d b from ⟨ac,p,by omega⟩) P Q).elim
    · have o : Order a b c d := ⟨h.1,by omega,p⟩
      exact (Outer.nested_impossible sub hw ha small o.rotate (P.rev hw) Q).elim
  · by_cases q : gap a d < gap a b
    · by_cases r : gap a b < gap a c
      · exact .inr ⟨ad,q,r⟩
      · exact (Outer.nested_impossible sub hw ha small
          (show Order a d c b from ⟨ad,by omega,by omega⟩) P (Q.rev hw)).elim
    · have o : Order a b d c := ⟨h.1,by omega,by omega⟩
      exact (Outer.nested_impossible sub hw ha small o.rotate (P.rev hw) (Q.rev hw)).elim

theorem three_sorted (h : Linked S w a d) (g : Linked S w b e) (k : Linked S w c f)
    (o : Order a b d e) (t : Order a c d f) (bc : gap a b < gap a c) : False := by
  have pos := gap_pos o.first
  have ne : b ≠ c := fun eq => bc.ne (congrArg (gap a) eq)
  have bf : gap a b < gap a f := bc.trans (t.next.trans t.last)
  have ne' : b ≠ f := fun eq => bf.ne (congrArg (gap a) eq)
  have := gap_concat bc.le
  have := gap_concat bf.le
  have := gap_concat (o.next.trans o.last).le
  have := t.next
  have := o.last
  have ef : gap a e < gap a f := by
    rcases g.cross sub hw ha small k ne ne' with u|u <;>
      obtain ⟨_,_,_⟩ := u <;> omega
  have fin := gap_lt a f
  have := short_cases hw ha S small
  have s : Six a b c d e f := ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩
  obtain ⟨P⟩ := h.realize sub hw ha small
  obtain ⟨Q⟩ := g.realize sub hw ha small
  obtain ⟨R⟩ := k.realize sub hw ha small
  exact Outer.no_three sub hw ha small s P Q R

theorem only_other (h : Linked S w a d) (g : Linked S w b e) (k : Linked S w c f)
    (o : Order a b d e) (t : Order a c d f) : b = c ∧ e = f := by
  rcases lt_trichotomy (gap a b) (gap a c) with lt|eq|gt
  · exact (three_sorted sub hw ha small h g k o t lt).elim
  · have := gap_injective a eq
    subst c
    exact ⟨rfl,matching sub hw ha small g k⟩
  · exact (three_sorted sub hw ha small h k g t o gt).elim

/-- Any third pair must be one of the first two (in either orientation). -/
theorem at_most_two (h : Linked S w a b) (g : Linked S w c d)
    (ac : a ≠ c) (ad : a ≠ d) (k : Linked S w e f) :
    (a = e ∧ b = f) ∨ (a = f ∧ b = e) ∨ (c = e ∧ d = f) ∨ (c = f ∧ d = e) := by
  by_cases ae : a = e
  · subst e
    exact .inl ⟨rfl,matching sub hw ha small h k⟩
  by_cases af : a = f
  · subst f
    exact .inr (.inl ⟨rfl,matching sub hw ha small h (k.rev hw)⟩)
  refine .inr (.inr ?_)
  rcases h.cross sub hw ha small g ac ad with u|u <;>
    rcases h.cross sub hw ha small k ae af with t|t
  · exact .inl (only_other sub hw ha small h g k u t)
  · exact .inr (only_other sub hw ha small h g (k.rev hw) u t)
  · exact .inr (only_other sub hw ha small h (g.rev hw) k u t).symm
  · exact .inl (only_other sub hw ha small h (g.rev hw) (k.rev hw) u t).symm

end
#print axioms Hobbs.Forks.at_most_two
end Hobbs.Forks
end FileFPairs

-- Hobbs.R2.FClear
section FileFClear
/-! A simultaneous choice of a heavy edge outside all short arcs,
defined directly on the original weighted graph. -/
open SimpleGraph
namespace Hobbs.Forks
open scoped Classical
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → V → ℕ}
variable {n : ℕ} {a b c d e f : Fin n} {S : Ring G n}

theorem arc_interval (hw : Weights w) (S : Ring G n) (a b : Fin n) :
    gap a b ≤ S.arc w a b ∧ S.arc w a b ≤ 2 * gap a b := by
  rw [← S.path_cost]
  let X := S.path a b
  have unit (i : Fin (gap a b)) : 1 ≤ w (X.v i.castSucc) (X.v i.succ) := by
    have := hw.cases (X.v i.castSucc) (X.v i.succ)
    omega
  exact ⟨by simpa [Chain.cost] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => unit i), X.cost_le hw⟩

theorem find_heavy (hw : Weights w) (h : gap a b < S.arc w a b) :
    ∃ i ∈ arcSet a b, S.edge w i = 2 := by
  by_contra! no
  have one (i : Fin (gap a b)) :
      w ((S.path a b).v i.castSucc) ((S.path a b).v i.succ) = 1 := by
    have hi : seg a b i.castSucc ∈ arcSet a b := mem_arcSet.mpr (by rw [gap_seg]; exact i.isLt)
    have next : nxt i.castSucc = i.succ := by
      apply Fin.ext
      rw [val_nxt,Fin.val_castSucc,if_pos (by omega),Fin.val_succ]
    change w (S.v (seg a b i.castSucc)) (S.v (seg a b i.succ)) = 1
    rw [← next,seg_nxt _ i.isLt]
    exact (hw.cases ..).resolve_right (no _ hi)
  rw [← S.path_cost, Chain.cost] at h
  simp [one] at h

def Short (S : Ring G n) (w : V → V → ℕ) (a b : Fin n) :=
  Linked S w a b ∧ S.arc w a b ≤ 4

def Clear (S : Ring G n) (w : V → V → ℕ) (i : Fin n) :=
  S.edge w i = 2 ∧ ∀ a b, Short S w a b → i ∉ arcSet a b

section
variable [Fintype V] [DecidableRel G.Adj] (sub : ∀ v, G.degree v ≤ 3)
    (hw : Weights w) (ha : Avoids G w) (small : S.mass w ≤ 16)
include sub hw ha small

theorem Short.data (h : Short S w a b) :
    3 ≤ S.arc w a b ∧ S.arc w a b ≤ 4 ∧ 2 ≤ gap a b ∧ gap a b + 2 < n ∧
    gap a b ≤ 3 ∧ gap a b ≤ gap b a ∧ gap b a < S.arc w b a := by
  have x := h.1.spacing sub hw ha small
  have y := arc_interval hw S b a
  have := gap_add h.1.1
  have := short_cases hw ha S small
  have := S.arc_add w h.1.1
  have := h.2
  omega

theorem Short.direct (h : Linked S w a b) : Short S w a b ∨ Short S w b a := by
  obtain ⟨P,hp,le⟩ := h.shortest sub hw ha small
  have := outside_table sub hw ha small h.1 P hp (by omega)
  by_cases x : S.arc w a b ≤ 4
  · exact .inl ⟨h,x⟩
  · exact .inr ⟨h.rev hw,by omega⟩

theorem Short.unreversed (h : Short S w a b) (g : Short S w b a) : False := by
  have := (h.data sub hw ha small).2.1
  have := g.2
  have := S.arc_add w h.1.1
  have := short_cases hw ha S small
  omega

theorem Short.unused (o : Order a b c d) (h : Short S w a c) (g : Short S w b d) :
    gap d a < S.arc w d a := by
  obtain ⟨P⟩ := h.1.realize sub hw ha small
  obtain ⟨Q⟩ := g.1.realize sub hw ha small
  have big := Outer.combined sub hw ha small o P Q
  have short := short_cases hw ha S small
  have many : n = 6 → (3 ≤ gap a c ∨ 3 ≤ gap b d) := by
    have first := P.info sub hw ha small
    have second := Q.info sub hw ha small
    have := (route_bounds hw P.walk).2
    have := (route_bounds hw Q.walk).2
    have := gap_add h.1.1
    have := gap_add g.1.1
    have := h.2
    have := g.2
    have := S.arc_add w h.1.1
    have := S.arc_add w g.1.1
    unfold Outer.wt at *
    omega
  have := h.2
  have := g.2
  have := S.arc_concat w o.next.le
  have := S.arc_concat w o.rotate.next.le
  have := o.split_mass S w
  have := gap_concat o.next.le
  have := gap_concat o.last.le
  have := gap_concat o.rotate.next.le
  have := gap_add o.ne.2.1
  have := arc_interval hw S a b
  have := arc_interval hw S b c
  have := arc_interval hw S c d
  have := gap_pos o.first
  have := gap_pos o.rotate.first
  have := gap_pos o.rotate.rotate.first
  omega

theorem two_clear (o : Order a b c d) (h : Short S w a c) (g : Short S w b d) :
    ∃ i, Clear S w i := by
  obtain ⟨i,hi,he⟩ := find_heavy hw (Short.unused sub hw ha small o h g)
  have x := (gap_compl o.ne.2.1 i).mp (mem_arcSet.mp hi)
  have ac : i ∉ arcSet a c := by rw [mem_arcSet]; exact fun lt => x (lt.trans o.last)
  have bd : i ∉ arcSet b d := by
    rw [mem_arcSet,gap_order (o.next.trans o.last).le]
    exact fun t => x t.2
  refine ⟨i,he,?_⟩
  intro e f k
  rcases at_most_two sub hw ha small h.1 g.1 o.first o.ne.2.1 k.1 with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ac
  · exact (h.unreversed sub hw ha small k).elim
  · exact bd
  · exact (g.unreversed sub hw ha small k).elim

theorem clear_link (h : Short S w a b) : ∃ i, Clear S w i := by
  by_cases more : ∃ c d, Short S w c d ∧ a ≠ c ∧ a ≠ d
  · obtain ⟨c,d,g,ac,ad⟩ := more
    rcases h.1.cross sub hw ha small g.1 ac ad with o|o
    · exact two_clear sub hw ha small o h g
    · exact two_clear sub hw ha small o.rotate.rotate.rotate g h
  obtain ⟨i,hi,he⟩ := find_heavy hw (h.data sub hw ha small).2.2.2.2.2.2
  refine ⟨i,he,?_⟩
  intro c d g
  by_cases ac : a = c
  · subst c
    have bd := matching sub hw ha small h.1 g.1
    subst d
    exact fun u => (gap_compl h.1.1 i).mp (mem_arcSet.mp hi) (mem_arcSet.mp u)
  have ad : a = d := by by_contra ad; exact more ⟨c,d,g,ac,ad⟩
  subst d
  have bc := matching sub hw ha small h.1 (g.1.rev hw)
  subst c
  exact (h.unreversed sub hw ha small g).elim

theorem choose_clear : ∃ i, Clear S w i := by
  by_cases any : ∃ a b, Short S w a b
  · obtain ⟨a,b,h⟩ := any
    exact clear_link sub hw ha small h
  by_contra! no
  have units (i : Fin n) : w (S.v i) (S.v (nxt i)) = 1 := by
    refine (hw.cases ..).resolve_right ?_
    intro h
    exact no i ⟨h,fun a b k => (any ⟨a,b,k⟩).elim⟩
  have eq : S.mass w = n := by simp [Ring.mass,units]
  have := short_cases hw ha S small
  omega

end

def Sound [Fintype V] (D : Selection G w) : Prop :=
  ∀ T : Mark G w, ∃ n, ∃ S : Ring G n, ∃ i : Fin n, S.mass w ≤ 16 ∧ S.vertices = T.val ∧
    Clear S w i ∧ D.uv T = (S.v i,S.v (nxt i))

theorem select [Fintype V] [DecidableRel G.Adj] (sub : ∀ v, G.degree v ≤ 3)
    (hw : Weights w) (ha : Avoids G w) : ∃ D : Selection G w, Sound D := by
  have exists_pair (T : Mark G w) : ∃ p : V × V, ∃ n, ∃ S : Ring G n, ∃ i : Fin n,
      S.mass w ≤ 16 ∧ S.vertices = T.val ∧ Clear S w i ∧ p = (S.v i,S.v (nxt i)) := by
    obtain ⟨n,S,l,s⟩ := T.property
    obtain ⟨i,hi⟩ := choose_clear sub hw ha l
    exact ⟨_,n,S,i,l,s,hi,rfl⟩
  choose f hf using exists_pair
  refine ⟨⟨f,?_⟩,hf⟩
  intro T
  obtain ⟨n,S,i,_,s,hi,e⟩ := hf T
  rw [e,← s]
  exact ⟨S.vertex i,S.vertex _,S.adj i,hi.1⟩

#print axioms Hobbs.Forks.select
end Hobbs.Forks
end FileFClear

-- Hobbs.R2.FUse
section FileFUse
/-! Characterization of marked vertices on retained middle cycles. -/
open SimpleGraph
namespace Hobbs.Forks
universe u
variable {V : Type u} {G H : SimpleGraph V} {w : V → V → ℕ}
variable {n m l : ℕ} {a b c : Fin n} {i j : Fin m} {S : Ring G n} {Y : Ring G m}

theorem link_of_chain {P : Chain G l} (ex : S.Excursion a b P)
    (le : P.cost w ≤ 28) : Linked S w a b := by
  have off (x y) (e : G.Adj x y) (hx : x ∉ S.vertices) : S.off.Adj x y :=
    ⟨e,fun t ht => (hx ⟨t,ht⟩).elim,fun t _ h => hx ⟨_,h⟩⟩
  have long := ex.long
  let U : Chain S.off l := {
    v := P.v, inj := P.inj, adj := by
      intro t
      by_cases zero : t.val = 0
      · exact (off _ _ (P.adj t).symm
          (ex.away t.succ (by simp) (by rw [Fin.val_succ]; omega))).symm
      · exact off _ _ (P.adj t) (ex.away t.castSucc (by simp; omega) t.isLt) }
  obtain ⟨W,u⟩ := Chop.chain_walk_ends U (x := S.v a) (y := S.v b) ex.first ex.last
  exact ⟨ex.distinct,W,(u w).le.trans le⟩

structure Uses (S : Ring G n) (Y : Ring G m) (H : SimpleGraph V) (w : V → V → ℕ)
    (r h : ℕ) {l : ℕ} (P : Chain G l) : Prop where
  point : ∀ x, (∃ i, P.v i = x) ↔ x ∈ S.vertices ∧ x ∈ Y.vertices
  edge : ∀ t : Fin l, H.Adj (P.v t.castSucc) (P.v t.succ)
  weight : Y.mass w = r + P.cost w
  count : m = h + l

theorem Uses.reverse {P : Chain G l} {r h} (u : Uses S Y H w r h P) (hw : Weights w) :
    Uses S Y H w r h P.rev := by
  refine ⟨fun x => ?_, fun i => ?_, by rw [Chain.cost_rev _ hw]; exact u.weight,u.count⟩
  · rw [← u.point]
    constructor
    · rintro ⟨j,hj⟩
      exact ⟨j.rev,hj⟩
    · rintro ⟨j,hj⟩
      exact ⟨j.rev,by simpa [Chain.rev] using hj⟩
  · simpa [Chain.rev,Fin.rev_succ,Fin.rev_castSucc] using (u.edge i.rev).symm

section
variable [Fintype V] [DecidableRel G.Adj] (sub : ∀ v, G.degree v ≤ 3)
    (hw : Weights w) (ha : Avoids G w) (sm : S.mass w ≤ 16)
include sub hw ha sm

theorem complement (hy : Y.mass w ≤ 20) (dep : Y.Departure S i)
    (ex : S.Excursion a b (Y.path i j)) (all : ∀ t, H.Adj (Y.v t) (Y.v (nxt t))) :
    Uses S Y H w (Y.arc w i j) (gap i j) (Y.path j i) := by
  have ne : i ≠ j := by
    have := ex.long
    rintro rfl
    simp at this
  have onS (s) : (Y.path j i).v s ∈ S.vertices := by
    induction s using Fin.induction with
    | zero =>
      have last := ex.last
      rw [Chain.finish,Ring.path_last] at last
      rw [Ring.path_first,last]
      exact S.vertex _
    | succ r ih =>
      have step : (Y.path j i).v r.succ = Y.v (nxt (seg j i r.castSucc)) := by
        have n : nxt r.castSucc = r.succ := by
          apply Fin.ext
          rw [val_nxt, Fin.val_castSucc, if_pos (by omega), Fin.val_succ]
        rw [← n]
        exact congrArg Y.v (seg_nxt _ r.isLt)
      rw [step]
      by_contra bad
      have eq := dep.unique sub hw ha sm hy (j := seg j i r.castSucc) ⟨ih,bad⟩
      have q := congrArg (gap j) eq
      rw [gap_seg,Fin.val_castSucc] at q
      omega
  refine ⟨fun x => ?_,fun t => ?_,by rw [Ring.path_cost,Y.arc_add w ne],(gap_add ne).symm⟩
  · constructor
    · rintro ⟨s,rfl⟩
      exact ⟨onS s,Y.vertex _⟩
    · rintro ⟨hs,k,rfl⟩
      have l : gap j k ≤ gap j i := by
        by_cases eq : i = k
        · rw [eq]
        exact ((gap_compl ne k).mpr (not_lt.mpr (ex.before eq hs))).le
      refine ⟨⟨gap j k,by omega⟩,?_⟩
      exact congrArg Y.v (gap_injective j (by rw [gap_seg]))
  · have n : nxt t.castSucc = t.succ := by
      apply Fin.ext
      rw [val_nxt,Fin.val_castSucc,if_pos (by omega),Fin.val_succ]
    change H.Adj (Y.v (seg j i t.castSucc)) (Y.v (seg j i t.succ))
    rw [← n,seg_nxt _ t.isLt]
    exact all _

end

structure Touch (S : Ring G n) (Y : Ring G m) (H : SimpleGraph V) (w : V → V → ℕ)
    (a b : Fin n) : Prop where
  short : Short S w a b
  vertices : ∀ t, S.v t ∈ Y.vertices ↔ gap a t ≤ gap a b
  side : ∀ t ∈ arcSet a b, H.Adj (S.v t) (S.v (nxt t))
  mass : Y.mass w ≤ 19
  sum : Y.mass w + m ≤ 30

theorem Uses.edges {r h} (u : Uses S Y H w r h (S.path a b)) :
    ∀ t ∈ arcSet a b, H.Adj (S.v t) (S.v (nxt t)) := by
  intro t ht
  let s : Fin (gap a b) := ⟨gap a t,mem_arcSet.mp ht⟩
  have eq : seg a b s.castSucc = t := gap_injective a (by rw [gap_seg]; rfl)
  have step : nxt s.castSucc = s.succ := by
    apply Fin.ext
    rw [val_nxt,Fin.val_castSucc,if_pos (by omega),Fin.val_succ]
  have e : H.Adj (S.v (seg a b s.castSucc)) (S.v (seg a b s.succ)) := u.edge s
  rwa [← step,seg_nxt _ s.isLt,eq] at e

theorem Uses.verts {r h} (u : Uses S Y H w r h (S.path a b)) :
    ∀ t, S.v t ∈ Y.vertices ↔ gap a t ≤ gap a b := by
  intro t
  constructor
  · intro ht
    obtain ⟨s,e⟩ := (u.point _).mpr ⟨S.vertex _,ht⟩
    have eq : seg a b s = t := S.inj e
    rw [← eq,gap_seg]
    omega
  · intro lt
    exact ((u.point _).mp ⟨⟨gap a t,by omega⟩,
      congrArg S.v (gap_injective a (by rw [gap_seg]))⟩).2

section
variable [Fintype V] [DecidableRel G.Adj] (sub : ∀ v, G.degree v ≤ 3)
    (hw : Weights w) (ha : Avoids G w) (sm : S.mass w ≤ 16)
include sub hw ha sm

theorem touch_of_arc {r h} (clear : Clear S w c) (gone : ¬ H.Adj (S.v c) (S.v (nxt c)))
    (link : Linked S w a b) (u : Uses S Y H w r h (S.path a b))
    (bounds : r + S.arc w b a ≤ 20 ∧ r + S.arc w b a + h + gap b a ≤ 31) :
    Touch S Y H w a b := by
  have short : Short S w a b := by
    rcases Short.direct sub hw ha sm link with f|f
    · exact f
    · have cm : c ∉ arcSet b a := clear.2 b a f
      exact (gone (u.edges c (mem_arcSet.mpr ((gap_compl link.1.symm c).mpr
        (fun h => cm (mem_arcSet.mpr h)))))).elim
  have m := u.weight
  rw [Ring.path_cost] at m
  have := short.data sub hw ha sm
  have := S.arc_add w link.1
  have := short_cases hw ha S sm
  have := u.count
  exact ⟨short,u.verts,u.edges,by omega,by omega⟩

theorem touch (clear : Clear S w c) (gone : ¬ H.Adj (S.v c) (S.v (nxt c)))
    (lo : 17 ≤ Y.mass w) (hi : Y.mass w ≤ 20)
    (all : ∀ t, H.Adj (Y.v t) (Y.v (nxt t))) (meet : (Y.vertices ∩ S.vertices).Nonempty) :
    ∃ a b, Touch S Y H w a b := by
  obtain ⟨i,dep,_⟩ := Ring.middle_departure sub hw ha sm lo hi meet
  obtain ⟨j,a,b,ex⟩ := dep.first_return sub
  have u := complement sub hw ha sm hi dep ex all
  have ne : i ≠ j := by
    have := ex.long
    rintro rfl
    simp at this
  have mass := Y.arc_add w ne
  have linked := link_of_chain (w := w) ex (by rw [Ring.path_cost]; omega)
  have x : (Y.path j i).start = S.v b := by
    have g := ex.last
    simpa [Chain.start, Chain.finish] using g
  have y : (Y.path j i).finish = S.v a := by
    have g := ex.first
    simpa [Chain.start, Chain.finish] using g
  have onS (t) : (Y.path j i).v t ∈ S.vertices :=
    ((u.point _).mp ⟨t,rfl⟩).1
  have := S.arc_add w ex.distinct
  have := short_cases hw ha S sm
  obtain ⟨⟨A,wa⟩,⟨B,wb⟩⟩ := ex.cycles hw
  rw [Ring.path_cost] at wa wb
  have := Ring.low32 sub hw ha A (by omega)
  have := Ring.low32 sub hw ha B (by omega)
  rcases either_way hw ha sm _ onS with dir|dir
  · have u' := directed_arc dir x y (fun {_} P => Uses S Y H w (Y.arc w i j) (gap i j) P) u
    exact ⟨b,a,touch_of_arc sub hw ha sm clear gone (linked.rev hw) u' (by omega)⟩
  · have u' := directed_arc dir (by rw [Chain.rev_start]; exact y : (Y.path j i).rev.start = S.v a)
      (by rw [Chain.rev_finish]; exact x : (Y.path j i).rev.finish = S.v b)
      (fun {_} P => Uses S Y H w (Y.arc w i j) (gap i j) P) (u.reverse hw)
    exact ⟨a,b,touch_of_arc sub hw ha sm clear gone linked u' (by omega)⟩

end

end Hobbs.Forks
end FileFUse

-- Hobbs.R2.Parts
section FileParts
/-! Counting actual deleted edges by connected components of a layer.
    Every isolated vertex has rank zero. The formulas keep these vertices. -/
open SimpleGraph
namespace Hobbs.Parts
open scoped Classical
noncomputable section
universe u
variable {V : Type u} {C F G : SimpleGraph V} {w : V → V → ℕ}

def order (t : C.ConnectedComponent) := Nat.card t.supp
def edges (t : C.ConnectedComponent) := size t.toSimpleGraph
def rank (t : C.ConnectedComponent) := edges t + 1 - order t

theorem span_connected (h : F.Reachable = C.Reachable) (t : C.ConnectedComponent) :
    (F.induce t.supp).Connected := by
  obtain ⟨x,hx⟩ := t.nonempty_supp
  have eq : t.supp = (F.connectedComponentMk x).supp := by
    ext v
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.mem_supp_iff,
      ← (t.mem_supp_iff x).mp hx, ConnectedComponent.eq, ConnectedComponent.eq, h]
  rw [eq]
  exact (F.connectedComponentMk x).connected_toSimpleGraph

variable [Fintype V]

theorem tree_count (s : Spans C F w) (t : C.ConnectedComponent) :
    size (F.induce t.supp) + 1 = order t := by
  have tree : (F.induce t.supp).IsTree := ⟨span_connected s.reaches t,s.forest.induce _⟩
  rw [size_eq, tree.card_edgeFinset, order,Nat.card_eq_fintype_card]

omit [Fintype V] in
theorem relation (t : C.ConnectedComponent) : order t + rank t = edges t + 1 := by
  have h : order t ≤ edges t + 1 :=
    t.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one
  unfold rank
  omega

theorem local_count (s : Spans C F w) (t : C.ConnectedComponent) :
    size (F.induce t.supp) + rank t = edges t := by
  have := relation t
  have := tree_count s t
  omega

variable [Fintype C.ConnectedComponent]

theorem count_vertices (C : SimpleGraph V) [Fintype C.ConnectedComponent] :
    ∑ t : C.ConnectedComponent, order t = Fintype.card V := by
  have h := Fintype.sum_fiberwise C.connectedComponentMk (fun _ => (1:ℕ))
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.mul_one] at h
  simp only [order, Nat.card_eq_fintype_card]
  exact h

theorem sum_edges (le : F ≤ C) :
    ∑ t : C.ConnectedComponent, size (F.induce t.supp) = size F := by
  have pieces (t : C.ConnectedComponent) :
      2 * size (F.induce t.supp) = ∑ x : {v // C.connectedComponentMk v = t}, F.degree x.val := by
    rw [size_eq, ← sum_degrees_eq_twice_card_edges]
    refine Finset.sum_congr rfl ?_
    intro x _
    apply degree_induce_of_neighborSet_subset
    intro y h
    exact t.mem_supp_of_adj_mem_supp x.property (le h)
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun t _ => pieces t)
  rw [← Finset.mul_sum, Fintype.sum_fiberwise C.connectedComponentMk (fun x => F.degree x),sum_degrees_eq_twice_card_edges, ← size_eq] at h
  omega

theorem count_edges (C : SimpleGraph V) [Fintype C.ConnectedComponent] :
    ∑ t : C.ConnectedComponent, edges t = size C :=
  sum_edges (le_refl C)

theorem count_rank (s : Spans C F w) :
    size C - size F = ∑ t : C.ConnectedComponent, rank t := by
  have e := Finset.sum_congr (s₁ := Finset.univ) rfl (fun t _ => local_count s t)
  rw [Finset.sum_add_distrib,sum_edges s.keeps.sub,count_edges] at e
  omega

def active (t : C.ConnectedComponent) : Prop := (t.supp ∩ C.support).Nonempty

omit [Fintype V] [Fintype C.ConnectedComponent] in
theorem supported {t : C.ConnectedComponent} {x : V} (hx : x ∈ t.supp) :
    x ∈ C.support ↔ active t := by
  refine ⟨fun h => ⟨x,hx,h⟩,?_⟩
  rintro ⟨y,hy,s⟩
  obtain ⟨p⟩ := t.reachable_of_mem_supp hx hy
  cases p with
  | nil => exact s
  | cons e _ => exact ⟨_,e⟩

omit [Fintype C.ConnectedComponent] in
theorem isolated {t : C.ConnectedComponent} (h : ¬active t) : rank t = 0 := by
  have z : edges t = 0 := by
    have empty : IsEmpty t.toSimpleGraph.edgeSet := by
      refine ⟨?_⟩
      rintro ⟨e,mem⟩
      induction e using Sym2.inductionOn with
      | _ x y => exact h ⟨x.val,x.property,y.val,mem⟩
    simp [edges,size]
  have pos : 0 < order t := by
    have : Nonempty t.supp := t.nonempty_supp.to_subtype
    exact Nat.card_pos
  unfold rank
  omega

def used (t : C.ConnectedComponent) : ℕ := if active t then order t else 0

theorem count_used (C : SimpleGraph V) [Fintype C.ConnectedComponent] :
    ∑ t : C.ConnectedComponent, used t = C.support.toFinset.card := by
  have e (t : C.ConnectedComponent) :
      used t = ∑ x : {v // C.connectedComponentMk v = t}, if x.val ∈ C.support then 1 else 0 := by
    have u (x : {v // C.connectedComponentMk v = t}) : x.val ∈ C.support ↔ active t :=
      supported (x := x.val) x.property
    simp_rw [u]
    unfold used
    split
    next => rw [order, Nat.card_eq_fintype_card, Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.mul_one]; rfl
    next => simp
  have a := Finset.sum_congr (s₁ := Finset.univ) rfl (fun t _ => e t)
  rw [Fintype.sum_fiberwise C.connectedComponentMk (fun x => if x ∈ C.support then 1 else 0)] at a
  simpa [Finset.sum_boole,Set.toFinset_card] using a

theorem high_sum {p : ℕ} (hp : 2 ≤ p) (s : Spans C F w)
    (localBound : ∀ t : C.ConnectedComponent, active t →
        (p+2)*rank t ≤ 4 * edges t) :
    (p-2)*(size C - size F) + 4 * (Finset.univ.filter (fun t : C.ConnectedComponent => active t)).card
      ≤ 4 * C.support.toFinset.card := by
  have each (t : C.ConnectedComponent) :
      (p-2) * rank t + 4*(if active t then 1 else 0) ≤ 4 * used t := by
    unfold used
    split
    next h =>
      have eq := relation t
      have bound := localBound t h
      rw [Nat.add_mul] at bound
      have z := Nat.mul_le_mul_right (rank t) hp
      rw [Nat.sub_mul]
      omega
    next h => simp [isolated h]
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun t _ => each t)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_boole,count_used] at sum
  rw [count_rank s]
  exact sum

omit [Fintype C.ConnectedComponent] in
theorem large {k : ℕ} (hk : 5 ≤ k) (hw : Weights w) (ha : Avoids G w)
    (localBound : ∀ t : (shortPart G w (2^(k+1))).ConnectedComponent, active t →
      (2^k+2)*rank t ≤ 4 * edges t) : LargeEstimate G w k := by
  let A := shortPart G w (2^(k+1))
  let _ := Fintype.ofFinite A.ConnectedComponent
  obtain ⟨U,span⟩ := exists_spans (shortPart_le G w (2^(k+1))) hw ha
  refine ⟨U,span,?_⟩
  have hp : 2 ≤ (2:ℕ)^k := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ k by omega)
  have h := high_sum hp span localBound
  have l := Finset.card_le_univ A.support.toFinset
  unfold cost
  change A.support.toFinset.card ≤ _ at l
  unfold A at l
  omega

/-- A mark is charged to the components touching it only when fewer
than two of its vertices are absent from the middle layer. -/
def unused (C : SimpleGraph V) (S : Mark G w) := S.val.toFinset \ C.support.toFinset
def crowded (C : SimpleGraph V) (G : SimpleGraph V) (w : V → V → ℕ) :=
  Finset.univ.filter (fun S : Mark G w => (unused C S).card < 2)
def contacts (G : SimpleGraph V) (w : V → V → ℕ) (t : C.ConnectedComponent) :=
  ((crowded C G w).filter fun S => (S.val ∩ t.supp).Nonempty).card


omit [Fintype C.ConnectedComponent] in
theorem count_omitted [DecidableRel G.Adj] (C : SimpleGraph V) (sub : ∀ v, G.degree v ≤ 3)
    (hw : Weights w) (ha : Avoids G w) :
    2*(Fintype.card (Mark G w) - (crowded C G w).card) + C.support.toFinset.card ≤
      Fintype.card V := by
  let A := Finset.univ \ crowded C G w
  have ca : A.card = Fintype.card (Mark G w) - (crowded C G w).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
  have two : ∀ S ∈ A, 2 ≤ (unused C S).card := by
    intro S hs
    by_contra! bad
    exact (Finset.mem_sdiff.mp hs).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ S,bad⟩)
  have dis : Set.PairwiseDisjoint (↑A : Set (Mark G w)) (unused C) := by
    intro S _ T _ ne
    exact Finset.disjoint_left.mpr (fun x a b =>
      Set.disjoint_left.mp (Mark.disjoint sub hw ha ne)
        (Set.mem_toFinset.mp (Finset.mem_sdiff.mp a).1)
        (Set.mem_toFinset.mp (Finset.mem_sdiff.mp b).1))
  have sep : Disjoint (A.biUnion (unused C)) C.support.toFinset := by
    refine Finset.disjoint_left.mpr ?_
    intro x h mem
    obtain ⟨_,_,h⟩ := Finset.mem_biUnion.mp h
    exact (Finset.mem_sdiff.mp h).2 mem
  have bound := Finset.card_le_univ (A.biUnion (unused C) ∪ C.support.toFinset)
  rw [Finset.card_union_of_disjoint sep, Finset.card_biUnion dis] at bound
  have sum := Finset.sum_le_sum two
  simp only [Finset.sum_const, smul_eq_mul, ca] at sum
  omega

theorem middle_sum [DecidableRel G.Adj] (sub : ∀ v, G.degree v ≤ 3)
    (hw : Weights w) (ha : Avoids G w) (s : Spans C F w)
    (localBound : ∀ t : C.ConnectedComponent, active t →
      17*rank t + 6*contacts G w t ≤ 3*order t) :
    17*(size C - size F) + 6*Fintype.card (Mark G w) ≤ 3*Fintype.card V := by
  let meet := fun (t : C.ConnectedComponent) =>
    ((crowded C G w).filter fun S => (S.val ∩ t.supp ∩ C.support).Nonempty).card
  have total : (crowded C G w).card ≤ ∑ t, meet t := by
    let A := crowded C G w
    let f := fun (S : Mark G w) (t : C.ConnectedComponent) =>
      if (S.val ∩ t.supp ∩ C.support).Nonempty then 1 else (0:ℕ)
    have ht (t : C.ConnectedComponent) : meet t = ∑ S ∈ A, f S t := by
      simp [f,meet,A,Finset.sum_boole]
    have one (S : Mark G w) (m : S ∈ A) : 1 ≤ ∑ t, f S t := by
      have ex : (S.val ∩ C.support).Nonempty := by
        by_contra no
        have eq : unused C S = S.val.toFinset := by
          ext x
          simp only [unused,Finset.mem_sdiff,Set.mem_toFinset]
          exact ⟨And.left,fun a => ⟨a,fun b => no ⟨x,a,b⟩⟩⟩
        have z := (Finset.mem_filter.mp m).2
        rw [eq,Set.toFinset_card,← Nat.card_eq_fintype_card] at z
        have := Mark.card hw ha S
        omega
      obtain ⟨x,a,b⟩ := ex
      let t := C.connectedComponentMk x
      have ne : (S.val ∩ t.supp ∩ C.support).Nonempty := ⟨x,⟨a,rfl⟩,b⟩
      calc
        _ = f S t := by simp [f, ne]
        _ ≤ _ := Finset.single_le_sum (fun t _ => Nat.zero_le (f S t)) (Finset.mem_univ _)
    simp_rw [ht]
    rw [Finset.sum_comm]
    simpa [A] using Finset.sum_le_sum one
  have each (t : C.ConnectedComponent) :
      17*rank t + 6*meet t ≤ 3*used t := by
    unfold used
    split
    next h =>
      have le : meet t ≤ contacts G w t := by
        apply Finset.card_le_card
        intro S hs
        obtain ⟨a,x,b,_⟩ := Finset.mem_filter.mp hs
        exact Finset.mem_filter.mpr ⟨a,x,b⟩
      have := localBound t h
      omega
    next h =>
      have n (S : Mark G w) : ¬ (S.val ∩ t.supp ∩ C.support).Nonempty :=
        fun ⟨x,a,b⟩ => h ⟨x,a.2,b⟩
      simp [meet,isolated h,n]
  have bound := Finset.sum_le_sum (s := Finset.univ) (fun t _ => each t)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,count_used] at bound
  have := count_omitted C sub hw ha
  rw [count_rank s]
  omega

omit [Fintype C.ConnectedComponent] in
theorem middle [DecidableRel G.Adj] (sub : ∀ v, G.degree v ≤ 3)
    (hw : Weights w) (ha : Avoids G w) (D : Selection G w)
    (localBound : ∀ t : (shortPart D.result w 32).ConnectedComponent,
      active t → 17*rank t + 6*contacts G w t ≤ 3*order t) : MiddleEstimate G w := by
  let _ := Fintype.ofFinite (shortPart D.result w 32).ConnectedComponent
  obtain ⟨U,span⟩ := exists_spans (shortPart_le D.result w 32) hw ((D.keeps hw).avoids ha)
  exact ⟨D,U,span,middle_sum sub hw ha span localBound⟩

section
variable {p k n : ℕ}
def weight (t : C.ConnectedComponent) (w : V → V → ℕ) (x y : t.supp) := w x.val y.val

def lift (t : (shortPart G w p).ConnectedComponent) (Y : Ring t.toSimpleGraph n) :
    Ring G n where
  three := Y.three
  v i := (Y.v i).val
  inj := fun _ _ h => Y.inj (Subtype.ext h)
  adj i := shortPart_le G w p (Y.adj i)

omit [Fintype V] in
theorem covered (t : (shortPart G w p).ConnectedComponent)
    {x y : t.supp} (e : t.toSimpleGraph.Adj x y) :
    ∃ (n : ℕ) (Y : Ring t.toSimpleGraph n) (i : Fin n),
      Y.mass (weight t w) ≤ p ∧
      ((Y.v i = x ∧ Y.v (nxt i) = y) ∨ (Y.v i = y ∧ Y.v (nxt i) = x)) := by
  obtain ⟨n,Y,i,l,case⟩ := show (shortPart G w p).Adj x.val y.val from e
  have first : Y.v i ∈ t.supp := by
    rcases case with ⟨a,_⟩ | ⟨a,_⟩
    · rw [a]; exact x.property
    · rw [a]; exact y.property
  have all (j : Fin n) : Y.v j ∈ t.supp :=
    cyclic_induction (fun u => Y.v u ∈ t.supp) first
      (fun u h => t.mem_supp_of_adj_mem_supp h (short_edge l u)) j
  let Z : Ring t.toSimpleGraph n := {
    three := Y.three
    v j := ⟨Y.v j, all j⟩
    inj := fun _ _ h => Y.inj (congrArg Subtype.val h)
    adj j := short_edge l j }
  refine ⟨n,Z,i,l,?_⟩
  rcases case with ⟨a,b⟩ | ⟨a,b⟩
  · exact .inl ⟨Subtype.ext a, Subtype.ext b⟩
  · exact .inr ⟨Subtype.ext a, Subtype.ext b⟩

omit [Fintype V] in
theorem contains_ring {t : (shortPart G w p).ConnectedComponent} (act : active t) :
    ∃ n, ∃ Y : Ring t.toSimpleGraph n, Y.mass (weight t w) ≤ p := by
  obtain ⟨x,hx,y,e⟩ := act
  let a : t.supp := ⟨x,hx⟩
  let b : t.supp := ⟨y,t.mem_supp_of_adj_mem_supp hx e⟩
  obtain ⟨n,Y,i,l,_⟩ := covered t (x:=a) (y:=b) e
  exact ⟨n,Y,l⟩

theorem order_lower {t : (shortPart G w (2*p)).ConnectedComponent}
    (hw : Weights w) (high : High G w p) (act : active t) :
    p < 2 * order t := by
  obtain ⟨_,Y,_⟩ := contains_ring act
  have lo := high (lift t Y)
  have up := ((lift t Y).mass_bounds w hw).2
  have count : _ ≤ Fintype.card t.supp := Y.card_le
  rw [order,Nat.card_eq_fintype_card]
  omega

omit [Fintype V] in
theorem spectrum {t : (shortPart G w (2*p)).ConnectedComponent}
    (hw : Weights w) (ha : Avoids G w) (high : High G w p)
    (hk : 3 ≤ k) (hp : p = 2^k)
    (Y : Ring t.toSimpleGraph n) (upper : Y.mass (weight t w) ≤ 4*p) :
    let m := Y.mass (weight t w)
    (p < m ∧ 3*m < 4*p ∧ m+n < 2*p) ∨ (2*p < m ∧ 3*m < 8*p) := by
  let Z := lift t Y
  change Z.mass w ≤ 4*p at upper
  change (p < Z.mass w ∧ 3*Z.mass w < 4*p ∧ Z.mass w + n < 2*p) ∨ _
  by_cases h : Z.mass w ≤ 2*p
  · exact .inl ⟨high Z,first_gap hw ha high hp (by omega) Z h,
      first_bound hw ha high hp (by omega) Z h⟩
  exact .inr ⟨Nat.lt_of_not_le h,second_gap hw ha high hp hk Z upper⟩

theorem at_least_two {t : (shortPart G w (2*p)).ConnectedComponent}
    (hw : Weights w) (high : High G w p) (hp : 2 ≤ p) (act : active t)
    (bad : 4 * edges t < (p+2)*rank t) : 2 ≤ rank t := by
  have := order_lower hw high act
  have := relation t
  by_contra! l
  have h : rank t = 0 ∨ rank t = 1 := by omega
  rcases h with h|h <;> rw [h] at bad <;> simp at bad <;> omega
end

#print axioms Hobbs.Parts.middle
#print axioms Hobbs.Parts.large

end
end Hobbs.Parts
end FileParts

-- Hobbs.R2.FShared
section FileFShared
/-! A mark with fewer than two omitted vertices gives two interlaced
surviving arcs. Every incident middle cycle uses their common segment. -/
open SimpleGraph
namespace Hobbs.Forks
open scoped Classical
open Cluster Parts
universe u
variable {V : Type u} {G H J : SimpleGraph V} {w : V → V → ℕ}
variable {n m : ℕ} {a b c d e f i : Fin n} {S : Ring G n} {Y : Ring G m}

def Visit (S : Ring G n) (H : SimpleGraph V) (w : V → V → ℕ) (a b : Fin n) :=
  ∃ m, ∃ Y : Ring G m, trace Y ≤ H ∧ Touch S Y (trace Y) w a b

theorem Visit.short (u : Visit S H w a b) : Short S w a b := by
  obtain ⟨_,_,_,t⟩ := u
  exact t.short

theorem Visit.some_vertex (u : Visit S H w a b) : S.v a ∈ H.support := by
  obtain ⟨_,Y,z,t⟩ := u
  exact (z (t.side a (mem_arcSet.mpr (by rw [gap_self]; exact gap_pos t.short.1.1)))).mem_support_left

theorem from_ring (le : H ≤ G) (v : ∀ t, H.Adj (Y.v t) (Y.v (nxt t)))
    (hi : Y.mass w ≤ 32) : trace Y ≤ shortPart H w 32 := by
  let U : Ring H m := ⟨Y.three,Y.v,Y.inj,v⟩
  exact trace_le.mpr (fun t => short_edge (Y := U) hi t)

def PairedVisit (S : Ring G n) (H : SimpleGraph V) (w : V → V → ℕ) (a b c d : Fin n) :=
  Order a b c d ∧ Visit S H w a c ∧ Visit S H w b d

section
variable [Fintype V] [DecidableRel G.Adj] (sub : ∀ v, G.degree v ≤ 3)
    (hw : Weights w) (ha : Avoids G w) (sm : S.mass w ≤ 16)
include sub hw ha sm

theorem visits (le : H ≤ G) (high : High H w 16) (clear : Clear S w i)
    (gone : ¬ H.Adj (S.v i) (S.v (nxt i))) (t : Fin n)
    (hit : S.v t ∈ (shortPart H w 32).support) :
    ∃ a b, Visit S (shortPart H w 32) w a b ∧ gap a t ≤ gap a b := by
  obtain ⟨x,m,D,j,l,u⟩ := hit
  let Y := D.up le
  have lo : 17 ≤ Y.mass w := high D
  have hi : Y.mass w ≤ 20 := by
    have := Ring.low32 sub hw ha Y l
    omega
  have sv : S.v t ∈ Y.vertices := by
    rcases u with ⟨e,_⟩|⟨_,e⟩ <;> exact ⟨_,e⟩
  have m1 : trace Y ≤ H := trace_le.mpr D.adj
  have m2 : trace Y ≤ shortPart H w 32 := trace_le.mpr (short_edge l)
  obtain ⟨a,b,touch⟩ := touch sub hw ha sm clear (fun e => gone (m1 e))
    lo hi (trace_adj Y) ⟨_,sv,S.vertex t⟩
  exact ⟨a,b,⟨m,Y,m2,touch⟩,(touch.vertices t).mp sv⟩

theorem PairedVisit.only (u : PairedVisit S H w a b c d) (v : Short S w e f) :
    (a = e ∧ c = f) ∨ (b = e ∧ d = f) := by
  obtain ⟨o,h,g⟩ := u
  rcases at_most_two sub hw ha sm h.short.1 g.short.1 o.first o.ne.2.1 v.1 with
    x|⟨rfl,rfl⟩|x|⟨rfl,rfl⟩
  · exact .inl x
  · exact (h.short.unreversed sub hw ha sm v).elim
  · exact .inr x
  · exact (g.short.unreversed sub hw ha sm v).elim

theorem crowded_pair (le : H ≤ G) (high : High H w 16) (clear : Clear S w i)
    (gone : ¬ H.Adj (S.v i) (S.v (nxt i)))
    (many : (S.vertices.toFinset \ (shortPart H w 32).support.toFinset).card < 2) :
    ∃ a b c d, PairedVisit S (shortPart H w 32) w a b c d := by
  let C := shortPart H w 32
  have size : S.vertices.toFinset.card = n := by
    rw [Set.toFinset_card,← Nat.card_eq_fintype_card,S.vertex_count]
  have big : n ≤ (S.vertices.toFinset ∩ C.support.toFinset).card + 1 := by
    have := Finset.card_sdiff_add_card_inter S.vertices.toFinset C.support.toFinset
    change (S.vertices.toFinset \ C.support.toFinset).card < 2 at many
    omega
  have exists_one : ∃ a b, Visit S C w a b := by
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (S.vertices.toFinset ∩ C.support.toFinset).card
      by have := S.three; omega)
    obtain ⟨h,l⟩ := Finset.mem_inter.mp hx
    obtain ⟨t,rfl⟩ := Set.mem_toFinset.mp h
    obtain ⟨a,b,g,_⟩ := visits sub hw ha sm le high clear gone t (Set.mem_toFinset.mp l)
    exact ⟨a,b,g⟩
  obtain ⟨a,b,v⟩ := exists_one
  by_cases more : ∃ c d, Visit S C w c d ∧ a ≠ c ∧ a ≠ d
  · obtain ⟨c,d,g,ac,ad⟩ := more
    rcases v.short.1.cross sub hw ha sm g.short.1 ac ad with o|o
    · exact ⟨a,c,b,d,o,v,g⟩
    · exact ⟨c,a,d,b,o.rotate.rotate.rotate,g,v⟩
  have small : S.vertices.toFinset ∩ C.support.toFinset ⊆
      Finset.univ.image (S.path a b).v := by
    intro x hx
    obtain ⟨h,l⟩ := Finset.mem_inter.mp hx
    obtain ⟨t,rfl⟩ := Set.mem_toFinset.mp h
    obtain ⟨c,d,g,lt⟩ := visits sub hw ha sm le high clear gone t (Set.mem_toFinset.mp l)
    have ac : a = c := by
      by_contra ne
      have ad : a = d := by by_contra ad; exact more ⟨c,d,g,ne,ad⟩
      subst d
      have bc := matching sub hw ha sm v.short.1 (g.short.1.rev hw)
      subst c
      exact v.short.unreversed sub hw ha sm g.short
    subst c
    have bd := matching sub hw ha sm v.short.1 g.short.1
    subst d
    refine Finset.mem_image.mpr ⟨⟨gap a t,by omega⟩,Finset.mem_univ _,?_⟩
    exact congrArg S.v (gap_injective a (by rw [gap_seg]))
  have cap := (Finset.card_le_card small).trans Finset.card_image_le
  rw [Finset.card_univ,Fintype.card_fin] at cap
  have := v.short.data sub hw ha sm
  omega
end
end Hobbs.Forks
end FileFShared

-- Hobbs.R2.FSeam
section FileFSeam
/-! A contact segment is charged once. Both ends are branch vertices.
Every short cycle through even one of its vertices uses all of its edges. -/
open SimpleGraph
namespace Hobbs.Forks
open scoped Classical
open Cluster Parts
universe u
variable {V : Type u} {G H J : SimpleGraph V} {w : V → V → ℕ}
variable {n m : ℕ} {a b c d e f i : Fin n} {S : Ring G n} {Y : Ring G m} {x y : V}

def Branch (H : SimpleGraph V) (x : V) := ∃ a b c, H.Adj x a ∧ H.Adj x b ∧ H.Adj x c ∧
    a ≠ b ∧ a ≠ c ∧ b ≠ c

theorem branch_of_extra (le : trace Y ≤ H) (hx : x ∈ Y.vertices)
    (hy : y ∉ Y.vertices) (h : H.Adj x y) : Branch H x := by
  obtain ⟨i,rfl⟩ := hx
  have prev := (trace_adj Y (prv i)).symm
  rw [nxt_prv] at prev
  exact ⟨_,_,_,le prev,le (trace_adj Y i),h,Y.sides_distinct _,
    fun e => hy ⟨_,e⟩,fun e => hy ⟨_,e⟩⟩

theorem PairedVisit.branch (p : PairedVisit S H w a b c d) :
    Branch H (S.v b) ∧ Branch H (S.v c) := by
  obtain ⟨o,⟨_,U,u,h⟩,⟨_,T,t,g⟩⟩ := p
  have first := gap_pos o.first
  have between := o.next
  have last := o.last
  have size := gap_lt a d
  have r := o.rotate.next
  have adv := gap_concat between.le
  have ad := gap_concat last.le
  have b' : S.v b ∈ T.vertices := (g.vertices b).mpr (by simp)
  have c' : S.v c ∈ U.vertices := (h.vertices c).mpr le_rfl
  have prev : S.v (prv b) ∉ T.vertices := by
    rw [g.vertices]
    have ne : prv b ≠ b := S.inj.ne_iff.mp (S.back b).ne.symm
    have eq := gap_one S.three (prv b)
    rw [nxt_prv] at eq
    have := gap_add ne
    have := gap_concat (between.trans last).le
    omega
  have next : S.v (nxt c) ∉ U.vertices := by
    rw [h.vertices,gap_nxt (by omega)]
    omega
  have ab : prv b ∈ arcSet a c := by
    let s := shift a (gap a b-1) (by omega)
    have val : gap a s = gap a b-1 := gap_shift ..
    have hi : nxt s = b := gap_injective a (by rw [gap_nxt (by omega)]; omega)
    rw [mem_arcSet,← hi,prv_nxt]
    omega
  have back := (u (h.side _ ab)).symm
  rw [nxt_prv] at back
  exact ⟨branch_of_extra t b' prev back,branch_of_extra u c' next
    (t (g.side c (mem_arcSet.mpr r)))⟩

theorem PairedVisit.shared (p : PairedVisit S H w a b c d) :
    part S (arcSet b c) ≤ H := by
  obtain ⟨o,⟨_,Y,z,h⟩,_⟩ := p
  exact part_le.mpr (fun t ht => z (h.side t
    (mem_arcSet.mpr ((gap_order o.next.le).mp (mem_arcSet.mp ht)).2)))

theorem visit_reach (v : Visit S H w a b) (lt : gap a i ≤ gap a b)
    (h : gap a e ≤ gap a b) : H.Reachable (S.v i) (S.v e) := by
  obtain ⟨_,Y,z,t⟩ := v
  obtain ⟨u,hu⟩ := (t.vertices _).mpr lt
  obtain ⟨j,hj⟩ := (t.vertices _).mpr h
  rw [← hu,← hj]
  exact cyclic_induction (fun k => H.Reachable (Y.v u) (Y.v k))
    (i := u) .rfl (fun k p => p.trans (z (trace_adj Y k)).reachable) j

/-- All conditions refer only to the weighted graph at the middle scale. -/
def Seam (H : SimpleGraph V) (w : V → V → ℕ) (A : Set V) : Prop :=
  ∃ l, ∃ P : Chain H l, 0 < l ∧ P.cost w ≤ 3 ∧ (∀ i, P.v i ∈ A) ∧
    Branch H P.start ∧ Branch H P.finish ∧
    ∀ m, ∀ Z : Ring H m, Z.mass w ≤ 32 → ∀ j, P.v j ∈ Z.vertices →
      ∀ t : Fin l, (trace Z).Adj (P.v t.castSucc) (P.v t.succ)

theorem trace_map {Y : Ring H m} (le : H ≤ G) : trace (Y.up le) = trace Y := rfl

section
variable [Fintype V] [DecidableRel G.Adj] (sub : ∀ v, G.degree v ≤ 3)
    (hw : Weights w) (ha : Avoids G w) (sm : S.mass w ≤ 16)
include sub hw ha sm

theorem PairedVisit.seam (p : PairedVisit S H w a b c d)
    (le : H ≤ G) (high : High H w 16) (clear : Clear S w i)
    (gone : ¬ H.Adj (S.v i) (S.v (nxt i))) : Seam H w S.vertices := by
  let P := Cluster.route S b c p.shared
  have order := p.1
  have len : S.arc w b c ≤ 3 := by
    have := S.arc_concat w order.next.le
    have := S.arc_pos hw order.first
    have := p.2.1.short.2
    omega
  refine ⟨_,P,gap_pos order.rotate.first,(route_cost p.shared).le.trans len,
    fun j => S.vertex _,?_,?_,?_⟩
  · rw [show P.start = S.v b from route_start p.shared]
    exact p.branch.1
  · rw [show P.finish = S.v c from route_finish p.shared]
    exact p.branch.2
  intro m Z bound j hit t
  let U := Z.up le
  have lo : 17 ≤ U.mass w := high Z
  have hi : U.mass w ≤ 20 := by
    have := Ring.low32 sub hw ha U bound
    omega
  have keep : trace U ≤ H := trace_le.mpr Z.adj
  obtain ⟨e,f,g⟩ := touch sub hw ha sm clear (fun h => gone (keep h)) lo hi
    (trace_adj U) ⟨P.v j,hit,S.vertex _⟩
  have edge : seg b c t.castSucc ∈ arcSet b c := mem_arcSet.mpr (by rw [gap_seg]; exact t.isLt)
  change (trace U).Adj (S.v (seg b c t.castSucc)) (S.v (seg b c t.succ))
  rw [next_seg]
  rcases p.only sub hw ha sm g.short with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact g.side _ (mem_arcSet.mpr ((gap_order order.next.le).mp (mem_arcSet.mp edge)).2)
  · exact g.side _ (mem_arcSet.mpr ((mem_arcSet.mp edge).trans order.rotate.next))

end
end Hobbs.Forks
end FileFSeam

-- Hobbs.R2.FInside
section FileFInside
/-! Localize each charge to the actual connected component. The vertex
sets assigned to different marks are pairwise disjoint in that component. -/
open SimpleGraph
namespace Hobbs.Forks
open scoped Classical
open Cluster Parts
universe u
variable {V : Type u} {G H J : SimpleGraph V} {w : V → V → ℕ}
variable {n m : ℕ} {a b c d e f i : Fin n} {S : Ring G n} {Y : Ring G m} {x y : V}

theorem Branch.inside {t : H.ConnectedComponent} (z : t.supp) (h : Branch H z.val) :
    Branch t.toSimpleGraph z := by
  obtain ⟨a,b,c,u,v,r,ab,ac,bc⟩ := h
  exact ⟨⟨a,t.mem_supp_of_adj_mem_supp z.property u⟩,
    ⟨b,t.mem_supp_of_adj_mem_supp z.property v⟩,
    ⟨c,t.mem_supp_of_adj_mem_supp z.property r⟩,u,v,r,
    fun e => ab (congrArg Subtype.val e),fun e => ac (congrArg Subtype.val e),
    fun e => bc (congrArg Subtype.val e)⟩

def embed (t : H.ConnectedComponent) (Z : Ring t.toSimpleGraph m) : Ring H m :=
  ⟨Z.three,fun i => (Z.v i).val,fun _ _ h => Z.inj (Subtype.ext h),fun i => Z.adj i⟩

def inside (t : H.ConnectedComponent) (U : Set V) : Set t.supp :=
  {x | x.val ∈ U}

theorem Seam.restrict {t : H.ConnectedComponent} {U : Set V}
    (h : Seam H w U) (inT : ∀ v ∈ U, v ∈ H.support → v ∈ t.supp) :
    Seam t.toSimpleGraph (weight t w) (inside t U) := by
  obtain ⟨l,P,lo,cap,vals,a,b,force⟩ := h
  have each (j) : P.v j ∈ t.supp := inT _ (vals j) (point_active P lo j)
  let R : Chain t.toSimpleGraph l :=
    ⟨fun j => ⟨P.v j,each j⟩,fun _ _ eq => P.inj (congrArg Subtype.val eq),fun j => P.adj j⟩
  refine ⟨l,R,lo,cap,vals,Branch.inside _ a,Branch.inside _ b,?_⟩
  intro m Z small j atZ k
  obtain ⟨s,hs⟩ := atZ
  have mem : P.v j ∈ (embed t Z).vertices := ⟨s,congrArg Subtype.val hs⟩
  obtain ⟨r,_,⟨e,f⟩|⟨e,f⟩⟩ := force m (embed t Z) small j mem k
  · exact ⟨r,Finset.mem_univ _,.inl ⟨Subtype.ext e,Subtype.ext f⟩⟩
  · exact ⟨r,Finset.mem_univ _,.inr ⟨Subtype.ext e,Subtype.ext f⟩⟩

theorem belongs {t : H.ConnectedComponent} (a : x ∈ t.supp) (r : H.Reachable x y) :
    y ∈ t.supp := by
  rw [reachable_iff_reflTransGen] at r
  induction r with
  | refl => exact a
  | tail _ e h => exact t.mem_supp_of_adj_mem_supp h e

section
variable [Fintype V] [DecidableRel G.Adj] (sub : ∀ v, G.degree v ≤ 3)
    (hw : Weights w) (ha : Avoids G w) (sm : S.mass w ≤ 16)
include sub hw ha sm

theorem paired_seam (le : H ≤ G) (high : High H w 16) (clear : Clear S w i)
    (gone : ¬ H.Adj (S.v i) (S.v (nxt i))) (p : PairedVisit S (shortPart H w 32) w a b c d)
    (t : (shortPart H w 32).ConnectedComponent) (act : active t)
    (hit : (S.vertices ∩ t.supp).Nonempty) :
    Seam t.toSimpleGraph (weight t w) (inside t S.vertices) := by
  let C := shortPart H w 32
  have lower := shortPart_le H w 32
  have s := p.seam sub hw ha sm (lower.trans le)
    (fun _ Y => high (Y.up lower)) clear (fun h => gone (lower h))
  have toB (k : Fin n) (inC : S.v k ∈ C.support) : C.Reachable (S.v k) (S.v b) := by
    obtain ⟨e,f,v,lt⟩ := visits sub hw ha sm le high clear gone k inC
    rcases p.only sub hw ha sm v.short with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact visit_reach v lt p.1.next.le
    · exact visit_reach v lt (by simp)
  obtain ⟨_,⟨j,rfl⟩,hj⟩ := hit
  have h := toB j ((supported hj).mpr act)
  apply s.restrict
  rintro _ ⟨k,rfl⟩ a
  exact belongs hj (h.trans (toB k a).symm)

omit sm in
theorem contacts_seam {D : Selection G w} (ok : Sound D)
    (t : (shortPart D.result w 32).ConnectedComponent) (act : active t)
    (T : Mark G w) (crowd : T ∈ crowded (shortPart D.result w 32) G w)
    (hit : (T.val ∩ t.supp).Nonempty) :
    Seam t.toSimpleGraph (weight t w) (inside t T.val) := by
  obtain ⟨n,S,i,h,s,clear,z⟩ := ok T
  have gone : ¬ D.result.Adj (S.v i) (S.v (nxt i)) := by
    intro e
    apply (deleteEdges_adj.mp e).2
    have := D.cuts_mem T
    rw [Selection.pair,z] at this
    exact this
  have many := (Finset.mem_filter.mp crowd).2
  rw [unused,← s] at many
  have le := (D.keeps hw).sub
  have high := D.high hw ha
  obtain ⟨a,b,c,d,p⟩ := crowded_pair sub hw ha h le high clear gone many
  rw [← s] at hit ⊢
  exact paired_seam sub hw ha h le high clear gone p t act hit

end

/-- An abstract upper bound on the number of disjoint contact segments
in one graph. Only the graph and its weights are involved. -/
def LocalG (H : SimpleGraph V) (w : V → V → ℕ) : Prop :=
  ∀ {I : Type u} (A : Finset I) (U : I → Set V), (∀ i ∈ A, Seam H w (U i)) →
    (∀ i ∈ A, ∀ j ∈ A, i ≠ j → Disjoint (U i) (U j)) →
    17 * (size H + 1 - Nat.card V) + 6*A.card ≤ 3 * Nat.card V

theorem middle_local [Fintype V] [DecidableRel G.Adj] (sub : ∀ v, G.degree v ≤ 3)
    (hw : Weights w) (ha : Avoids G w) {D : Selection G w} (ok : Sound D)
    (t : (shortPart D.result w 32).ConnectedComponent) (act : active t)
    (bound : LocalG t.toSimpleGraph (weight t w)) :
    17 * rank t + 6 * contacts G w t ≤ 3 * order t := by
  let A := (crowded (shortPart D.result w 32) G w).filter (fun T => (T.val ∩ t.supp).Nonempty)
  refine bound A (fun T => inside t T.val) ?_ ?_
  · intro i hi
    obtain ⟨a,b⟩ := Finset.mem_filter.mp hi
    exact contacts_seam sub hw ha ok t act i a b
  · intro i _ j _ ne
    exact Set.disjoint_left.mpr (fun _ h k =>
      Set.disjoint_left.mp (Mark.disjoint sub hw ha ne) h k)

#print axioms Hobbs.Forks.middle_local
end Hobbs.Forks
end FileFInside

-- Hobbs.R2.Local
section FileLocal
/-! Reduction at all orders to two local inequalities on connected graphs.
All structures below are properties of a single finite weighted graph. -/
open SimpleGraph
namespace Hobbs.Local
open Cluster Parts Forks
open scoped Classical
universe u
variable {V : Type u} {G H : SimpleGraph V} {w : V → V → ℕ} {p k : ℕ}

noncomputable def excess (G : SimpleGraph V) := size G + 1 - Nat.card V

structure Piece (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (w : V → V → ℕ) (p : ℕ) : Prop where
  sub : ∀ v, G.degree v ≤ 3
  weighted : Weights w
  connected : G.Connected
  exists_edge : G.support.Nonempty
  covered : G ≤ shortPart G w (2*p)
  built : Built G w p G
  paired : Paired G w p
  spectrum : ∀ ⦃n⦄ (Y : Ring G n), (p < Y.mass w ∧ 3*Y.mass w < 4*p ∧ Y.mass w + n < 2*p)
    ∨ (2*p < Y.mass w ∧ 3*Y.mass w < 8*p)

section
variable [Fintype V] [DecidableRel G.Adj]

theorem degree_model (sub : ∀ v, G.degree v ≤ 3) (le : H ≤ G)
    (t : H.ConnectedComponent) [DecidableRel t.toSimpleGraph.Adj]
    (v : t.supp) : t.toSimpleGraph.degree v ≤ 3 := by
  rw [← card_neighborFinset_eq_degree]
  refine le_trans ?_ (sub v.val)
  rw [← card_neighborFinset_eq_degree]
  apply Finset.card_le_card_of_injOn Subtype.val
  · intro x hx
    exact (mem_neighborFinset ..).mpr (le ((mem_neighborFinset t.toSimpleGraph v x).mp hx))
  · exact Subtype.val_injective.injOn

theorem of_component (sub : ∀ v, G.degree v ≤ 3)
    (hw : Weights w) (ha : Avoids G w) (hk : 3 ≤ k)
    (keep : Keeps G H w) (high : High H w (2^k))
    (t : (shortPart H w (2*(2^k))).ConnectedComponent)
    [DecidableRel t.toSimpleGraph.Adj] (act : active t) :
    Piece t.toSimpleGraph (weight t w) (2^k) := by
  classical
  have deg := degree_model sub ((shortPart_le ..).trans keep.sub) t
  have wt : Weights (weight t w) :=
    ⟨fun x y => hw.symm x.val y.val,fun x y => hw.cases x.val y.val⟩
  have con := t.connected_toSimpleGraph
  have non : t.toSimpleGraph.support.Nonempty := by
    obtain ⟨n,Y,_⟩ := contains_ring act
    exact ⟨_,(Y.adj ⟨0,by have := Y.three; omega⟩).mem_support_left⟩
  have full : t.toSimpleGraph ≤ shortPart t.toSimpleGraph (weight t w) (2*(2^k)) :=
    fun _ _ e => Parts.covered t e
  have spec ⦃n⦄ (Y : Ring t.toSimpleGraph n) :=
    Parts.spectrum (t := t) hw (keep.avoids ha) high hk rfl Y (by
      have cap := kept_ring sub hw ha hk keep high (embed t Y)
      change 3*Y.mass (weight t w) < 8*2^k at cap
      omega)
  have gapG : Gaps t.toSimpleGraph (weight t w) (2^k) := by
    constructor <;> intro n Y l <;> have := spec Y <;> omega
  obtain ⟨b,d⟩ := build_connected deg wt gapG full con non
  exact ⟨deg,wt,con,non,full,b,d,spec⟩

theorem Piece.high (u : Piece G w p) : High G w p := by
  intro n Y
  have := u.spectrum Y
  omega

theorem Piece.middle (u : Piece G w 16) {n : ℕ} (Y : Ring G n) :
    (17 ≤ Y.mass w ∧ Y.mass w ≤ 20 ∧ Y.mass w+n ≤ 31) ∨
    (33 ≤ Y.mass w ∧ Y.mass w ≤ 42) := by
  have := u.spectrum Y
  have := Y.mass_bounds w u.weighted
  omega
end

/-- The two remaining local graph inequalities, with no assumptions on
enumeration, embeddings or certificates. -/
def Middle : Prop :=
  ∀ {X : Type u} [Fintype X] (F : SimpleGraph X) [DecidableRel F.Adj] (w : X → X → ℕ),
    Piece F w 16 → LocalG F w

def Large : Prop :=
  ∀ {X : Type u} [Fintype X] (F : SimpleGraph X) [DecidableRel F.Adj] (w : X → X → ℕ),
    ∀ k : ℕ, 5 ≤ k → Piece F w (2^k) → (2^k+2) * excess F ≤ 4 * size F

theorem opening [Fintype V] [DecidableRel G.Adj] (mid : Middle.{u})
    (cubic : ∀ v, G.degree v = 3) (hw : Weights w) (ha : Avoids G w) :
    Initial G w := by
  classical
  have sub := fun x => (cubic x).le
  obtain ⟨D,ok⟩ := Forks.select sub hw ha
  refine Initial.of_estimates sub hw ha (Expansion.few_marks cubic hw ha)
    (Parts.middle sub hw ha D ?_)
  intro t act
  have info := of_component sub hw ha (k := 4) (by decide) (D.keeps hw) (D.high hw ha) t act
  exact middle_local sub hw ha ok t act (mid _ _ info)

theorem later [Fintype V] [DecidableRel G.Adj] (large : Large.{u})
    (sub : ∀ v, G.degree v ≤ 3) (hw : Weights w) (ha : Avoids G w)
    (hk : 5 ≤ k) (keep : Keeps G H w) (high : High H w (2^k)) :
    Step H w k := by
  classical
  apply Step.of_estimate
  apply Parts.large hk hw (keep.avoids ha)
  rw [show 2^(k+1) = 2*(2^k) by rw [pow_succ,Nat.mul_comm]]
  intro t act
  exact large _ _ k hk (of_component sub hw ha (by omega) keep high t act)

/-- This implication leaves only the component inequalities G and H. -/
theorem of_local (mid : Middle.{u}) (large : Large.{u}) : Statement.{u} := by
  classical
  intro V _ _ G _ hd hf
  by_contra hc
  obtain ⟨_,cubic,ha,h⟩ := reduction hd hf hc
  rcases h with h | ⟨k,H,hk,keep,high,fail⟩
  · exact h (opening mid cubic Tri.weights ha)
  · exact fail (later large (fun v => (cubic v).le) Tri.weights ha hk keep high)

#print axioms Hobbs.Local.of_local
end Hobbs.Local
end FileLocal

-- Hobbs.R2.GSegment
section FileGSegment
/-! Real, oriented segments in the weighted ambient graph. Their list of
internal vertices and list of edges will be used for exact accounting. -/
open SimpleGraph
namespace Hobbs.MiddleGraph
universe u
variable {V : Type u} {G H : SimpleGraph V} {w : V → V → ℕ}

structure Segment (G : SimpleGraph V) where
  a : V
  b : V
  walk : G.Walk a b
  simple : walk.IsPath
  ne : a ≠ b

namespace Segment
variable (S : Segment G)

def body := S.walk.support.tail.dropLast
def edges := S.walk.edges
def cost (w : V → V → ℕ) := route w S.walk
def count := S.walk.length

theorem support : S.walk.support = S.a :: (S.body ++ [S.b]) := by
  rcases S with ⟨a,b,P,_,ne⟩
  change P.support = a :: (P.support.tail.dropLast ++ [b])
  cases P with
  | nil => exact (ne rfl).elim
  | cons e P => simp only [Walk.support_cons,List.tail_cons,Walk.dropLast_support_concat]

theorem nodup : (S.a :: (S.body ++ [S.b])).Nodup := by
  rw [← S.support]
  exact S.simple.support_nodup

theorem body_ne {x : V} (h : x ∈ S.body) : x ≠ S.a ∧ x ≠ S.b := by
  have k := S.nodup
  rw [List.nodup_cons,List.nodup_append'] at k
  refine ⟨fun e => k.1 (List.mem_append_left _ (e ▸ h)),?_⟩
  exact fun e => k.2.2.2 h (by simp [e])

theorem length : S.body.length + 1 = S.count := by
  have h := congrArg List.length S.support
  simp only [Walk.length_support,List.length_cons,List.length_append] at h
  exact Nat.succ.inj h.symm

theorem edge_count : S.edges.length = S.count := by simp [edges,count]

theorem bounds (hw : Weights w) :
    1 ≤ S.cost w ∧ (S.cost w + 1)/2 ≤ S.count ∧ S.count ≤ S.cost w := by
  have h : S.count ≤ S.cost w ∧ S.cost w ≤ 2*S.count := route_bounds hw S.walk
  have := S.length
  omega

theorem split (w : V → V → ℕ) (x : V) (hx : x ∈ S.body) :
    ∃ A B : Segment G, A.a = S.a ∧ A.b = x ∧ B.a = x ∧ B.b = S.b ∧
      S.body = A.body ++ x :: B.body ∧ S.edges = A.edges ++ B.edges ∧
      S.cost w = A.cost w + B.cost w := by
  obtain ⟨xa,xb⟩ := S.body_ne hx
  have mem : x ∈ S.walk.support := by rw [S.support]; simp [hx]
  obtain ⟨P,Q,hP,hQ,e⟩ := S.simple.mem_support_iff_exists_append.mp mem
  let A : Segment G := ⟨_,_,P,hP,xa.symm⟩
  let B : Segment G := ⟨_,_,Q,hQ,xb⟩
  refine ⟨A,B,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have h := S.support
    have a : P.support = S.a :: (A.body ++ [x]) := A.support
    have b : Q.support = x :: (B.body ++ [S.b]) := B.support
    rw [e,Walk.support_append,a,b] at h
    simp only [List.tail_cons,List.cons_append,List.append_assoc,List.nil_append,
      List.cons.injEq,true_and] at h
    apply List.append_cancel_right (bs := [S.b])
    simpa only [List.append_assoc,List.cons_append] using h.symm
  · unfold edges
    rw [e,Walk.edges_append]
  · unfold cost
    rw [e,route_append]

end Segment

variable {L : List V} {S : List (Segment G)}

def verts (L : List V) (S : List (Segment G)) := L ++ S.flatMap Segment.body
def allEdges (S : List (Segment G)) := S.flatMap Segment.edges

structure Model (H : SimpleGraph V) (L : List V) (S : List (Segment G)) : Prop where
  ends : ∀ P ∈ S, P.a ∈ L ∧ P.b ∈ L
  distinct : (verts L S).Nodup
  simple : (allEdges S).Nodup
  vertices : ∀ x, x ∈ H.support ↔ x ∈ verts L S
  edges : ∀ x y, H.Adj x y ↔ s(x,y) ∈ allEdges S

def Saturated (G H : SimpleGraph V) (L : List V) : Prop :=
  ∀ x ∈ L, ∀ y, G.Adj x y → H.Adj x y

def row [DecidableEq V] (L : List V) (w : V → V → ℕ) (P : Segment G) : Row :=
  (L.idxOf P.a, L.idxOf P.b, P.cost w)

def table [DecidableEq V] (L : List V) (S : List (Segment G)) (w : V → V → ℕ) : Table :=
  S.map (row L w)

theorem list_lengths (S : List (Segment G)) :
    (S.flatMap Segment.body).length + S.length = (allEdges S).length := by
  unfold allEdges
  induction S with
  | nil => simp
  | cons P S ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,P.edge_count]
    have := P.length
    omega

theorem real_bound [DecidableEq V] (L : List V) (S : List (Segment G)) (hw : Weights w) :
    lowerEdges (table L S w) ≤ (allEdges S).length := by
  unfold allEdges lowerEdges table
  induction S with
  | nil => simp
  | cons P S ih =>
    simp only [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons,P.edge_count]
    exact Nat.add_le_add (P.bounds hw).2.1 ih

end Hobbs.MiddleGraph
end FileGSegment

-- Hobbs.R2.GCut
section FileGCut
/-! One real interior vertex gives an allowed integer cut of one specified
row, with the same row order and total weight. Parallel rows are retained. -/
open SimpleGraph
namespace Hobbs.MiddleGraph
universe u
variable {V : Type u} {G H : SimpleGraph V} {w : V → V → ℕ}
variable {L : List V} {S : List (Segment G)} {x : V}

theorem cut_position (A B : Table) (s : Row) (k d : ℕ) (pos : 0 < d) (lt : d < s.2.2) :
    Cut (A ++ s::B) (A ++ cutRow k d s ++ B) k := by
  refine ⟨A.length,d,⟨by simp,pos,?_⟩,?_⟩
  · rw [List.getElem?_append_right le_rfl,Nat.sub_self]
    exact lt
  · unfold cutAt
    rw [List.getElem?_append_right le_rfl,Nat.sub_self,List.take_left,List.drop_length_add_append]
    rfl

theorem Model.cut [DecidableEq V] (M : Model H L S) (hw : Weights w)
    (active : x ∈ H.support) (fresh : x ∉ L) :
    ∃ U : List (Segment G), Model H (L ++ [x]) U ∧ U.length = S.length+1 ∧
      Cut (table L S w) (table (L ++ [x]) U w) L.length := by
  have hx := (M.vertices _).mp active
  unfold verts at hx
  obtain ⟨P,mem,body⟩ := List.mem_flatMap.mp ((List.mem_append.mp hx).resolve_left fresh)
  obtain ⟨A,B,rfl⟩ := List.append_of_mem mem
  obtain ⟨U,V',ua,ub,va,vb,cut,ed,cost⟩ := P.split w x body
  have ends := M.ends P (by simp)
  have perms : (verts L (A ++ P::B)).Perm (verts (L ++ [x]) (A ++ U::V'::B)) := by
    have q := List.perm_middle (a := x) (l₁ := A.flatMap Segment.body ++ U.body)
      (l₂ := V'.body ++ B.flatMap Segment.body)
    simpa [verts,cut,List.append_assoc] using q.append_left L
  have eq : allEdges (A ++ P::B) = allEdges (A ++ U::V'::B) := by
    simp [allEdges,ed,List.append_assoc]
  refine ⟨A ++ U::V'::B,⟨?_,perms.nodup_iff.mp M.distinct,eq ▸ M.simple,?_,?_⟩,
    by simp; omega,?_⟩
  · intro R h
    simp only [List.mem_append,List.mem_cons] at h
    rcases h with a | rfl | rfl | b
    · obtain ⟨a,b⟩ := M.ends R (List.mem_append_left _ a)
      exact ⟨List.mem_append_left _ a,List.mem_append_left _ b⟩
    · rw [ua,ub]
      exact ⟨List.mem_append_left _ ends.1,by simp⟩
    · rw [va,vb]
      exact ⟨by simp,List.mem_append_left _ ends.2⟩
    · obtain ⟨a,b⟩ := M.ends R (by simp [b])
      exact ⟨List.mem_append_left _ a,List.mem_append_left _ b⟩
  · exact fun y => (M.vertices y).trans perms.mem_iff
  · intro y z
    rw [← eq]
    exact M.edges _ _
  · have same (T : List (Segment G)) (sub : T ⊆ A ++ P::B) :
        T.map (row (L ++ [x]) w) = T.map (row L w) := by
      apply List.map_congr_left
      intro R h
      obtain ⟨a,b⟩ := M.ends R (sub h)
      simp [row,List.idxOf_append_of_mem a,List.idxOf_append_of_mem b]
    have u := same A (fun _ h => List.mem_append_left _ h)
    have v := same B (fun _ h => List.mem_append_right _ (List.mem_cons_of_mem _ h))
    have ix : (L ++ [x]).idxOf x = L.length := by
      rw [List.idxOf_append_of_notMem fresh]
      simp
    have a : row (L ++ [x]) w U = (L.idxOf P.a,L.length,U.cost w) := by
      unfold row
      rw [ua,ub,List.idxOf_append_of_mem ends.1,ix]
    have b : row (L ++ [x]) w V' = (L.length,L.idxOf P.b,V'.cost w) := by
      unfold row
      rw [va,vb,List.idxOf_append_of_mem ends.2,ix]
    have pos := (U.bounds hw).1
    have pos' := (V'.bounds hw).1
    have k := cut_position (A.map (row L w)) (B.map (row L w)) (row L w P)
      L.length (U.cost w) pos (show U.cost w < P.cost w by omega)
    have d : P.cost w - U.cost w = V'.cost w := by omega
    simp only [table,List.map_append,List.map_cons,u,v,a,b]
    simpa only [cutRow,row,d,List.append_assoc,List.cons_append,List.nil_append] using k

theorem Model.two_cuts [DecidableEq V] (M : Model H L S) (hw : Weights w)
    {y : V} (a : x ∈ H.support) (b : y ∈ H.support) (ne : x ≠ y) (f : x ∉ L) (g : y ∉ L) :
    ∃ U : List (Segment G), ∃ A : Table, Model H (L ++ [x,y]) U ∧ U.length = S.length+2 ∧
      Cut (table L S w) A L.length ∧ Cut A (table (L ++ [x,y]) U w) (L.length+1) := by
  obtain ⟨U,m,k,c⟩ := M.cut hw a f
  obtain ⟨T,h,l,d⟩ := m.cut hw b (by simp [g,Ne.symm ne])
  refine ⟨T,_,by simpa using h,by omega,c,?_⟩
  simpa using d

end Hobbs.MiddleGraph
end FileGCut

-- Hobbs.R2.GArc
section FileGArc
/-! Realizations of oriented arcs, including the one-edge case. -/
open SimpleGraph
namespace Hobbs.MiddleGraph
universe u
variable {V : Type u} {G H : SimpleGraph V} {w : V → V → ℕ}
variable {n m : ℕ} {D : Ring G n} {i j : Fin n}

theorem materialize (P : Chain G m) :
    ∃ A : G.Walk P.start P.finish,
      A.support = List.ofFn P.v ∧
      A.edges = List.ofFn (fun s : Fin m => s(P.v s.castSucc,P.v s.succ)) ∧
      ∀ w, route w A = P.cost w := by
  induction m with
  | zero =>
    refine ⟨.nil,?_,?_,?_⟩
    · rw [List.ofFn_succ,List.ofFn_zero]; rfl
    · rw [List.ofFn_zero]; rfl
    · intro w
      change route w (Walk.nil : G.Walk P.start P.start) = _
      simp [Chain.cost]
  | succ m ih =>
    obtain ⟨A,vert,edges,cost⟩ := ih P.tail
    have step : G.Adj P.start P.tail.start := P.adj 0
    refine ⟨.cons step A,?_,?_,?_⟩
    · exact (Walk.support_cons step A).trans (by rw [vert,List.ofFn_succ (f := P.v)]; rfl)
    · refine (Walk.edges_cons step A).trans ?_
      rw [edges,List.ofFn_succ (n := m)]
      rfl
    · intro w
      exact (Chop.cost_cons w step A).trans (by rw [cost,P.cost_tail])

theorem materialize_at (P : Chain G m) {x y} (a : P.start = x) (b : P.finish = y) :
    ∃ A : G.Walk x y,
      A.support = List.ofFn P.v ∧
      A.edges = List.ofFn (fun s : Fin m => s(P.v s.castSucc,P.v s.succ)) ∧
      ∀ w, route w A = P.cost w := by
  subst x y
  exact materialize P

theorem arc_walk (D : Ring G n) (i j : Fin n) :
    ∃ A : G.Walk (D.v i) (D.v j), A.IsPath ∧
      (∀ v, v ∈ A.support ↔ ∃ t, gap i t ≤ gap i j ∧ D.v t = v) ∧
      (∀ e, e ∈ A.edges ↔ ∃ t ∈ arcSet i j, s(D.v t,D.v (nxt t)) = e) ∧
      (∀ w, route w A = D.arc w i j) := by
  let P := D.path i j
  obtain ⟨B,s,e,h⟩ := materialize_at P (D.path_first i j) (D.path_last i j)
  refine ⟨B,Walk.IsPath.mk' (by rw [s]; exact List.nodup_ofFn_ofInjective P.inj),?_,?_,?_⟩
  · intro v
    rw [s,List.mem_ofFn]
    constructor
    · rintro ⟨t,rfl⟩
      exact ⟨seg i j t,by rw [gap_seg]; omega,rfl⟩
    · rintro ⟨t,l,rfl⟩
      let a : Fin (gap i j + 1) := ⟨gap i t,by omega⟩
      have eq : seg i j a = t := gap_injective i (by rw [gap_seg])
      exact ⟨a,congrArg D.v eq⟩
  · intro a
    rw [e,List.mem_ofFn]
    have edge (t : Fin (gap i j)) :
        s(P.v t.castSucc,P.v t.succ) = s(D.v (seg i j t.castSucc),D.v (nxt (seg i j t.castSucc))) := by
      change s(D.v (seg i j t.castSucc),D.v (seg i j t.succ)) = _
      rw [Cluster.next_seg]
    constructor
    · rintro ⟨t,rfl⟩
      exact ⟨seg i j t.castSucc,mem_arcSet.mpr (by rw [gap_seg]; exact t.isLt),(edge t).symm⟩
    · rintro ⟨t,l,rfl⟩
      let a : Fin (gap i j) := ⟨gap i t,mem_arcSet.mp l⟩
      have eq : seg i j a.castSucc = t := gap_injective i (by rw [gap_seg]; rfl)
      exact ⟨a,by rw [edge,eq]⟩
  · intro w
    exact (h w).trans (D.path_cost i j w)

structure Arc (D : Ring G n) (i j : Fin n) (A : Segment G) : Prop where
  left : A.a = D.v i
  right : A.b = D.v j
  body : ∀ v, v ∈ A.body ↔ ∃ t, 0 < gap i t ∧ gap i t < gap i j ∧ D.v t = v
  edges : ∀ e, e ∈ A.edges ↔ ∃ t ∈ arcSet i j, s(D.v t,D.v (nxt t)) = e
  cost : ∀ w, A.cost w = D.arc w i j

theorem arc_exists (D : Ring G n) (ne : i ≠ j) : ∃ A : Segment G, Arc D i j A := by
  obtain ⟨P,hP,vertices,edges,cost⟩ := arc_walk D i j
  let A : Segment G := ⟨D.v i,D.v j,P,hP,D.inj.ne ne⟩
  refine ⟨A,rfl,rfl,?_,edges,cost⟩
  intro v
  have verts := vertices v
  change v ∈ A.walk.support ↔ _ at verts
  rw [A.support,List.mem_cons,List.mem_append,List.mem_singleton] at verts
  constructor
  · intro g
    obtain ⟨t,l,k⟩ := verts.mp (.inr (.inl g))
    obtain ⟨a,b⟩ := A.body_ne g
    have ti : i ≠ t := fun e => a (k.symm.trans (congrArg D.v e.symm))
    have tj : t ≠ j := fun e => b (k.symm.trans (congrArg D.v e))
    exact ⟨t,gap_pos ti,lt_of_le_of_ne l ((gap_injective i).ne tj),k⟩
  · rintro ⟨t,lo,hi,k⟩
    rcases verts.mpr ⟨t,hi.le,k⟩ with g | g | g
    · have eq : t = i := D.inj (k.trans g)
      subst t; simp at lo
    · exact g
    · have eq : t = j := D.inj (k.trans g)
      subst t; omega

theorem Arc.adj {A : Segment G} (a : Arc D i j A) (x y : V) :
    (Cluster.part D (arcSet i j)).Adj x y ↔ s(x,y) ∈ A.edges := by
  rw [a.edges]
  simp only [Sym2.eq_iff]
  rfl

theorem Arc.nodup {A : Segment G} (_ : Arc D i j A) : A.edges.Nodup :=
  A.simple.isTrail.edges_nodup

theorem Arc.disjoint {A B : Segment G} (a : Arc D i j A) (b : Arc D j i B) :
    A.edges.Disjoint B.edges := by
  intro e h f
  obtain ⟨x,hx,rfl⟩ := (a.edges e).mp h
  obtain ⟨y,hy,eq⟩ := (b.edges _).mp f
  have same := Cluster.on_unique (Y := D) (a := x) (b := y)
    (x := D.v x) (y := D.v (nxt x)) (.inl ⟨rfl,rfl⟩) (Sym2.eq_iff.mp eq)
  have ne : i ≠ j := fun h => A.ne (a.left.trans ((congrArg D.v h).trans a.right.symm))
  subst y
  exact (gap_compl ne x).mp (mem_arcSet.mp hy) (mem_arcSet.mp hx)

end Hobbs.MiddleGraph
end FileGArc

-- Hobbs.R2.GTheta
section FileGTheta
/-! The first cut of a ring. Its two complementary arcs are oriented from
the first ear endpoint to the second, so the third row is the ear itself. -/
open SimpleGraph
namespace Hobbs.MiddleGraph
universe u
variable {V : Type u} {G H : SimpleGraph V} {w : V → V → ℕ}
variable {n : ℕ} {D : Ring G n} {i j : Fin n} {A B : Segment G}

def Segment.rev (A : Segment G) : Segment G :=
  ⟨_,_,A.walk.reverse,A.simple.reverse,A.ne.symm⟩

theorem Segment.cost_rev (hw : Weights w) (A : Segment G) : A.rev.cost w = A.cost w :=
  route_reverse hw A.walk

theorem Segment.body_rev (A : Segment G) : A.rev.body = A.body.reverse := by
  have h := A.rev.support
  change A.walk.reverse.support = A.b :: (A.rev.body ++ [A.a]) at h
  rw [Walk.support_reverse,A.support] at h
  simp at h
  exact h.symm

theorem Segment.edges_rev (A : Segment G) : A.rev.edges = A.edges.reverse :=
  A.walk.edges_reverse

theorem Segment.body_nodup (A : Segment G) : A.body.Nodup := by
  exact (List.nodup_append'.mp A.nodup.of_cons).1

theorem Arc.vertex_disjoint (a : Arc D i j A) (b : Arc D j i B) :
    A.body.Disjoint B.body := by
  intro v hv hv'
  obtain ⟨t,l,k,rfl⟩ := (a.body v).mp hv
  obtain ⟨s,u,h,e⟩ := (b.body (D.v t)).mp hv'
  have ne : i ≠ j := fun g => A.ne (a.left.trans ((congrArg D.v g).trans a.right.symm))
  rw [D.inj e] at h
  exact (gap_compl ne _).mp h k

theorem Arc.no_ends (a : Arc D i j A) {v : V} (hv : v ∈ A.body) :
    v ≠ D.v i ∧ v ≠ D.v j := by
  rw [← a.left,← a.right]
  exact A.body_ne hv

theorem Arc.model (a : Arc D i j A) (b : Arc D j i B) :
    Model (Cluster.trace D) [D.v i,D.v j] [A,B.rev] := by
  have ne : D.v i ≠ D.v j := fun g => A.ne (a.left.trans (g.trans a.right.symm))
  have ij : i ≠ j := fun h => ne (congrArg D.v h)
  constructor
  · intro P h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · simp [a.left,a.right]
    · simp [Segment.rev,b.left,b.right]
  · have d : A.body.Disjoint B.body.reverse :=
      fun _ x y => a.vertex_disjoint b x (List.mem_reverse.mp y)
    have nd : (A.body ++ B.body.reverse).Nodup :=
      List.nodup_append'.mpr ⟨A.body_nodup,List.nodup_reverse.mpr B.body_nodup,d⟩
    have ni : D.v i ∉ A.body ++ B.body.reverse := by
      intro h
      rcases List.mem_append.mp h with h | h
      · exact (a.no_ends h).1 rfl
      · exact (b.no_ends (List.mem_reverse.mp h)).2 rfl
    have nj : D.v j ∉ A.body ++ B.body.reverse := by
      intro h
      rcases List.mem_append.mp h with h | h
      · exact (a.no_ends h).2 rfl
      · exact (b.no_ends (List.mem_reverse.mp h)).1 rfl
    simp only [verts,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,
      List.nil_append,Segment.body_rev,List.nodup_cons]
    exact ⟨by simp [ne,ni],nj,nd⟩
  · simp only [allEdges,List.flatMap_cons,List.flatMap_nil,List.append_nil,Segment.edges_rev]
    exact List.nodup_append'.mpr ⟨a.nodup,List.nodup_reverse.mpr b.nodup,
      fun _ x y => a.disjoint b x (List.mem_reverse.mp y)⟩
  · intro x
    rw [Cluster.trace_support]
    simp only [verts,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mem_append,
      Segment.body_rev,List.mem_reverse,List.mem_cons,List.not_mem_nil,or_false]
    constructor
    · rintro ⟨t,rfl⟩
      by_cases ti : t = i
      · exact .inl (.inl (congrArg D.v ti))
      by_cases tj : t = j
      · exact .inl (.inr (congrArg D.v tj))
      right
      by_cases lt : gap i t < gap i j
      · exact .inl ((a.body _).mpr ⟨t,gap_pos (Ne.symm ti),lt,rfl⟩)
      · exact .inr ((b.body _).mpr ⟨t,gap_pos (Ne.symm tj),(gap_compl ij _).mpr lt,rfl⟩)
    · rintro ((rfl | rfl) | ha | hb)
      · exact D.vertex _
      · exact D.vertex _
      · obtain ⟨t,_,_,k⟩ := (a.body _).mp ha
        exact ⟨t,k⟩
      · obtain ⟨t,_,_,k⟩ := (b.body _).mp hb
        exact ⟨t,k⟩
  · intro x y
    simp only [allEdges,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mem_append,
      Segment.edges_rev,List.mem_reverse,← a.adj,← b.adj]
    constructor
    · rintro ⟨t,_,u⟩
      by_cases lt : gap i t < gap i j
      · exact .inl ⟨t,mem_arcSet.mpr lt,u⟩
      · exact .inr ⟨t,mem_arcSet.mpr ((gap_compl ij _).mpr lt),u⟩
    · rintro (⟨t,_,u⟩ | ⟨t,_,u⟩) <;> exact ⟨t,Finset.mem_univ _,u⟩

theorem cut_ring [DecidableEq V] (hw : Weights w) {x y : V}
    (a : x ∈ (Cluster.trace D).support) (b : y ∈ (Cluster.trace D).support) (ne : x ≠ y) :
    ∃ S : List (Segment G), ∃ l r, Model (Cluster.trace D) [x,y] S ∧ S.length = 2 ∧
      1 ≤ l ∧ 1 ≤ r ∧ l+r = D.mass w ∧ table [x,y] S w = [(0,1,l),(0,1,r)] := by
  rw [Cluster.trace_support] at a b
  obtain ⟨i,rfl⟩ := a
  obtain ⟨j,rfl⟩ := b
  have ij : i ≠ j := fun h => ne (congrArg D.v h)
  obtain ⟨A,ha⟩ := arc_exists D ij
  obtain ⟨B,hb⟩ := arc_exists D ij.symm
  refine ⟨[A,B.rev],A.cost w,B.cost w,ha.model hb,rfl,(A.bounds hw).1,(B.bounds hw).1,?_,?_⟩
  · rw [ha.cost,hb.cost,D.arc_add w ij]
  · have ra : B.rev.a = D.v i := hb.right
    have rb : B.rev.b = D.v j := hb.left
    simp [table,row,ha.left,ha.right,ra,rb,Segment.cost_rev hw,List.idxOf_cons_ne _ ne]

end Hobbs.MiddleGraph
end FileGTheta

-- Hobbs.R2.GSelect
section FileGSelect
/-! Selecting and orienting actual segments by their row indices. -/
open SimpleGraph
namespace Hobbs.MiddleGraph
universe u
variable {V : Type u} {G H : SimpleGraph V} {w : V → V → ℕ}
variable {L : List V} {S : List (Segment G)} {i j x y : ℕ} {A B : Segment G}

theorem index_mem {α : Type*} {L : List α} {a : α} (h : L[i]? = some a) : a ∈ L := by
  obtain ⟨hi,e⟩ := List.getElem?_eq_some_iff.mp h
  rw [← e]
  exact List.getElem_mem _

theorem index_unique {α : Type*} {L : List α} {a : α} (nd : L.Nodup)
    (h : L[i]? = some a) (g : L[j]? = some a) : i = j := by
  obtain ⟨hi,e⟩ := List.getElem?_eq_some_iff.mp h
  obtain ⟨hj,f⟩ := List.getElem?_eq_some_iff.mp g
  exact (List.nodup_iff_injective_get.mp nd (a₁ := ⟨i,hi⟩) (a₂ := ⟨j,hj⟩)
    (e.trans f.symm)) |> congrArg Fin.val

theorem separated {α β : Type*} {T : List α} {a b : α} (F : α → List β)
    (nd : (T.flatMap F).Nodup) (h : T[i]? = some a) (g : T[j]? = some b) (ne : i ≠ j) :
    (F a).Disjoint (F b) := by
  induction T generalizing i j with
  | nil => simp at h
  | cons p T ih =>
    rw [List.flatMap_cons,List.nodup_append'] at nd
    cases i <;> cases j <;> simp only [List.getElem?_cons_zero,List.getElem?_cons_succ,
      Option.some.injEq] at h g
    · exact (ne rfl).elim
    · subst a
      exact fun _ x y => nd.2.2 x (List.mem_flatMap.mpr ⟨b,index_mem g,y⟩)
    · subst b
      exact fun _ x y => nd.2.2 y (List.mem_flatMap.mpr ⟨a,index_mem h,x⟩)
    · exact ih nd.2.1 h g (by omega)

theorem Model.branch_ne (M : Model H L S) {u : V} (hu : u ∈ L) (a : A ∈ S) :
    u ∉ A.body := by
  have dis := (List.nodup_append'.mp M.distinct).2.2
  exact fun h => dis hu (List.mem_flatMap.mpr ⟨A,a,h⟩)

structure Directed (S : List (Segment G)) (i : ℕ) (B : Segment G) : Prop where
  source : ∃ A, S[i]? = some A ∧ (B = A ∨ B = A.rev)

theorem Directed.body (p : Directed S i B) :
    ∃ A, S[i]? = some A ∧ ∀ v, v ∈ B.body ↔ v ∈ A.body := by
  obtain ⟨A,a,rfl | rfl⟩ := p.source
  · exact ⟨B,a,fun _ => Iff.rfl⟩
  · exact ⟨A,a,fun _ => by rw [Segment.body_rev,List.mem_reverse]⟩

theorem Directed.edges (p : Directed S i B) :
    ∃ A, S[i]? = some A ∧ ∀ v, v ∈ B.edges ↔ v ∈ A.edges := by
  obtain ⟨A,a,rfl | rfl⟩ := p.source
  · exact ⟨B,a,fun _ => Iff.rfl⟩
  · exact ⟨A,a,fun _ => by rw [Segment.edges_rev,List.mem_reverse]⟩

theorem Model.select [DecidableEq V] (M : Model H L S) (hw : Weights w)
    (use : usable (table L S w) i x y) :
    ∃ B : Segment G, Directed S i B ∧ L[x]? = some B.a ∧ L[y]? = some B.b ∧
      B.cost w = weightAt (table L S w) i := by
  obtain ⟨hi,f⟩ := use
  have h : i < S.length := by simpa [table] using hi
  let A := S[i]
  have idx : S[i]? = some A := List.getElem?_eq_getElem h
  have eq : (table L S w)[i]? = some (row L w A) := by
    simp only [table,List.getElem?_map,idx,Option.map_some]
  have k := M.ends A (index_mem idx)
  have pair : (L.idxOf A.a = x ∧ L.idxOf A.b = y) ∨
      (L.idxOf A.a = y ∧ L.idxOf A.b = x) := by
    rw [eq] at f
    exact f
  have cost : weightAt (table L S w) i = A.cost w := by rw [weightAt,eq]; rfl
  rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨A,⟨A,idx,.inl rfl⟩,List.getElem?_idxOf k.1,List.getElem?_idxOf k.2,cost.symm⟩
  · exact ⟨A.rev,⟨A,idx,.inr rfl⟩,List.getElem?_idxOf k.2,List.getElem?_idxOf k.1,
      (A.cost_rev hw).trans cost.symm⟩

end Hobbs.MiddleGraph
end FileGSelect

-- Hobbs.R2.GWalk
section FileGWalk
/-! Realizing closed indexed routes as genuine simple cycles. Distinct
branch indices and distinct row indices are separately essential. -/
open SimpleGraph
namespace Hobbs.MiddleGraph
universe u
variable {V : Type u} {G H : SimpleGraph V} {w : V → V → ℕ}
variable {L : List V} {S : List (Segment G)} {i j x y : ℕ} {A B : Segment G}
variable {I X : List ℕ} {u v z : V}

structure Ride [DecidableEq V] (L : List V) (S : List (Segment G)) (w : V → V → ℕ)
    (I X : List ℕ) {u v : V} (P : G.Walk u v) : Prop where
  trail : P.IsTrail
  distinct : P.support.dropLast.Nodup
  vertices : ∀ a ∈ P.support.dropLast, (∃ i ∈ X, L[i]? = some a) ∨
    ∃ i ∈ I, ∃ C, S[i]? = some C ∧ a ∈ C.body
  edges : ∀ e ∈ P.edges, ∃ i ∈ I, ∃ C, S[i]? = some C ∧ e ∈ C.edges
  selected : ∀ i ∈ I, ∃ C, S[i]? = some C ∧ C.edges ⊆ P.edges
  mass : route w P = massAt (table L S w) I
  length : lowerAt (table L S w) I ≤ P.length
  pos : I ≠ [] → 0 < P.length

theorem Segment.dropped (A : Segment G) : A.walk.support.dropLast = A.a :: A.body := by
  rw [A.support,← List.cons_append,List.dropLast_concat]

theorem Model.ride [DecidableEq V] (M : Model H L S) (hw : Weights w)
    (Xnd : (x::X).Nodup) (Ind : (i::I).Nodup) (d : Directed S i A)
    (ha : L[x]? = some A.a) (cost : A.cost w = weightAt (table L S w) i)
    {P : G.Walk A.b z} (r : Ride L S w I X P) :
    Ride L S w (i::I) (x::X) (A.walk.append P) := by
  have nb := List.nodup_append'.mp M.distinct
  have ma := index_mem ha
  obtain ⟨B,hb,memb⟩ := d.body
  obtain ⟨C,hc,memc⟩ := d.edges
  have ms := index_mem hb
  have dropped : (A.walk.append P).support.dropLast = (A.a :: A.body) ++ P.support.dropLast := by
    rw [Walk.support_append_eq_support_dropLast_append,
      List.dropLast_append_of_ne_nil P.support_ne_nil,A.dropped]
  constructor
  · apply (Walk.isTrail_append ..).mpr
    refine ⟨A.simple.isTrail,r.trail,?_⟩
    intro e h k
    obtain ⟨j,hj,F,hF,g⟩ := r.edges e k
    have ne : i ≠ j := fun eq => Ind.notMem (eq.symm ▸ hj)
    exact separated Segment.edges M.simple hc hF ne ((memc e).mp h) g
  · rw [dropped,List.nodup_append']
    refine ⟨List.nodup_cons.mpr ⟨fun h => A.nodup.notMem (List.mem_append_left _ h),A.body_nodup⟩,r.distinct,?_⟩
    intro a h k
    rcases List.mem_cons.mp h with rfl | h
    · rcases r.vertices _ k with ⟨j,hj,g⟩ | ⟨j,_,F,hF,g⟩
      · exact Xnd.notMem ((index_unique nb.1 ha g).symm ▸ hj)
      · exact M.branch_ne ma (index_mem hF) g
    · have old := (memb a).mp h
      rcases r.vertices a k with ⟨j,_,g⟩ | ⟨j,hj,F,hF,g⟩
      · exact M.branch_ne (index_mem g) ms old
      · have ne : i ≠ j := fun eq => Ind.notMem (eq.symm ▸ hj)
        exact separated Segment.body nb.2.1 hb hF ne old g
  · rw [dropped]
    intro a h
    rcases List.mem_append.mp h with h | h
    · rcases List.mem_cons.mp h with rfl | h
      · exact .inl ⟨x,List.mem_cons_self,ha⟩
      · exact .inr ⟨i,List.mem_cons_self,B,hb,(memb a).mp h⟩
    · rcases r.vertices a h with ⟨j,hj,f⟩ | ⟨j,hj,f⟩
      · exact .inl ⟨j,List.mem_cons_of_mem _ hj,f⟩
      · exact .inr ⟨j,List.mem_cons_of_mem _ hj,f⟩
  · rw [Walk.edges_append]
    intro e h
    rcases List.mem_append.mp h with h | h
    · exact ⟨i,List.mem_cons_self,C,hc,(memc e).mp h⟩
    · obtain ⟨j,hj,f⟩ := r.edges e h
      exact ⟨j,List.mem_cons_of_mem _ hj,f⟩
  · rw [Walk.edges_append]
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact ⟨C,hc, fun e h => List.mem_append_left _ ((memc e).mpr h)⟩
    · obtain ⟨F,hf,s⟩ := r.selected j hj
      exact ⟨F,hf,fun e h => List.mem_append_right _ (s h)⟩
  · rw [route_append,r.mass]
    change A.cost w + _ = _
    rw [cost]
    rfl
  · rw [Walk.length_append]
    have h := (A.bounds hw).2.1
    rw [cost] at h
    exact Nat.add_le_add h r.length
  · intro _
    rw [Walk.length_append]
    have l : A.body.length + 1 = A.walk.length := A.length
    omega

theorem Model.realize [DecidableEq V] (M : Model H L S) (hw : Weights w)
    {root : ℕ} (follow : follows (table L S w) root I X)
    (Ind : I.Nodup) (Xnd : X.Nodup) (first : L[X.head?.getD root]? = some u)
    (last : L[root]? = some v) :
    ∃ P : G.Walk u v, Ride L S w I X P := by
  induction I generalizing X u with
  | nil =>
    cases X with
    | nil =>
      have eq : u = v := Option.some.inj (first.symm.trans last)
      subst u
      exact ⟨.nil,by constructor <;> simp [massAt,lowerAt]⟩
    | cons => simp [follows] at follow
  | cons i I ih =>
    cases X with
    | nil => simp [follows] at follow
    | cons x X =>
      rw [follows] at follow
      obtain ⟨A,d,a,b,c⟩ := M.select hw follow.1
      have eq : u = A.a := Option.some.inj (first.symm.trans a)
      subst u
      obtain ⟨P,r⟩ := ih follow.2 Ind.of_cons Xnd.of_cons b
      exact ⟨_,M.ride hw Xnd Ind d a c r⟩

theorem Model.circuit [DecidableEq V] (M : Model H L S) (hw : Weights w)
    (c : Circuit (table L S w) I) :
    ∃ n, ∃ Y : Ring G n, Y.mass w = massAt (table L S w) I ∧ lowerAt (table L S w) I ≤ n := by
  obtain ⟨nd,x,X,xnd,f⟩ := c
  cases I with
  | nil => simp [follows] at f
  | cons i I =>
    have k := f
    rw [follows] at k
    obtain ⟨_,_,a,_,_⟩ := M.select hw k.1
    obtain ⟨P,r⟩ := M.realize hw f nd xnd a a
    have cyc : P.IsCycle := by
      rw [Walk.isCycle_def]
      refine ⟨r.trail,?_,P.tail_support_perm_dropLast_support.nodup_iff.mpr r.distinct⟩
      intro eq
      have t := r.pos (by simp)
      rw [eq] at t
      simp at t
    exact ⟨_,Ring.ofWalk cyc,(Chop.cost_ofWalk w cyc).trans r.mass,r.length⟩

theorem Model.cycle [DecidableEq V] (M : Model H L S) (hw : Weights w)
    (c : Cycle (table L S w) I) :
    ∃ n, ∃ Y : Ring G n, Y.mass w = massAt (table L S w) I ∧ lowerAt (table L S w) I ≤ n := by
  obtain ⟨J,perm,k⟩ := c
  obtain ⟨n,Y,h,g⟩ := M.circuit hw k
  exact ⟨_,Y,h.trans (perm.map _).sum_eq.symm,le_trans (perm.map _).sum_eq.le g⟩

def Spectrum (G : SimpleGraph V) (w : V → V → ℕ) : Prop :=
  ∀ ⦃n⦄ (Y : Ring G n), admissible (Y.mass w) n

theorem Model.valid [DecidableEq V] (M : Model H L S) (hw : Weights w)
    (s : Spectrum G w) : ValidCycles (table L S w) := by
  intro I c
  obtain ⟨_,Y,h,g⟩ := M.cycle hw c
  have x := s Y
  unfold admissible at *
  omega

end Hobbs.MiddleGraph
end FileGWalk

-- Hobbs.R2.GDecomp
section FileGDecomp
/-! Recovering a segment from a path whose endpoints are numbered
vertices. No ordering hypothesis on the internal points is assumed. -/
open SimpleGraph
namespace Hobbs.MiddleGraph
universe u
variable {V : Type u} {G H : SimpleGraph V} {w : V → V → ℕ}
variable {L : List V} {S : List (Segment G)} {i j : ℕ} {A B : Segment G}
variable {x y z : V}

theorem in_index {α : Type*} {a : α} {T : List α} (h : a ∈ T) : ∃ i : ℕ, T[i]? = some a := by
  classical
  exact ⟨_,List.getElem?_idxOf h⟩

theorem Model.interior_only (M : Model H L S) (d : Directed S i A)
    (h : x ∈ A.body) (e : s(x,y) ∈ allEdges S) : s(x,y) ∈ A.edges := by
  obtain ⟨U,a,body⟩ := d.body
  obtain ⟨W,b,edges⟩ := d.edges
  obtain ⟨P,m,k⟩ := List.mem_flatMap.mp e
  obtain ⟨j,f⟩ := in_index m
  have eq : i = j := by
    by_contra ne
    have hx := (body x).mp h
    have ms := index_mem a
    have th := P.walk.fst_mem_support_of_mem_edges k
    rw [P.support,List.mem_cons,List.mem_append,List.mem_singleton] at th
    rcases th with rfl | l | rfl
    · exact M.branch_ne (M.ends P m).1 ms hx
    · exact separated Segment.body (List.nodup_append'.mp M.distinct).2.1 a f ne hx l
    · exact M.branch_ne (M.ends P m).2 ms hx
  subst j
  have u := Option.some.inj (b.symm.trans f)
  exact (edges _).mpr (u.symm ▸ k)

/-- A simple segment is forced if at each of its vertices preceding the
last, every incident edge of the walk belongs to the segment. -/
theorem forced_prefix (U : G.Walk x y) (P : G.Walk x z) (hu : U.IsPath) (hp : P.IsPath)
    (last : ∀ a ∈ U.support, a ≠ y → a ≠ z)
    (all : ∀ a ∈ U.support, a ≠ y → ∀ b, s(a,b) ∈ P.edges → s(a,b) ∈ U.edges) :
    ∃ R : G.Walk y z, P = U.append R := by
  induction U with
  | nil => exact ⟨P,rfl⟩
  | @cons x u y e U ih =>
    obtain ⟨us,ux⟩ := (Walk.cons_isPath_iff ..).mp hu
    have xy : x ≠ y := fun h => ux (h.symm ▸ U.end_mem_support)
    have root := last x (by simp) xy
    cases P with
    | nil => exact (root rfl).elim
    | @cons _ v _ f P =>
      have chosen := all x (by simp) xy v (by simp)
      have eq : v = u := by
        have a := hu.eq_snd_of_mem_edges chosen
        have b := hu.eq_snd_of_mem_edges (w := u) (by simp)
        exact a.trans b.symm
      subst v
      have p := (Walk.cons_isPath_iff ..).mp hp
      have miss : s(x,u) ∉ P.edges := hp.isTrail.edges_nodup.notMem
      obtain ⟨R,k⟩ := ih P us p.1 (fun a h => last a (by simp [h])) (by
        intro a h n b m
        have t := all a (by simp [h]) n b (by simp [m])
        rw [Walk.edges_cons,List.mem_cons] at t
        exact t.resolve_left (fun j => miss (j ▸ m)))
      exact ⟨R,by rw [k]; rfl⟩

theorem Model.oriented_start (M : Model H L S) (hx : x ∈ L)
    (e : s(x,y) ∈ allEdges S) :
    ∃ i, ∃ A : Segment G, Directed S i A ∧ A.a = x ∧ s(x,y) ∈ A.edges := by
  obtain ⟨P,m,k⟩ := List.mem_flatMap.mp e
  obtain ⟨i,h⟩ := in_index m
  have t := P.walk.fst_mem_support_of_mem_edges k
  rw [P.support,List.mem_cons,List.mem_append,List.mem_singleton] at t
  rcases t with a | b | c
  · exact ⟨i,P,⟨P,h,.inl rfl⟩,a.symm,k⟩
  · exact (M.branch_ne hx m b).elim
  · exact ⟨i,P.rev,⟨P,h,.inr rfl⟩,c.symm,by rw [Segment.edges_rev,List.mem_reverse]; exact k⟩

theorem Model.prefix (M : Model H L S) (hx : x ∈ L) (hz : z ∈ L)
    (P : G.Walk x z) (hp : P.IsPath) (ne : x ≠ z) (sub : P.edges ⊆ allEdges S) :
    ∃ i, ∃ A : Segment G, ∃ a : A.a = x, ∃ R : G.Walk A.b z,
      Directed S i A ∧ P = (A.walk.append R).copy a rfl := by
  have e : ∃ u, s(x,u) ∈ P.edges := by
    cases P with
    | nil => exact (ne rfl).elim
    | @cons _ v _ _ _ => exact ⟨v,by simp⟩
  obtain ⟨u,h⟩ := e
  obtain ⟨i,A,d,rfl,hit⟩ := M.oriented_start hx (sub h)
  obtain ⟨B,hb,k⟩ := d.body
  have hB := index_mem hb
  obtain ⟨R,r⟩ := forced_prefix A.walk P A.simple hp (by
    intro t ht tb
    rw [A.support,List.mem_cons,List.mem_append,List.mem_singleton] at ht
    rcases ht with rfl | l | f
    · exact ne
    · exact fun a => M.branch_ne hz hB (a ▸ (k _).mp l)
    · exact (tb f).elim) (by
    intro t ht tb y g
    rw [A.support,List.mem_cons,List.mem_append,List.mem_singleton] at ht
    rcases ht with rfl | l | f
    · have eq := (hp.eq_snd_of_mem_edges g).trans (hp.eq_snd_of_mem_edges h).symm
      rw [eq]
      exact hit
    · exact M.interior_only d l (sub g)
    · exact (tb f).elim)
  exact ⟨i,A,rfl,R,d,by simpa using r⟩

end Hobbs.MiddleGraph
end FileGDecomp

-- Hobbs.R2.GCode
section FileGCode
/-! Compression of an actual old path between cut sites. No row can be
used twice since the path is simple and distinct rows have disjoint edges. -/
open SimpleGraph
namespace Hobbs.MiddleGraph
universe u
variable {V : Type u} {G H : SimpleGraph V} {w : V → V → ℕ}
variable {L : List V} {S : List (Segment G)} {i : ℕ} {A : Segment G}
variable {I X : List ℕ} {x y z : V}

structure Code [DecidableEq V] (L : List V) (S : List (Segment G)) (w : V → V → ℕ)
    {x y : V} (P : G.Walk x y) (I X : List ℕ) : Prop where
  indices : I.Nodup
  used : ∀ i ∈ I, ∃ B, S[i]? = some B ∧ ∃ e ∈ B.edges, e ∈ P.edges
  starts : X.Nodup
  vertices : ∀ t ∈ X, ∃ z ∈ P.support, L[t]? = some z
  last : L.idxOf y ∉ X
  first : X.head?.getD (L.idxOf y) = L.idxOf x
  steps : follows (table L S w) (L.idxOf y) I X
  cost : massAt (table L S w) I = route w P

theorem Directed.ends (d : Directed S i A) (M : Model H L S) : A.a ∈ L ∧ A.b ∈ L := by
  obtain ⟨B,h,rfl | rfl⟩ := d.source
  · exact M.ends _ (index_mem h)
  · exact (M.ends _ (index_mem h)).symm

theorem Directed.row_data [DecidableEq V] (d : Directed S i A) (hw : Weights w) :
    usable (table L S w) i (L.idxOf A.a) (L.idxOf A.b) ∧
    weightAt (table L S w) i = A.cost w := by
  obtain ⟨B,h,eq⟩ := d.source
  have f : (table L S w)[i]? = some (row L w B) := by
    simp [table,h]
  have l : i < (table L S w).length := (List.getElem?_eq_some_iff.mp f).choose
  rw [usable,weightAt,f]
  rcases eq with rfl | rfl
  · exact ⟨⟨l,Or.inl ⟨rfl,rfl⟩⟩,rfl⟩
  · exact ⟨⟨l,Or.inr ⟨rfl,rfl⟩⟩,(B.cost_rev hw).symm⟩

theorem Segment.edges_nonempty (A : Segment G) : ∃ e, e ∈ A.edges := by
  have h : 0 < A.edges.length := by rw [A.edge_count,← A.length]; omega
  exact ⟨A.edges[0],List.getElem_mem _⟩

theorem Code.prepend [DecidableEq V] {R : G.Walk A.b z}
    (M : Model H L S) (hw : Weights w) (d : Directed S i A)
    (hp : (A.walk.append R).IsPath) (ne : A.a ≠ z) (hz : z ∈ L)
    (c : Code L S w R I X) : Code L S w (A.walk.append R) (i::I) (L.idxOf A.a::X) := by
  have first := (d.ends M).1
  have hit := List.getElem?_idxOf first
  have data := d.row_data (L := L) hw
  obtain ⟨B,hb,m⟩ := d.edges
  constructor
  · refine List.nodup_cons.mpr ⟨?_,c.indices⟩
    intro hi
    obtain ⟨F,hf,e,he,g⟩ := c.used i hi
    have eq := Option.some.inj (hf.symm.trans hb)
    subst F
    exact (Walk.isTrail_append .. |>.mp hp.isTrail).2.2 ((m e).mpr he) g
  · rw [Walk.edges_append]
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · obtain ⟨e,h⟩ := A.edges_nonempty
      exact ⟨B,hb,e,(m e).mp h,List.mem_append_left _ h⟩
    · obtain ⟨F,hf,e,he,g⟩ := c.used j hj
      exact ⟨F,hf,e,he,List.mem_append_right _ g⟩
  · refine List.nodup_cons.mpr ⟨?_,c.starts⟩
    intro h
    obtain ⟨a,g,j⟩ := c.vertices _ h
    have eq := Option.some.inj (j.symm.trans hit)
    subst a
    exact hp.ne_of_mem_support_of_append A.ne A.walk.start_mem_support g rfl
  · intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact ⟨_,Walk.start_mem_support _,hit⟩
    · obtain ⟨a,h,k⟩ := c.vertices t ht
      exact ⟨a,by rw [Walk.mem_support_append_iff]; exact .inr h,k⟩
  · simp only [List.mem_cons]
    exact fun g => g.elim (fun h => ne (Option.some.inj
      (hit.symm.trans (h ▸ List.getElem?_idxOf hz)))) c.last
  · rfl
  · rw [follows,c.first]
    exact ⟨data.1,c.steps⟩
  · rw [route_append]
    change weightAt (table L S w) i + massAt (table L S w) I = A.cost w + _
    rw [data.2,c.cost]

theorem Model.code [DecidableEq V] (M : Model H L S) (hw : Weights w) (hx : x ∈ L)
    (hz : z ∈ L) (P : G.Walk x z) (hp : P.IsPath) (sub : P.edges ⊆ allEdges S) :
    ∃ I X, Code L S w P I X := by
  suffices aux : ∀ k, ∀ u ∈ L, ∀ R : G.Walk u z, R.IsPath → R.edges ⊆ allEdges S →
      R.length < k → ∃ I X, Code L S w R I X from
    aux _ x hx P hp sub (Nat.lt_succ_self _)
  intro k
  induction k with
  | zero => intro u _ R _ _ h; omega
  | succ k ih =>
    intro u hu R simple cover l
    by_cases ne : u = z
    · subst u
      have e := Walk.isPath_iff_nil.mp simple
      rw [Walk.eq_nil_iff_nil.mpr e]
      exact ⟨[],[],by constructor <;> simp [massAt,follows]⟩
    · obtain ⟨i,A,rfl,T,d,eq⟩ := M.prefix hu hz R simple ne cover
      have g : R = A.walk.append T := by simpa using eq
      clear eq
      subst R
      rw [Walk.length_append] at l
      have pos : A.body.length + 1 = A.walk.length := A.length
      obtain ⟨I,X,c⟩ := ih A.b (d.ends M).2 T simple.of_append_right
        (fun _ h => cover (by rw [Walk.edges_append]; exact List.mem_append_right _ h)) (by omega)
      exact ⟨_,_,Code.prepend M hw d simple ne hz c⟩

end Hobbs.MiddleGraph
end FileGCode

-- Hobbs.R2.GNew
section FileGNew
/-! Adding an ear produces a short cycle with the last row. The ordered
old path comes from the actual old path in the ear construction. -/
open SimpleGraph
namespace Hobbs.MiddleGraph
universe u
variable {V : Type u} {G H : SimpleGraph V} {w : V → V → ℕ}
variable {L : List V} {S : List (Segment G)} {i : ℕ} {A : Segment G}
variable {I X : List ℕ} {x y : V} {T : Table} {u v : ℕ}

theorem follows.extend (r : Row) (a : follows T u I X) :
    follows (T ++ [r]) u I X ∧ massAt (T ++ [r]) I = massAt T I ∧ T.length ∉ I := by
  induction I generalizing X with
  | nil =>
    cases X <;> simp [follows,massAt] at *
  | cons i I ih =>
    cases X with
    | nil => simp [follows] at a
    | cons x X =>
      rw [follows] at a ⊢
      obtain ⟨⟨l,h⟩,g⟩ := a
      obtain ⟨hx,cost,missing⟩ := ih g
      have eq : (T ++ [r])[i]? = T[i]? := List.getElem?_append_left l
      refine ⟨⟨⟨by simp; omega,?_⟩,hx⟩,?_,?_⟩
      · rw [eq]
        exact h
      · change weightAt _ _ + massAt _ _ = weightAt _ _ + massAt _ _
        rw [cost,weightAt,weightAt,eq]
      · simp [missing,Ne.symm l.ne]

theorem Code.close [DecidableEq V] {P : G.Walk x y} {a : ℕ} (c : Code L S w P I X)
    (bound : a + route w P ≤ 20) :
    NewShort (table L S w ++ [(L.idxOf x,L.idxOf y,a)]) := by
  let r : Row := (L.idxOf x,L.idxOf y,a)
  let T := table L S w
  obtain ⟨f,m,h⟩ := c.steps.extend r
  have last : (T ++ [r])[T.length]? = some r := by
    rw [List.getElem?_append_right le_rfl,Nat.sub_self]
    rfl
  have e : usable (T ++ [r]) T.length (L.idxOf y) (L.idxOf x) := by
    refine ⟨by simp,?_⟩
    rw [last]
    exact Or.inr ⟨rfl,rfl⟩
  refine ⟨T.length::I,⟨List.nodup_cons.mpr ⟨h,c.indices⟩,L.idxOf y,X,
    List.nodup_cons.mpr ⟨c.last,c.starts⟩,?_⟩,?_,?_⟩
  · rw [follows,c.first]
    exact ⟨e,f⟩
  · simp [T]
  · have b : weightAt (T ++ [r]) T.length = a := by rw [weightAt,last]; rfl
    change weightAt (T ++ [r]) T.length + massAt (T ++ [r]) I ≤ 20
    rw [b,m,c.cost]
    exact bound

theorem Model.new_short [DecidableEq V] (M : Model H L S) (hw : Weights w)
    (le : H ≤ G) (hx : x ∈ L) (hy : y ∈ L) {m a : ℕ} (R : Chain H m)
    (start : R.start = x) (finish : R.finish = y) (bound : a + R.cost w ≤ 20) :
    NewShort (table L S w ++ [(L.idxOf x,L.idxOf y,a)]) := by
  obtain ⟨P,s,e,c⟩ := materialize_at (Cluster.promote R le) start finish
  have hp : P.IsPath := Walk.IsPath.mk' (by rw [s]; exact List.nodup_ofFn_ofInjective R.inj)
  have edges : P.edges ⊆ allEdges S := by
    intro t h
    rw [e,List.mem_ofFn] at h
    obtain ⟨j,rfl⟩ := h
    exact (M.edges ..).mp (R.adj j)
  obtain ⟨I,X,k⟩ := M.code hw hx hy P hp edges
  apply k.close
  rw [c]
  exact bound

end Hobbs.MiddleGraph
end FileGNew

-- Hobbs.R2.GEar
section FileGEar
/-! Each added ear gives a new segment. The old degree-two endpoints
become saturated, and internal vertices and edges are genuinely new. -/
open SimpleGraph
namespace Hobbs.MiddleGraph
universe u
variable {V : Type u} {G H : SimpleGraph V} {w : V → V → ℕ}
variable {n : ℕ} {D : Ring G n} {i j : Fin n} {A : Segment G}
variable {L : List V} {S : List (Segment G)}

def Bivalent (H : SimpleGraph V) : Prop :=
  ∀ x ∈ H.support, ∃ u v, H.Adj x u ∧ H.Adj x v ∧ u ≠ v

theorem ring_bivalent (D : Ring G n) : Bivalent (Cluster.trace D) := by
  intro x hx
  rw [Cluster.trace_support] at hx
  obtain ⟨t,rfl⟩ := hx
  have p := Cluster.trace_adj D (prv t)
  rw [nxt_prv] at p
  exact ⟨_,_,p.symm,Cluster.trace_adj D t,D.sides_distinct t⟩

theorem extend_bivalent (d : Bivalent H) (a : Cluster.Ear H D i j) :
    Bivalent (H ⊔ Cluster.part D (arcSet i j)) := by
  have f : Cluster.Filled H H D := fun _ h c => (c h).elim
  have g := f.extend a.between.left a.between.right
  intro x h
  by_cases old : x ∈ H.support
  · obtain ⟨u,v,e,k,ne⟩ := d _ old
    exact ⟨_,_,Or.inl e,Or.inl k,ne⟩
  · have y := h
    rw [Cluster.sup_support] at y
    have l : Cluster.part D (arcSet i j) ≤ Cluster.trace D :=
      Cluster.part_le.mpr (fun t _ => Cluster.trace_adj D t)
    have m := support_mono l (y.resolve_left old)
    rw [Cluster.trace_support] at m
    obtain ⟨t,rfl⟩ := m
    obtain ⟨e,k⟩ := g t h old
    exact ⟨_,_,k.symm,e,D.sides_distinct t⟩

theorem prev_index (a : Cluster.Ear H D i j) : prv j ∈ arcSet i j := by
  have ne := a.between.ne
  rw [mem_arcSet]
  have l : gap i (prv j) = gap i j - 1 := by
    unfold gap
    rw [val_prv]
    split_ifs <;> omega
  have := gap_pos ne
  omega

theorem old_absent (a : Cluster.Ear H D i j) (sat : Saturated G H L) :
    D.v i ∉ L ∧ D.v j ∉ L := by
  constructor
  · exact fun h => a.fresh (sat _ h _ (D.adj i))
  · intro h
    apply a.outside (prev_index a)
    rw [nxt_prv]
    exact (sat _ h _ (D.back j)).symm

theorem saturate [Fintype V] [DecidableRel G.Adj] (sub : ∀ x, G.degree x ≤ 3)
    (le : H ≤ G) (d : Bivalent H) (a : Cluster.Ear H D i j) (sat : Saturated G H L) :
    Saturated G (H ⊔ Cluster.part D (arcSet i j)) (L ++ [D.v i,D.v j]) := by
  let T := H ⊔ Cluster.part D (arcSet i j)
  have filled (x u : V) (old : x ∈ H.support) (e : G.Adj x u) (f : ¬ H.Adj x u)
      (g : T.Adj x u) (y : V) (k : G.Adj x y) : T.Adj x y := by
    obtain ⟨r,s,b,c,ne⟩ := d x old
    by_contra z
    have big : 3 < (G.neighborFinset x).card := by
      refine Finset.three_lt_card_iff.mpr ⟨r,s,u,y,(mem_neighborFinset ..).mpr (le b),
        (mem_neighborFinset ..).mpr (le c),(mem_neighborFinset ..).mpr e,
        (mem_neighborFinset ..).mpr k,ne,?_,?_,?_,?_,?_⟩
      · exact fun eq => f (eq ▸ b)
      · exact fun eq => z (Or.inl (eq ▸ b))
      · exact fun eq => f (eq ▸ c)
      · exact fun eq => z (Or.inl (eq ▸ c))
      · exact fun eq => z (eq ▸ g)
    exact big.not_ge (sub _)
  intro x hx y b
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with old | rfl | rfl
  · exact Or.inl (sat _ old _ b)
  · exact filled _ _ a.between.left (D.adj i) a.fresh
      (Or.inr ⟨i,mem_arcSet.mpr (by rw [gap_self]; exact gap_pos a.between.ne),
        .inl ⟨rfl,rfl⟩⟩) _ b
  · have absent := a.outside (prev_index a)
    rw [nxt_prv] at absent
    exact filled _ _ a.between.right (D.back j) (fun h => absent h.symm)
      (Or.inr ⟨prv j,prev_index a,.inr ⟨rfl,congrArg D.v (nxt_prv j)⟩⟩) _ b

theorem Arc.new_vertices (a : Arc D i j A) (ear : Cluster.Ear H D i j)
    (x : V) (h : x ∈ A.body) : x ∉ H.support := by
  obtain ⟨t,u,v,rfl⟩ := (a.body x).mp h
  exact ear.between.inner t u v

theorem Arc.new_edges (a : Arc D i j A) (ear : Cluster.Ear H D i j)
    (M : Model H L S) : (allEdges S).Disjoint A.edges := by
  intro e h g
  obtain ⟨t,u,rfl⟩ := (a.edges e).mp g
  exact ear.outside u ((M.edges ..).mpr h)

theorem Arc.attach (a : Arc D i j A) (ear : Cluster.Ear H D i j)
    (M : Model H L S) (u : D.v i ∈ L) (v : D.v j ∈ L) :
    Model (H ⊔ Cluster.part D (arcSet i j)) L (S ++ [A]) := by
  have edge : allEdges (S ++ [A]) = allEdges S ++ A.edges := by simp [allEdges]
  have vert : verts L (S ++ [A]) = verts L S ++ A.body := by simp [verts]
  constructor
  · intro P h
    rcases List.mem_append.mp h with old | new
    · exact M.ends P old
    · rw [List.mem_singleton.mp new,a.left,a.right]
      exact ⟨u,v⟩
  · rw [vert]
    exact List.nodup_append'.mpr ⟨M.distinct,A.body_nodup,
      fun x hx hy => a.new_vertices ear x hy ((M.vertices x).mpr hx)⟩
  · rw [edge]
    exact List.nodup_append'.mpr ⟨M.simple,a.nodup,a.new_edges ear M⟩
  · intro x
    rw [vert,List.mem_append,← M.vertices,Cluster.sup_support,Set.mem_union]
    have incl : ∀ y ∈ A.walk.support, y ∈ H.support ∨ y ∈ A.body := by
      intro y hy
      rw [A.support,a.left,a.right,List.mem_cons,List.mem_append,List.mem_singleton] at hy
      rcases hy with rfl | h | rfl
      · exact Or.inl ear.between.left
      · exact Or.inr h
      · exact Or.inl ear.between.right
    constructor
    · rintro (old | ⟨y,adj⟩)
      · exact .inl old
      · exact incl _ (A.walk.fst_mem_support_of_mem_edges ((a.adj x y).mp adj))
    · rintro (old | h)
      · exact .inl old
      obtain ⟨t,l,k,rfl⟩ := (a.body x).mp h
      exact .inr ⟨_,t,mem_arcSet.mpr k,.inl ⟨rfl,rfl⟩⟩
  · intro x y
    rw [edge,List.mem_append,← M.edges,← a.adj]
    rfl

end Hobbs.MiddleGraph
end FileGEar

-- Hobbs.R2.GHistory
section FileGHistory
/-! The actual ear history of a middle-scale component gives a sequence of
integer tables. Every table in the sequence passes every cycle test, and
some short cycle includes the new row. -/
open SimpleGraph
namespace Hobbs.MiddleGraph
universe u
variable {V : Type u} {G H : SimpleGraph V} {w : V → V → ℕ}
variable {L : List V} {S : List (Segment G)}
variable {n m : ℕ} {i j : Fin n} {D : Ring G n}

inductive History : ℕ → Table → Prop
  | base {a b c : ℕ} (pa : 1 ≤ a) (pb : 1 ≤ b) (pc : 1 ≤ c)
      (ab : a+b ≤ 20) (ear : c ≤ 19) (valid : ValidCycles (theta a b c))
      (short : NewShort (theta a b c)) : History 2 (theta a b c)
  | more {r : ℕ} {T U : Table} (old : History r T) (cut : AddEar T U (2*r-2))
      (valid : ValidCycles U) (short : NewShort U) : History (r+1) U

theorem History.valid {r : ℕ} {T : Table} (h : History r T) : ValidCycles T := by
  cases h <;> assumption

structure State [DecidableEq V] (H : SimpleGraph V) (w : V → V → ℕ) (r : ℕ)
    (L : List V) (S : List (Segment G)) : Prop where
  model : Model H L S
  full : Saturated G H L
  rank : 2 ≤ r
  vertices : L.length = 2*r-2
  edges : S.length = 3*r-3
  history : History r (table L S w)

theorem ear_bound (hw : Weights w) (spec : Spectrum G w) (le : H ≤ G)
    (ear : Cluster.Ear H D i j) (R : Chain H m) (cl : Cluster.Closes H w 16 D i j R) :
    D.arc w i j + R.cost w ≤ 20 ∧ D.arc w i j ≤ 19 := by
  obtain ⟨_,Z,h⟩ := Cluster.join_ear hw ear R cl.start cl.finish le
  have e := spec Z
  have f := cl.bound
  have pos : 0 < R.cost w := by
    obtain ⟨P,_,_,c⟩ := materialize R
    have l := (route_bounds hw P).1
    rw [c] at l
    have ne : R.start ≠ R.finish := by
      rw [cl.start,cl.finish]
      exact D.inj.ne ear.between.ne
    have k : P.length ≠ 0 := fun h => ne (Walk.eq_of_length_eq_zero h)
    omega
  unfold admissible at e
  omega

theorem attach_table [DecidableEq V] (hw : Weights w) (spec : Spectrum G w)
    (M : Model H L S) (le : H ≤ G) (ear : Cluster.Ear H D i j)
    (R : Chain H m) (cl : Cluster.Closes H w 16 D i j R)
    (u : D.v i ∈ L) (v : D.v j ∈ L) :
    ∃ A : Segment G, ∃ e : ℕ, Model (H ⊔ Cluster.part D (arcSet i j)) L (S ++ [A]) ∧
      1 ≤ e ∧ e ≤ 19 ∧
      table L (S ++ [A]) w = table L S w ++ [(L.idxOf (D.v i),L.idxOf (D.v j),e)] ∧
      ValidCycles (table L (S ++ [A]) w) ∧ NewShort (table L (S ++ [A]) w) := by
  obtain ⟨A,a⟩ := arc_exists D ear.between.ne
  have next := a.attach ear M u v
  obtain ⟨cap,hi⟩ := ear_bound hw spec le ear R cl
  have eq : table L (S ++ [A]) w =
      table L S w ++ [(L.idxOf (D.v i),L.idxOf (D.v j),D.arc w i j)] := by
    simp [table,row,a.left,a.right,a.cost]
  refine ⟨A,_,next,D.arc_pos hw ear.between.ne,hi,eq,next.valid hw spec,?_⟩
  rw [eq]
  exact M.new_short hw le u v R cl.start cl.finish cap

theorem labels_at_end [DecidableEq V] {x y : V} (a : x ∉ L) (b : y ∉ L) (ne : x ≠ y) :
    (L ++ [x,y]).idxOf x = L.length ∧ (L ++ [x,y]).idxOf y = L.length+1 := by
  rw [List.idxOf_append_of_notMem a,List.idxOf_append_of_notMem b]
  simp [List.idxOf_cons_ne _ ne]

theorem histories [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (sub : ∀ x, G.degree x ≤ 3)
    (hw : Weights w) (spec : Spectrum G w) (built : Cluster.Built G w 16 H) :
    Bivalent H ∧ ((∃ n, ∃ Y : Ring G n, H = Cluster.trace Y ∧ Y.mass w ≤ 20) ∨
      ∃ r, ∃ L : List V, ∃ S : List (Segment G), State H w r L S) := by
  induction built with
  | seed D short =>
    have h := spec D
    unfold admissible at h
    exact ⟨ring_bivalent D,.inl ⟨_,D,rfl,by omega⟩⟩
  | @step H n m b D i j ear R cl ih =>
    obtain ⟨d,prior⟩ := ih
    refine ⟨extend_bivalent d ear,.inr ?_⟩
    have ne := D.inj.ne ear.between.ne
    have u := ear.between.left
    have v := ear.between.right
    have le := b.sub
    rcases prior with ⟨_,Y,rfl,small⟩ | ⟨r,L,S,state⟩
    · obtain ⟨S,x,y,M,len,l,k,sum,t⟩ := cut_ring hw u v ne
      obtain ⟨A,e,N,p,q,f,valid,new⟩ := attach_table hw spec M le ear R cl (by simp) (by simp)
      have sat := saturate sub le d ear (L := []) (by simp [Saturated])
      refine ⟨2,_,_,N,sat,by decide,rfl,by simp [len],?_⟩
      have eq : table [D.v i,D.v j] (S ++ [A]) w = theta x y e := by
        rw [f,t]
        simp [theta,List.idxOf_cons_ne _ ne]
      rw [eq] at valid new ⊢
      exact History.base l k p (sum.le.trans small) q valid new
    · obtain ⟨a,c⟩ := old_absent ear state.full
      obtain ⟨U,T,M,len,g,f⟩ := state.model.two_cuts hw u v ne a c
      obtain ⟨A,e,N,p,q,eq,valid,new⟩ := attach_table hw spec M le ear R cl (by simp) (by simp)
      have sat := saturate sub le d ear state.full
      have r2 := state.rank
      have order := state.vertices
      have size := state.edges
      refine ⟨r+1,_,_,N,sat,by omega,by simp; omega,by simp [len]; omega,
        History.more state.history ?_ valid new⟩
      rw [← order]
      refine ⟨T,_,e,g,f,p,q,?_⟩
      rw [eq,(labels_at_end a c ne).1,(labels_at_end a c ne).2]

end Hobbs.MiddleGraph
end FileGHistory

-- Hobbs.R2.GTouch
section FileGTouch
/-! A branch point cannot be in the interior of a compressed segment.
The row indices of a compressed cycle describe exactly its actual edges. -/
open SimpleGraph
namespace Hobbs.MiddleGraph
universe u
variable {V : Type u} {G H : SimpleGraph V} {w : V → V → ℕ}
variable {L : List V} {S : List (Segment G)} {i j : ℕ} {A : Segment G}
variable {I : List ℕ} {x y : V}

theorem Segment.ends_used (A : Segment G) :
    (∃ x, s(A.a,x) ∈ A.edges) ∧ ∃ y, s(A.b,y) ∈ A.edges := by
  have one (B : Segment G) : ∃ x, s(B.a,x) ∈ B.edges := by
    rcases B with ⟨a,b,P,_,ne⟩
    change ∃ x, s(a,x) ∈ P.edges
    cases P with
    | nil => exact (ne rfl).elim
    | @cons _ t _ _ _ => exact ⟨t,by simp⟩
  obtain ⟨y,h⟩ := one A.rev
  rw [Segment.edges_rev,List.mem_reverse] at h
  exact ⟨one A,_,h⟩

theorem Segment.degree_two (A : Segment G) (h : x ∈ A.body) :
    ∃ u v, ∀ y, s(x,y) ∈ A.edges → y = u ∨ y = v := by
  have mem : x ∈ A.walk.support := by rw [A.support]; simp [h]
  obtain ⟨P,Q,p,q,e⟩ := A.simple.mem_support_iff_exists_append.mp mem
  refine ⟨P.penultimate,Q.snd,?_⟩
  intro y k
  unfold Segment.edges at k
  rw [e,Walk.edges_append] at k
  exact (List.mem_append.mp k).imp (fun a => p.eq_penultimate_of_mem_edges a)
    (fun a => q.eq_snd_of_mem_edges a)

theorem Model.branch (M : Model H L S) {a b c : V}
    (ha : H.Adj x a) (hb : H.Adj x b) (hc : H.Adj x c)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : x ∈ L := by
  by_contra fresh
  have hx := (M.vertices x).mp ha.mem_support_left
  obtain ⟨A,m,h⟩ := List.mem_flatMap.mp ((List.mem_append.mp hx).resolve_left fresh)
  obtain ⟨i,k⟩ := in_index m
  obtain ⟨u,v,g⟩ := A.degree_two h
  have pair (y : V) (e : H.Adj x y) : y = u ∨ y = v :=
    g y (M.interior_only (i := i) ⟨A,k,.inl rfl⟩ h ((M.edges x y).mp e))
  have t := pair a ha
  have r := pair b hb
  have s := pair c hc
  grind

theorem ride_edges {P : G.Walk x x} (h : P.IsCycle) (u v : V) :
    (Cluster.trace (Ring.ofWalk h)).Adj u v ↔ s(u,v) ∈ P.edges := by
  rw [Walk.mk_mem_edges_iff_exists]
  have after (a : Fin P.length) :
      (Ring.ofWalk h).v (nxt a) = P.getVert (a.val+1) := by
    change P.getVert (nxt a).val = _
    rw [val_nxt]
    split
    · rfl
    · rw [P.getVert_of_length_le (show P.length ≤ a.val+1 by omega)]
      simp
  constructor
  · rintro ⟨a,_,k⟩
    refine ⟨a.val,a.isLt,?_⟩
    rw [← after a]
    exact Sym2.eq_iff.mpr k
  · rintro ⟨a,lt,k⟩
    let t : Fin P.length := ⟨a,lt⟩
    refine ⟨t,Finset.mem_univ _,?_⟩
    rw [after]
    exact Sym2.eq_iff.mp k

theorem Model.decode [DecidableEq V] (M : Model H L S) (hw : Weights w)
    (cy : Cycle (table L S w) I) :
    ∃ n, ∃ Y : Ring G n, Y.mass w = massAt (table L S w) I ∧
      ∀ u v, (Cluster.trace Y).Adj u v ↔
        ∃ i ∈ I, ∃ B, S[i]? = some B ∧ s(u,v) ∈ B.edges := by
  obtain ⟨J,perm,nd,r,X,xnd,f⟩ := cy
  cases J with
  | nil => simp [follows] at f
  | cons t J =>
    have g := f
    rw [follows] at g
    obtain ⟨_,_,a,_,_⟩ := M.select hw g.1
    obtain ⟨P,q⟩ := M.realize hw f nd xnd a a
    have cyc : P.IsCycle := by
      rw [Walk.isCycle_def]
      refine ⟨q.trail,?_,P.tail_support_perm_dropLast_support.nodup_iff.mpr q.distinct⟩
      intro eq
      have k := q.pos (by simp)
      rw [eq] at k
      simp at k
    refine ⟨_,Ring.ofWalk cyc,(Chop.cost_ofWalk w cyc).trans
      (q.mass.trans (perm.map _).sum_eq.symm),?_⟩
    intro u v
    rw [ride_edges]
    constructor
    · intro h
      obtain ⟨i,k,b⟩ := q.edges _ h
      exact ⟨i,perm.mem_iff.mpr k,b⟩
    · rintro ⟨i,k,B,h,e⟩
      obtain ⟨C,g,l⟩ := q.selected i (perm.mem_iff.mp k)
      have eq := Option.some.inj (g.symm.trans h)
      subst C
      exact l e

theorem at_row [DecidableEq V] (h : S[i]? = some A) (L : List V) (w : V → V → ℕ) :
    fromAt (table L S w) i = L.idxOf A.a ∧ toAt (table L S w) i = L.idxOf A.b ∧
    weightAt (table L S w) i = A.cost w := by
  simp [table,fromAt,toAt,weightAt,h,row]

theorem rows_touch [DecidableEq V] (M : Model H L S) {B : Segment G}
    (a : S[i]? = some A) (b : S[j]? = some B)
    (h : Meets (table L S w) i j) :
    A.a = B.a ∨ A.a = B.b ∨ A.b = B.a ∨ A.b = B.b := by
  obtain ⟨ax,ay,_⟩ := at_row a L w
  obtain ⟨bx,by',_⟩ := at_row b L w
  obtain ⟨m,k⟩ := M.ends A (index_mem a)
  rwa [Meets,ax,ay,bx,by',List.idxOf_inj m,List.idxOf_inj m,List.idxOf_inj k,
    List.idxOf_inj k] at h

theorem Model.eligible [DecidableEq V] (M : Model G L S) (hw : Weights w)
    (a : S[i]? = some A) (small : A.cost w ≤ 3)
    (force : ∀ ⦃n⦄ (Y : Ring G n), Y.mass w ≤ 32 →
      A.a ∈ Y.vertices ∨ A.b ∈ Y.vertices →
      ∀ u v, s(u,v) ∈ A.edges → (Cluster.trace Y).Adj u v) :
    Eligible (table L S w) i := by
  have l : i < S.length := (List.getElem?_eq_some_iff.mp a).choose
  refine ⟨by simpa [table] using l, (at_row a L w).2.2.le.trans small,?_⟩
  rintro I cy cost ⟨j,hj,f⟩
  obtain ⟨_,Y,hY,eq⟩ := M.decode hw cy
  have k : j < S.length := by
    obtain ⟨J,p,_,u,X,_,g⟩ := cy
    have lower {T : Table} {r : ℕ} {K X : List ℕ} (h : follows T r K X) :
        ∀ i ∈ K, i < T.length := by
      induction K generalizing X with
      | nil => simp
      | cons z K ih =>
        cases X with
        | nil => contradiction
        | cons x X =>
          rw [follows] at h
          intro i hi
          rcases List.mem_cons.mp hi with rfl | v
          · exact h.1.1
          · exact ih h.2 i v
    simpa [table] using lower g j (p.mem_iff.mp hj)
  let B := S[j]
  have b : S[j]? = some B := List.getElem?_eq_getElem k
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := B.ends_used
  have aa := ((eq B.a u).mpr ⟨j,hj,B,b,hu⟩).mem_support_left
  have bb := ((eq B.b v).mpr ⟨j,hj,B,b,hv⟩).mem_support_left
  rw [Cluster.trace_support] at aa bb
  have hit : A.a ∈ Y.vertices ∨ A.b ∈ Y.vertices := by
    rcases rows_touch M a b f with g | g | g | g
    · exact .inl (g.symm ▸ aa)
    · exact .inl (g.symm ▸ bb)
    · exact .inr (g.symm ▸ aa)
    · exact .inr (g.symm ▸ bb)
  obtain ⟨y,e⟩ := A.ends_used.1
  obtain ⟨k,hk,F,hF,d⟩ := (eq A.a y).mp (force Y (by omega) hit A.a y e)
  have same : i = k := by
    by_contra ne
    exact separated Segment.edges M.simple a hF ne e d
  exact same.symm ▸ hk

end Hobbs.MiddleGraph
end FileGTouch

-- Hobbs.R2.GContact
section FileGContact
/-! Disjoint contact paths charge distinct eligible row indices. Their
endpoints need not be adjacent: a contact charges a whole initial row. -/
open SimpleGraph
namespace Hobbs.MiddleGraph
open Forks
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → V → ℕ}
variable {L : List V} {S : List (Segment G)} {U : Set V}

theorem Model.numbered_branch (M : Model G L S) {x : V} (b : Branch G x) : x ∈ L := by
  obtain ⟨_,_,_,a,b,c,d,e,f⟩ := b
  exact M.branch a b c d e f

theorem Model.contact [DecidableEq V] (M : Model G L S) (hw : Weights w)
    {x y : V} (hx : x ∈ L) (hy : y ∈ L) (ne : x ≠ y)
    (P : G.Walk x y) (simple : P.IsPath) (short : route w P ≤ 3)
    (uses : ∀ z ∈ P.support, z ∈ U)
    (force : ∀ ⦃m⦄ (Y : Ring G m), Y.mass w ≤ 32 → ∀ z ∈ P.support, z ∈ Y.vertices →
      ∀ u v, s(u,v) ∈ P.edges → (Cluster.trace Y).Adj u v) :
    ∃ i, Eligible (table L S w) i ∧ ∃ A, S[i]? = some A ∧ A.a ∈ U ∧ A.b ∈ U := by
  have cover : P.edges ⊆ allEdges S := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ u v => exact (M.edges u v).mp (P.adj_of_mem_edges he)
  obtain ⟨i,A,rfl,R,d,h⟩ := M.prefix hx hy P simple ne cover
  have eq : P = A.walk.append R := by simpa using h
  clear h
  subst P
  have first : A.a ∈ (A.walk.append R).support := Walk.start_mem_support _
  have last : A.b ∈ (A.walk.append R).support := by simp [Walk.mem_support_append_iff]
  have span : A.cost w ≤ 3 := by
    rw [route_append] at short
    exact (Nat.le_add_right ..).trans short
  refine ⟨i,?_⟩
  obtain ⟨B,k,rfl | rfl⟩ := d.source
  · refine ⟨M.eligible hw k span ?_,_,k,uses _ first,uses _ last⟩
    intro m Y small hit u v edge
    have e : s(u,v) ∈ (A.walk.append R).edges := by
      rw [Walk.edges_append]
      exact List.mem_append_left _ edge
    rcases hit with a | b
    · exact force Y small _ first a u v e
    · exact force Y small _ last b u v e
  · rw [Segment.cost_rev hw] at span
    refine ⟨M.eligible hw k span ?_,_,k,uses _ last,uses _ first⟩
    intro m Y small hit u v edge
    have e : s(u,v) ∈ (B.rev.walk.append R).edges := by
      rw [Walk.edges_append]
      exact List.mem_append_left _ (show s(u,v) ∈ B.rev.edges by
        rw [Segment.edges_rev,List.mem_reverse]; exact edge)
    rcases hit with a | b
    · exact force Y small _ last a u v e
    · exact force Y small _ first b u v e

theorem Model.seam [DecidableEq V] (M : Model G L S) (hw : Weights w)
    (s : Seam G w U) :
    ∃ i, Eligible (table L S w) i ∧ ∃ A, S[i]? = some A ∧ A.a ∈ U ∧ A.b ∈ U := by
  obtain ⟨l,P,pos,small,inside,a,b,force⟩ := s
  obtain ⟨A,sup,edge,c⟩ := materialize P
  have ne : P.start ≠ P.finish := fun h => by
    have t := congrArg Fin.val (P.inj h)
    simp at t
    omega
  apply M.contact hw (M.numbered_branch a) (M.numbered_branch b) ne A
    (Walk.IsPath.mk' (by rw [sup]; exact List.nodup_ofFn_ofInjective P.inj)) (by rw [c]; exact small)
  · intro z h
    rw [sup,List.mem_ofFn] at h
    obtain ⟨i,rfl⟩ := h
    exact inside i
  · intro m Y bound z h hit u v k
    rw [sup,List.mem_ofFn] at h
    obtain ⟨i,rfl⟩ := h
    rw [edge,List.mem_ofFn] at k
    obtain ⟨t,g⟩ := k
    have a := force m Y bound i hit t
    rcases Sym2.eq_iff.mp g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact a
    · exact a.symm

theorem Model.charges [DecidableEq V] (M : Model G L S) (hw : Weights w)
    {I : Type u} (A : Finset I) (U : I → Set V) (seams : ∀ i ∈ A, Seam G w (U i))
    (apart : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → Disjoint (U i) (U j)) :
    ∃ B : Finset ℕ, B.card = A.card ∧ ∀ i ∈ B, Eligible (table L S w) i := by
  classical
  have ex (i : A) := M.seam hw (seams i i.property)
  choose f h using ex
  have inj : Function.Injective f := by
    intro i j eq
    by_contra ne
    obtain ⟨P,a,b,_⟩ := (h i).2
    obtain ⟨Q,c,d,_⟩ := (h j).2
    rw [eq] at a
    have k := Option.some.inj (a.symm.trans c)
    subst Q
    exact Set.disjoint_left.mp (apart i i.property j j.property (fun e => ne (Subtype.ext e))) b d
  refine ⟨Finset.univ.image f,by simp [Finset.card_image_of_injective _ inj],?_⟩
  intro t ht
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
  exact (h i).1

end Hobbs.MiddleGraph
end FileGContact

-- Hobbs.R2.GLocal
section FileGLocal
/-! Section G. Reduction of the local component inequality to a statement
about integer tables reachable by the two-cut construction. -/
open SimpleGraph
namespace Hobbs.MiddleGraph
open Forks
universe u
variable {V : Type u} {G H : SimpleGraph V} {w : V → V → ℕ}
variable {L : List V} {S : List (Segment G)} {n r : ℕ}

def TableBudget : Prop :=
  ∀ r T, History r T → ∀ A : Finset ℕ, (∀ i ∈ A, Eligible T i) →
    17*r + 6*A.card + 3*r ≤ 3*(lowerEdges T+1)

theorem Model.edge_count [Fintype V] (M : Model H L S) :
    size H = (allEdges S).length := by
  classical
  have eq : H.edgeFinset = (allEdges S).toFinset := by
    ext e
    induction e using Sym2.inductionOn with
    | _ x y =>
      rw [mem_edgeFinset,List.mem_toFinset,mem_edgeSet]
      exact M.edges x y
  rw [size_eq,eq,List.toFinset_card_of_nodup M.simple]

theorem State.count [Fintype V] [DecidableEq V] (h : State H w r L S) (hw : Weights w) :
    size H + 1 ≤ Nat.card V + r ∧ lowerEdges (table L S w) + 1 ≤ Nat.card V + r := by
  have bound := Finset.card_le_univ (verts L S).toFinset
  rw [List.toFinset_card_of_nodup h.model.distinct,verts,List.length_append] at bound
  have v := h.vertices
  have e := h.edges
  have := h.rank
  have := real_bound L S hw
  have := list_lengths S
  rw [h.model.edge_count,Nat.card_eq_fintype_card]
  omega

theorem single_size [Fintype V] (D : Ring G n) :
    size (Cluster.trace D) ≤ n := by
  classical
  let f := fun i => s(D.v i,D.v (nxt i))
  have sub : (Cluster.trace D).edgeFinset ⊆ Finset.univ.image f := by
    intro e h
    induction e using Sym2.inductionOn with
    | _ x y =>
      obtain ⟨t,_,g⟩ := mem_edgeFinset.mp h
      exact Finset.mem_image.mpr ⟨t,Finset.mem_univ _,Sym2.eq_iff.mpr g⟩
  rw [size_eq]
  exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans (by simp))

theorem single_no_seam (D : Ring G n) (eq : G = Cluster.trace D) (U : Set V) :
    ¬ Seam G w U := by
  rintro ⟨_,P,_,_,_,⟨a,b,c,e,f,g,k,l,m⟩,_⟩
  have x := e.mem_support_left
  have sub : G ≤ Cluster.trace D := eq.le
  have atD := support_mono sub x
  rw [Cluster.trace_support] at atD
  obtain ⟨i,h⟩ := atD
  have sides {y : V} (a : G.Adj P.start y) : y = D.v (prv i) ∨ y = D.v (nxt i) := by
    exact Cluster.side (sub (h.symm ▸ a))
  have := sides e
  have := sides f
  have := sides g
  grind

theorem local_of_tables [Fintype V] [DecidableRel G.Adj] (sub : ∀ x, G.degree x ≤ 3)
    (hw : Weights w) (spec : Spectrum G w) (built : Cluster.Built G w 16 G)
    (budget : TableBudget) : LocalG G w := by
  classical
  intro I A U seams apart
  obtain ⟨_,⟨n,D,eq,small⟩ | ⟨r,L,S,h⟩⟩ := histories sub hw spec built
  · have empty : A = ∅ := Finset.eq_empty_of_forall_notMem
      (fun i hi => single_no_seam D eq (U i) (seams i hi))
    have ne := spec D
    have edge : size G ≤ n := (size_mono eq.le).trans (single_size D)
    have := D.card_le
    have := (D.mass_bounds w hw).2
    rw [empty,Finset.card_empty,Nat.card_eq_fintype_card]
    unfold admissible at ne
    omega
  · obtain ⟨B,k,valid⟩ := h.model.charges hw A U seams apart
    have := budget _ _ h.history B valid
    have := h.count hw
    omega

theorem layer_local [Fintype V] [DecidableRel G.Adj] (sub : ∀ x, G.degree x ≤ 3)
    (hw : Weights w) (ha : Avoids G w) (keep : Keeps G H w) (high : High H w 16)
    (t : (shortPart H w 32).ConnectedComponent) (act : Parts.active t)
    (budget : TableBudget) : LocalG t.toSimpleGraph (Parts.weight t w) := by
  classical
  let K := shortPart H w 32
  have kg : K ≤ G := (shortPart_le ..).trans keep.sub
  have degree (v : t.supp) : t.toSimpleGraph.degree v ≤ 3 := by
    have d : t.toSimpleGraph.degree v = K.degree v.val := by
      apply degree_induce_of_neighborSet_subset
      exact fun _ e => t.mem_supp_of_adj_mem_supp v.property e
    exact d.le.trans ((K.degree_le_of_le kg).trans (sub _))
  have weights : Weights (Parts.weight t w) :=
    ⟨fun _ _ => hw.symm _ _,fun _ _ => hw.cases _ _⟩
  have spec : Spectrum t.toSimpleGraph (Parts.weight t w) := by
    intro n Y
    let Z : Ring K n := Forks.embed t Y
    have cap : 3*Z.mass w < 8*16 :=
      Cluster.kept_ring sub hw ha (k := 4) (by decide) keep high Z
    have s := Parts.spectrum hw (keep.avoids ha) high (k := 4) (by decide) rfl Y
      (show Z.mass w ≤ 4*16 by omega)
    have lo := (Y.mass_bounds (Parts.weight t w) weights).2
    change 3*Y.mass (Parts.weight t w) < 8*16 at cap
    unfold admissible
    dsimp only at s
    omega
  have covered : t.toSimpleGraph ≤ shortPart t.toSimpleGraph (Parts.weight t w) (2*16) :=
    fun _ _ e => Parts.covered t e
  have active : t.toSimpleGraph.support.Nonempty := by
    obtain ⟨_,Y,_⟩ := Parts.contains_ring act
    let i : Fin _ := ⟨0,lt_of_lt_of_le (by decide) Y.three⟩
    exact ⟨_,(Y.adj i).mem_support_left⟩
  have gaps : Cluster.Gaps t.toSimpleGraph (Parts.weight t w) 16 := by
    constructor <;> intro n Y _
    all_goals have h := spec Y; unfold admissible at h; omega
  have b := (Cluster.build_connected degree weights gaps covered t.connected_toSimpleGraph active).1
  intro I A U
  exact local_of_tables degree weights spec b budget A U

#print axioms layer_local

end Hobbs.MiddleGraph
end FileGLocal

-- Hobbs.R2.MiddleDone
section FileMiddleDone
namespace Hobbs.MiddleGraph

theorem History.rank_min {r T} (h : History r T) : 2 ≤ r := by
  induction h with
  | base => exact le_rfl
  | more _ _ _ _ ih => omega

theorem History.recognized {r T} (h : History r T) : Recognized (2*r-2) T := by
  induction h with
  | base pa pb pc ab _ valid short => exact Recognized.base pa pb pc ab valid short
  | @more r U V old cut valid short ih =>
    have hr := old.rank_min
    rw [show 2*(r+1)-2 = (2*r-2)+2 by omega]
    exact ih.step cut valid short

theorem table_budget : TableBudget := by
  intro r T hist A hp
  have h := recognized_safe hist.recognized A.toList A.nodup_toList
    (fun i hi => hp _ (Finset.mem_toList.mp hi))
  simpa using h

end Hobbs.MiddleGraph

namespace Hobbs.Local
universe u

theorem middle_complete : Middle.{u} := by
  intro X _ F _ w H
  exact MiddleGraph.local_of_tables H.sub H.weighted
    (fun _ Y => H.middle Y) H.built MiddleGraph.table_budget

#print axioms middle_complete

theorem of_large (h : Large.{u}) : Statement.{u} :=
  of_local middle_complete h

#print axioms of_large
end Hobbs.Local
end FileMiddleDone
