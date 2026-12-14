import Ranks
namespace FL

def pack (c x : Seq) : Seq := x.mapIdx (fun i a => rank c a - i)
def readBack (c y : Seq) : Seq := y.mapIdx (fun i b => val c (i+b))
@[simp] theorem pack_len (c x : Seq) : (pack c x).length = x.length := by simp [pack]
@[simp] theorem read_len (c y : Seq) : (readBack c y).length = y.length := by simp [readBack]

theorem pack_at {x : Seq} (c : Seq) {i : Nat} (hi : i < x.length) :
    val (pack c x) i = rank c (val x i) - i := by
  rw [at_lt (by simpa using hi : i < (pack c x).length),at_lt hi]
  simp [pack]
theorem read_at {y : Seq} (c : Seq) {i : Nat} (hi : i < y.length) :
    val (readBack c y) i = val c (i + val y i) := by
  rw [at_lt (by simpa using hi : i < (readBack c y).length),at_lt hi]
  simp [readBack]

structure Selected (c x : Seq) : Prop where
  inc : Strict x
  sub : ∀ a ∈ x, a ∈ c

structure Code (c y : Seq) : Prop where
  mono : Weak y
  bound : ∀ i, i < y.length → i + val y i < c.length

variable {c x y : Seq}

theorem gap (hc : Strict c) (hx : Selected c x) {i j : Nat} (ij : i ≤ j)
    (hj : j < x.length) :
    rank c (val x i) + (j-i) ≤ rank c (val x j) := by
  induction j with
  | zero => have : i = 0 := by omega
            subst i; omega
  | succ j ih =>
    by_cases e : i = j+1
    · subst i; omega
    have a := ih (by omega) (by omega)
    have b := (rank_order hc (hx.sub _ (at_mem (show j < x.length by omega))) _).mpr
      (hx.inc.inc (show j < j+1 by omega) hj)
    omega

theorem packed (hc : Strict c) (hx : Selected c x) {i : Nat} (hi : i < x.length) :
    i + val (pack c x) i = rank c (val x i) := by
  have b := gap hc hx (Nat.zero_le i) hi
  rw [pack_at c hi]; omega

theorem encode (hc : Strict c) (hx : Selected c x) :
    Code c (pack c x) ∧ readBack c (pack c x) = x := by
  refine ⟨⟨weak_of ?_,?_⟩,same (by simp) ?_⟩
  · intro i j ij hj
    rw [pack_len] at hj
    have b := gap hc hx (Nat.le_of_lt ij) hj
    rw [pack_at c (Nat.lt_trans ij hj),pack_at c hj]; omega
  · intro i hi
    rw [pack_len] at hi
    rw [packed hc hx hi]
    exact (rank_mem hc (hx.sub _ (at_mem hi))).1
  · intro i hi
    rw [read_len] at hi
    rw [read_at c hi,packed hc hx (by simpa using hi)]
    exact (rank_mem hc (hx.sub _ (at_mem (by simpa using hi)))).2

theorem decode (hc : Strict c) (hy : Code c y) :
    Selected c (readBack c y) ∧ pack c (readBack c y) = y := by
  refine ⟨⟨strict_of ?_,?_⟩,same (by simp) ?_⟩
  · intro i j ij hj
    rw [read_len] at hj
    have b := hy.mono.mono (Nat.le_of_lt ij) hj
    rw [read_at c (Nat.lt_trans ij hj),read_at c hj]
    exact hc.inc (by omega) (hy.bound j hj)
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := member ha
    rw [read_len] at hi
    rw [read_at c hi]; exact at_mem (hy.bound i hi)
  · intro i hi
    rw [pack_len] at hi
    rw [pack_at c hi]
    rw [read_len] at hi
    rw [read_at c hi,rank_val hc (hy.bound i hi)]; omega

theorem prefix_rank (hc : Strict c) (hx : Selected c x) {i : Nat} (hi : i < x.length)
    (h : Nat) : i < rank x h ↔ i + val (pack c x) i < rank c h := by
  rw [packed hc hx hi,rank_spec hx.inc.weak hi,rank_order hc (hx.sub _ (at_mem hi))]

theorem zero_intro {s : Seq} (hs : Weak s) (k : Nat) :
    k ≤ zeros s ↔ k ≤ s.length ∧ ∀ i, i < k → val s i = 0 := by
  induction s generalizing k with
  | nil => simp [zeros]; intro e; omega
  | cons a s ih =>
    simp only [Weak,List.pairwise_cons] at hs
    cases k with
    | zero => simp
    | succ k =>
      by_cases e : a = 0
      · subst a
        rw [zeros,if_pos rfl,Nat.add_comm 1 (zeros s),Nat.succ_le_succ_iff,ih hs.2]
        constructor
        · rintro ⟨l,h⟩
          refine ⟨by simpa using l,?_⟩
          rintro (_|i) hi
          · rfl
          · exact h i (by omega)
        · rintro ⟨l,h⟩
          exact ⟨by simpa using l,fun i hi => h (i+1) (by omega)⟩
      · have z : zeros s = 0 := by
          clear ih
          induction s with
          | nil => rfl
          | cons b s ihs =>
            have ab := hs.1 b (by simp)
            have t : Weak (a::s) := by
              simp only [Weak,List.pairwise_cons] at *
              exact ⟨fun x m => hs.1 _ (by simp [m]),hs.2.2⟩
            simp [zeros,show b ≠ 0 by omega,ihs (List.pairwise_cons.mp t)]
        simp [zeros,e,z]; intro _; exact ⟨0,by omega,e⟩

theorem run_spec (hc : Strict c) (hx : Selected c x) (k : Nat) :
    k ≤ zeros (pack c x) ↔ k ≤ c.length ∧ ∀ i, i < k → val c i ∈ x := by
  rw [zero_intro (encode hc hx).1.mono,pack_len]
  constructor
  · rintro ⟨l,h⟩
    have le : x.length ≤ c.length := by
      by_cases e : x.length = 0
      · omega
      have b := (encode hc hx).1.bound (x.length - 1) (by simp; omega)
      omega
    refine ⟨by omega,?_⟩
    intro i hi
    have b : i < x.length := by omega
    have e := packed hc hx b
    rw [h i hi,Nat.add_zero] at e
    rw [e,(rank_mem hc (hx.sub _ (at_mem b))).2]
    exact at_mem b
  · rintro ⟨l,h⟩
    have all (i : Nat) (hi : i < k) : i < x.length ∧ val (pack c x) i = 0 := by
      induction i using Nat.strongRecOn with
      | ind i ih =>
        obtain ⟨j,hj,e⟩ := member (h i hi)
        have b := packed hc hx hj
        rw [e,rank_val hc (by omega)] at b
        by_cases f : j < i
        · have g := (ih j f (by omega)).2
          omega
        have g : j = i := by omega
        subst j; exact ⟨hj,by omega⟩
    exact ⟨Nat.le_of_not_gt (fun e => Nat.lt_irrefl _ (all _ e).1),fun i hi => (all i hi).2⟩
end FL
