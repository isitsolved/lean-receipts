import Paths
namespace FL

def full (H : Nat) := List.range' 1 H

@[simp] theorem full_len (H : Nat) : (full H).length = H := by simp [full]

theorem full_val {H i : Nat} (hi : i < H) : val (full H) i = i+1 := by
  rw [at_lt (by simpa using hi : i < (full H).length)]
  simp [full,List.getElem_range',Nat.add_comm]

theorem full_mem {H a : Nat} : a ∈ full H ↔ 0 < a ∧ a ≤ H := by
  rw [full,List.mem_range']
  constructor
  · rintro ⟨i,hi,d⟩; simp at d; omega
  · intro h; exact ⟨a-1,by omega,by simp; omega⟩

theorem full_palette (H : Nat) : Palette (full H) := by
  refine ⟨strict_of ?_,fun _ m => (full_mem.mp m).1⟩
  intro i j ij hj
  rw [full_len] at hj
  rw [full_val hj,full_val (Nat.lt_trans ij hj)]
  omega

theorem full_rank {H b : Nat} (hb : b ≤ H) : rank (full H) (b+1) = b := by
  have hc := (full_palette H).inc
  apply Nat.le_antisymm
  · apply Nat.le_of_not_gt; intro t
    have hi := Nat.lt_of_lt_of_le t (rank_le _ _)
    have v := (rank_spec hc.weak hi _).mp t
    rw [full_val (by simpa using hi)] at v; omega
  · apply Nat.le_of_not_gt; intro t
    have hi : rank (full H) (b+1) < (full H).length := by simp; omega
    have v := (rank_spec hc.weak hi (b+1))
    rw [full_val (by simpa using hi)] at v
    omega

variable {H : Nat} {g p : Seq}

theorem full_split (hp : Path g p) (e : ∀ a ∈ g, a ≤ H) :
    inside (full H) p = p ∧ outside (full H) p = [] := by
  have sub : ∀ a ∈ p, a ∈ full H := by
    intro a m
    have pa := hp.pos a m
    obtain ⟨i,hi,rfl⟩ := member m
    rw [full_mem]
    exact ⟨pa,Nat.le_trans (hp.below i hi) (e _ (at_mem (hp.size ▸ hi)))⟩
  exact ⟨List.filter_eq_self.mpr (by simpa using sub),
    List.filter_eq_nil_iff.mpr (by simpa using sub)⟩

theorem full_at (hp : Path g p) (e : ∀ a ∈ g, a ≤ H) {i : Nat} (hi : i < p.length) :
    i + val (coords (full H) p) i + 1 = val p i := by
  have a := (full_split hp e).1
  have t := (select (full H) hp.inc)
  rw [a] at t
  have r := packed (full_palette H).inc t hi
  rw [coords,a,r]
  obtain ⟨l,b⟩ := rank_mem (full_palette H).inc (t.sub _ (at_mem hi))
  rw [full_val (by simpa using l)] at b
  exact b

theorem full_allow (hg : Weak g) (e : ∀ a ∈ g, a ≤ H) {i : Nat} (hi : i < g.length)
    (z : Nat) : allow (full H) g [] i z = true ↔ i+z < val g i := by
  rw [allow_iff,full_len]
  constructor
  · intro h
    have m := at_mem hi
    have r := h.2 _ m (by
      simp only [rank,List.filter_nil,List.length_nil,Nat.zero_add]
      exact (rank_spec hg hi _).mpr (Nat.lt_succ_self _))
    rwa [full_rank (e _ m)] at r
  · intro h
    refine ⟨Nat.lt_of_lt_of_le h (e _ (at_mem hi)),?_⟩
    intro b m le
    rw [full_rank (e _ m)]
    have r := (rank_spec hg hi (b+1)).mp (by omega)
    omega

theorem hits_count (u x : Seq) (e : x.length = u.length) :
    hits u x = (List.range x.length).countP (fun i => decide (val x i = val u i)) := by
    induction u generalizing x with
    | nil => cases x <;> simp [hits] at *
    | cons a as ih =>
      cases x with
      | nil => simp at e
      | cons b bs =>
        rw [hits,List.length_cons,List.range_succ_eq_map,List.countP_cons,List.countP_map,
            ih bs (by simpa using e)]
        by_cases t : b = a <;> simp [Function.comp_def,Nat.add_comm,t] <;> rfl
end FL
