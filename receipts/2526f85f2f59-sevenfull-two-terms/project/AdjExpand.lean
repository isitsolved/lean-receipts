import AdjInsert

/-! Inserting the rightmost selected pair: there are two directions
at the beginning of a new run and only one for a run extension. -/

open Finset
noncomputable section
namespace Blockwise.Adj

def prior (S : Finset ℕ) (i : ℕ) : Prop := 0 < i ∧ i-1 ∈ S
instance (S : Finset ℕ) (i : ℕ) : Decidable (prior S i) := by unfold prior; infer_instance

def ways (S : Finset ℕ) (i : ℕ) := if prior S i then 1 else 2

def Accept {n : ℕ} (π : P n) (S : Finset ℕ) := ∀ j ∈ S, Hit π j

def Allowed {n : ℕ} (π : P n) (S : Finset ℕ) (i r : ℕ) :=
  (r=val π i ∨ r=val π i+1) ∧
  (prior S i → (r=val π i+1 ↔ val π (i-1)<val π i))

theorem hit_here {n i r : ℕ} (π : P n) (hi : i<n) (hr : r≤n) :
    Hit (addAt π (show i+1≤n from hi) hr) i ↔ r=val π i ∨ r=val π i+1 := by
  rw [hit_iff _ (by omega),val_add_early π hi hr (by omega),val_add_here]
  unfold up
  split <;> omega

theorem hit_early {n i r j : ℕ} (π : P n) (hi : i<n) (hr : r≤n) (hj : j < i)
    (h : r=val π i ∨ r=val π i+1) :
    Hit (addAt π (show i+1≤n from hi) hr) j ↔
      Hit π j ∧ (j+1=i → (r=val π i+1 ↔ val π j<val π i)) := by
  rw [hit_iff _ (by omega),val_add_early π hi hr (by omega),
    val_add_early π hi hr (by omega),hit_iff π (by omega)]
  have h₁ : val π j ≠ val π i := fun he => hj.ne (val_inj π (by omega) hi he)
  by_cases he : j+1=i
  · rw [he]
    unfold up
    split_ifs <;> omega
  · have h₂ : val π (j+1) ≠ val π i := fun h' => he (val_inj π (by omega) hi h')
    unfold up
    split_ifs <;> omega

theorem accept_iff {n i r : ℕ} (π : P n) (S : Finset ℕ)
    (hi : i<n) (hr : r≤n) (hS : ∀ j ∈ S, j < i) :
    Accept (addAt π (show i+1≤n from hi) hr) (insert i S) ↔
      Accept π S ∧ Allowed π S i r := by
  constructor
  · intro h
    have hh := (hit_here π hi hr).mp (h _ (mem_insert_self _ _))
    have he : ∀ j ∈ S, Hit π j ∧ (j+1=i → (r=val π i+1 ↔ val π j<val π i)) :=
      fun j hj => (hit_early π hi hr (hS j hj) hh).mp (h j (mem_insert_of_mem hj))
    refine ⟨fun j hj => (he j hj).1,hh,?_⟩
    rintro ⟨hp,hm⟩
    exact (he _ hm).2 (by omega)
  · rintro ⟨h,hh,hp⟩ j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact (hit_here π hi hr).mpr hh
    · apply (hit_early π hi hr (hS j hj) hh).mpr
      refine ⟨h j hj,?_⟩
      intro he
      have he' : i-1=j := by omega
      have hpr : prior S i := ⟨by omega,he' ▸ hj⟩
      simpa only [he'] using hp hpr

def rank {n i : ℕ} (π : P n) {S : Finset ℕ} (d : Fin (ways S i)) :=
  val π i + if prior S i then (if val π (i-1)<val π i then 1 else 0) else d.val

theorem rank_allowed {n i : ℕ} (π : P n) {S : Finset ℕ} (d : Fin (ways S i)) :
    Allowed π S i (rank π d) := by
  have hd : d.val < 2 := d.isLt.trans_le (by unfold ways; split <;> omega)
  unfold Allowed rank
  by_cases h : prior S i
  · rw [if_pos h]
    split <;> constructor <;> intros <;> omega
  · rw [if_neg h]
    exact ⟨by omega,fun hp => (h hp).elim⟩

theorem rank_bound {n i : ℕ} (π : P n) {S : Finset ℕ} (d : Fin (ways S i)) (hi : i<n) :
    rank π d ≤ n := by
  have h := (rank_allowed π d).1
  have := val_lt π hi
  omega

theorem rank_injective {n i : ℕ} (π : P n) {S : Finset ℕ} {d e : Fin (ways S i)}
    (h : rank π d=rank π e) : d=e := by
  apply Fin.ext
  unfold rank at h
  by_cases hp : prior S i
  · have hw : ways S i ≤ 1 := by simp [ways,hp]
    have hd := d.isLt.trans_le hw
    have he := e.isLt.trans_le hw
    omega
  · rw [if_neg hp,if_neg hp] at h
    omega

theorem exists_rank {n i r : ℕ} (π : P n) {S : Finset ℕ} (hr : Allowed π S i r) :
    ∃ d : Fin (ways S i), rank π d=r := by
  obtain ⟨ha,hb⟩ := hr
  by_cases h : prior S i
  · refine ⟨⟨0,by simp [ways,h]⟩,?_⟩
    unfold rank
    rw [if_pos h]
    specialize hb h
    split <;> omega
  · refine ⟨⟨r-val π i,by unfold ways; rw [if_neg h]; omega⟩,?_⟩
    unfold rank
    rw [if_neg h]
    dsimp only
    omega

end Blockwise.Adj
end

#print axioms Blockwise.Adj.accept_iff
#print axioms Blockwise.Adj.exists_rank

