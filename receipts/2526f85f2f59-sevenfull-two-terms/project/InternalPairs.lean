import Boundary
import Batteries.Data.List.Perm

/-!
A purely combinatorial inequality for all vertex sets in a simple graph.
Both orientations of each internal edge consume distinct ordered pairs of
unequal vertices of the set.
-/

namespace Prizmic

def internalPairs (S : List Nat) : Edges → Edges
  | [] => []
  | (x,y)::es => if x ∈ S ∧ y ∈ S then (x,y)::(y,x)::internalPairs S es
      else internalPairs S es

theorem volume_formula {n : Nat} {S : List Nat} {E : Edges} (hs : S.Nodup)
    (he : ∀ e ∈ E, e.1 < e.2 ∧ e.2 < n) :
    volume S E = (internalPairs S E).length + boundary S E := by
  induction E with
  | nil => simp [volume_empty, internalPairs, boundary]
  | cons p es ih =>
    obtain ⟨x,y⟩ := p
    have hxy : x < y := (he (x,y) (by simp)).1
    specialize ih (fun e h => he e (by simp [h]))
    rw [volume_extension x y _ hxy hs, ih, internalPairs, boundary]
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [hx,hy] <;> omega

theorem internal_mem {S : List Nat} {E : Edges} {a b : Nat}
    (h : (a,b) ∈ internalPairs S E) : a ∈ S ∧ b ∈ S ∧ ((a,b) ∈ E ∨ (b,a) ∈ E) := by
  induction E with
  | nil => simp [internalPairs] at h
  | cons p es ih =>
    obtain ⟨x,y⟩ := p
    rw [internalPairs] at h
    have ht : (a,b) ∈ internalPairs S es → a ∈ S ∧ b ∈ S ∧
        ((a,b) ∈ (x,y)::es ∨ (b,a) ∈ (x,y)::es) := by
      intro hm
      obtain ⟨ha,hb,he⟩ := ih hm
      exact ⟨ha,hb,he.imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)⟩
    split at h
    · next hxy =>
      simp only [List.mem_cons,Prod.mk.injEq] at h
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|h
      · exact ⟨hxy.1,hxy.2,.inl (by simp)⟩
      · exact ⟨hxy.2,hxy.1,.inr (by simp)⟩
      · exact ht h
    · exact ht h

theorem internal_nodup {n : Nat} (S : List Nat) {E : Edges}
    (he : ∀ e ∈ E, e.1 < e.2 ∧ e.2 < n) (hn : E.Nodup) :
    (internalPairs S E).Nodup := by
  induction E with
  | nil => exact List.nodup_nil
  | cons p es ih =>
    obtain ⟨x,y⟩ := p
    have hxy : x < y := (he (x,y) (by simp)).1
    obtain ⟨hnot,ht⟩ := List.nodup_cons.mp hn
    specialize ih (fun e h => he e (by simp [h])) ht
    have hrev : (y,x) ∉ es := by
      intro hm
      have : y < x := (he (y,x) (by simp [hm])).1
      omega
    rw [internalPairs]
    split
    · have h₁ : (x,y) ∉ internalPairs S es := by
        intro hm
        exact (internal_mem hm).2.2.elim hnot hrev
      have h₂ : (y,x) ∉ internalPairs S es := by
        intro hm
        exact (internal_mem hm).2.2.elim hrev hnot
      simp [h₁,h₂,ih, Nat.ne_of_lt hxy]
    · exact ih

def pairSlots (S T : List Nat) : Edges := T.flatMap fun x => (S.erase x).map fun y => (x,y)

theorem pairSlots_length {S T : List Nat} (h : T ⊆ S) :
    (pairSlots S T).length = T.length * (S.length-1) := by
  induction T with
  | nil => simp [pairSlots]
  | cons x T ih =>
    have hx : x ∈ S := h (by simp)
    specialize ih (fun _ hy => h (List.mem_cons_of_mem _ hy))
    simp only [pairSlots,List.flatMap_cons,List.length_append,List.length_map,
      List.length_erase_of_mem hx,List.length_cons,Nat.succ_mul] at ih ⊢
    omega

theorem internal_capacity {n : Nat} (S : List Nat) {E : Edges}
    (he : ∀ e ∈ E, e.1 < e.2 ∧ e.2 < n) (hn : E.Nodup) :
    (internalPairs S E).length ≤ S.length * (S.length-1) := by
  rw [← pairSlots_length (S:=S) (T:=S) (fun _ h => h)]
  apply List.Subperm.length_le
  apply List.subperm_of_subset (internal_nodup S he hn)
  rintro ⟨x,y⟩ hm
  obtain ⟨hx,hy,he'⟩ := internal_mem hm
  have hne : y ≠ x := by
    rcases he' with h|h
    · exact Nat.ne_of_gt (he _ h).1
    · exact Nat.ne_of_lt (he _ h).1
  exact List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨y,(List.mem_erase_of_ne hne).mpr hy,rfl⟩⟩

theorem boundary_small_set {n m d : Nat} {E : Edges} {S : List Nat}
    (hv : Valid n m E) (hs : S.Nodup) (hd : volume S E = d*S.length)
    (hpos : 0 < S.length) (hsmall : S.length ≤ d) : d ≤ boundary S E := by
  have hc := internal_capacity S hv.2.2.1 hv.2.1
  have hvol := volume_formula hs hv.2.2.1
  have h₁ := Nat.mul_le_mul_right (S.length-1) hsmall
  have h₂ : d*(S.length-1) + d = d*S.length := by
    rw [← Nat.mul_succ, show (S.length-1).succ = S.length by omega]
  omega

end Prizmic

#print axioms Prizmic.boundary_small_set
