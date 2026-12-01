import Insertion

namespace ProgressionColours.Insertion

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

private theorem new_obstructions : ∀ p : Fin 78, ∃ q ∈ ([A,B,C] : List Query),
    low (insertAt p 7 q.1) (insertAt p 7 (q.1.val+q.2.val)) (insertAt p 7 (q.1.val+2*q.2.val))
      (insertAt p 7 (q.1.val+3*q.2.val))=true := by
  have t : ∀ p : Fin 78,
      (fun q : Query => low (insertAt p 7 q.1) (insertAt p 7 (q.1.val+q.2.val))
        (insertAt p 7 (q.1.val+2*q.2.val)) (insertAt p 7 (q.1.val+3*q.2.val))) A = true ∨
      (fun q : Query => low (insertAt p 7 q.1) (insertAt p 7 (q.1.val+q.2.val))
        (insertAt p 7 (q.1.val+2*q.2.val)) (insertAt p 7 (q.1.val+3*q.2.val))) B = true ∨
      (fun q : Query => low (insertAt p 7 q.1) (insertAt p 7 (q.1.val+q.2.val))
        (insertAt p 7 (q.1.val+2*q.2.val)) (insertAt p 7 (q.1.val+3*q.2.val))) C = true := by decide
  intro p
  rcases t p with ha|hb|hc
  · exact ⟨A,by simp,ha⟩
  · exact ⟨B,by simp,hb⟩
  · exact ⟨C,by simp,hc⟩

private theorem four_low {u v w z : ℕ} (h : low u v w z=true) :
    ∃ a b, (u=a ∨ u=b) ∧ (v=a ∨ v=b) ∧ (w=a ∨ w=b) ∧ (z=a ∨ z=b) := by
  simp [low] at h
  by_cases hv : u=v
  · by_cases hw : u=w
    · exact ⟨u,z,by grind⟩
    · exact ⟨u,w,by grind⟩
  · exact ⟨u,v,by grind⟩

private theorem spare_invalid (p : Fin 78) : ¬ Valid 78 2 (insertAt p 7) := by
  intro hv
  obtain ⟨q,hq,hl⟩ := new_obstructions p
  have bounds : 0<q.2.val ∧ q.1.val+3*q.2.val<78 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl <;> decide
  obtain ⟨u,v,h⟩ := four_low hl
  obtain ⟨x,hx,hu,hv'⟩ := hv _ _ bounds.1 bounds.2 u v
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
  have := Finset.mem_range.mp hj
  have dis : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases dis with rfl|rfl|rfl|rfl <;> simp_all

private theorem old_small (i : ℕ) : old i<7 := by
  by_cases hi : i<77
  · exact (by decide : ∀ j : Fin 77, old j.val<7) ⟨i,hi⟩
  · have hs : word.size=77 := by decide
    have ho : word[i]?=none := Array.getElem?_eq_none (by omega)
    simp [old,ho]

theorem insertion_any_colour (p : Fin 78) (col : ℕ) : ¬ Valid 78 2 (insertAt p col) := by
  by_cases h : col<7
  · exact no_single_insertion p ⟨col,h⟩
  intro hv
  let relabel (x : ℕ) := if x=7 then col else x
  have eq (i : ℕ) : insertAt p col i = relabel (insertAt p 7 i) := by
    have keep (j : ℕ) : relabel (old j) = old j := by
      have ne : old j≠7 := by have := old_small j;omega
      simp [relabel,ne]
    by_cases hlt : i<p
    · simp [insertAt,hlt,keep]
    · by_cases he : i=p
      · simp [insertAt,he,relabel]
      · simp [insertAt,hlt,he,keep]
  apply spare_invalid p
  intro a d hd hi u v
  obtain ⟨x,hx,hu,hv'⟩ := hv a d hd hi (relabel u) (relabel v)
  rw [eq] at hu hv'
  exact ⟨x,hx,fun h => hu (congrArg relabel h),fun h => hv' (congrArg relabel h)⟩

end ProgressionColours.Insertion
