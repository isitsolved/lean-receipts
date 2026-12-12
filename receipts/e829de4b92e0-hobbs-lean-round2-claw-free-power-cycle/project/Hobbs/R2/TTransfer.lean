import Hobbs.R2.TPlan

/-! The transfer lemma used for every transition, including the cases
with no surviving successor. Weights are integers and the auxiliary
coordinates lower-bound the number of uncompressed edges. -/
namespace Hobbs.MiddleGraph.Plan
open Hobbs.Expressions
variable {z : Plan} {x : Nat → Int}

def Agrees (z : Plan) (x : Nat → Int) (r : Family) :=
  ∀ c ∈ z.fresh, c ∈ r ↔ (weight c).eval x ≤ 20

structure Data (z : Plan) (x : Nat → Int) : Prop where
  bound : Bounded (2*z.n) x
  point : ∀ i < z.n, 1 ≤ x i ∧ x i ≤ 2*x (z.n+i)
  fixed : ∀ c ∈ z.old,
    if c ∈ z.low then 17 ≤ (weight c).eval x ∧ (weight c).eval x ≤ 20 ∧
      (total z.n c).eval x ≤ 31
    else 33 ≤ (weight c).eval x ∧ (weight c).eval x ≤ 42
  dynamic : ∀ c ∈ z.fresh,
    (17 ≤ (weight c).eval x ∧ (weight c).eval x ≤ 20 ∧ (total z.n c).eval x ≤ 31) ∨
    (33 ≤ (weight c).eval x ∧ (weight c).eval x ≤ 42)
  appears : ∃ c ∈ z.fresh, (weight c).eval x ≤ 20

theorem Data.initial (d : Data z x) : Satisfied x z.basics := by
  intro a ha
  rw [basics,List.mem_append,List.mem_append] at ha
  rcases ha with (h|h)|h
  · obtain ⟨i,im,mem⟩ := List.mem_flatMap.mp h
    have hi := d.point i (List.mem_range.mp im)
    simp only [unitRows,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · change 1 + -(x i) ≤ 0
      omega
    · change x i + -(2*x (z.n+i)) ≤ 0
      omega
  · obtain ⟨c,hc,m⟩ := List.mem_flatMap.mp h
    have hi := d.fixed c hc
    rw [previous] at m
    split at hi <;> rename_i hx
    · simp only [if_pos hx,List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl|rfl
      · change 17 + -((weight c).eval x) ≤ 0
        omega
      · change (weight c).eval x + -20 ≤ 0
        omega
      · change (total z.n c).eval x + -31 ≤ 0
        omega
    · simp only [if_neg hx,List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl
      · change 33 + -((weight c).eval x) ≤ 0
        omega
      · change (weight c).eval x + -42 ≤ 0
        omega
  · obtain ⟨c,hc,m⟩ := List.mem_flatMap.mp h
    have hi := d.dynamic c hc
    simp only [bounds,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl
    · change 17 + -((weight c).eval x) ≤ 0
      omega
    · change (weight c).eval x + -42 ≤ 0
      omega

theorem Data.option (d : Data z x)
    (no : ¬ ∃ r ∈ z.targets, z.Agrees x r) {ds} (h : ds ∈ z.choices) :
    Covers x ds := by
  rw [choices,List.mem_append,List.mem_append] at h
  rcases h with (h|h)|h
  · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp h
    rcases d.dynamic c hc with s|l
    · refine ⟨_,List.mem_cons_self,?_⟩
      intro a ha
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl
      · change (weight c).eval x + -20 ≤ 0
        omega
      · change (total z.n c).eval x + -31 ≤ 0
        omega
    · refine ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,?_⟩
      intro a ha
      rw [List.mem_singleton.mp ha]
      change 33 + -((weight c).eval x) ≤ 0
      omega
  · rw [List.mem_singleton.mp h]
    obtain ⟨c,hc,lt⟩ := d.appears
    refine ⟨_,List.mem_map.mpr ⟨c,hc,rfl⟩,?_⟩
    intro a ha
    rw [List.mem_singleton.mp ha]
    change (weight c).eval x + -20 ≤ 0
    omega
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
    have missing : ¬ z.Agrees x r := fun hy => no ⟨r,hr,hy⟩
    unfold Agrees at missing
    have bad := Classical.not_forall.mp missing
    obtain ⟨c,hc⟩ := bad
    have mem : c ∈ z.fresh := Classical.byContradiction (fun m => hc (fun h => (m h).elim))
    have ht := d.dynamic c mem
    refine ⟨_,List.mem_map.mpr ⟨c,mem,rfl⟩,?_⟩
    intro a ha
    rw [List.mem_singleton.mp ha]
    by_cases u : c ∈ r
    · have lt : ¬ (weight c).eval x ≤ 20 := fun t => hc (fun _ => ⟨fun _ => t,fun _ => u⟩)
      rw [if_pos u]
      change 33 + -((weight c).eval x) ≤ 0
      omega
    · have lt : (weight c).eval x ≤ 20 :=
        Classical.byContradiction (fun t => hc (fun _ => ⟨fun q => (u q).elim,fun q => (t q).elim⟩))
      rw [if_neg u]
      change (weight c).eval x + -20 ≤ 0
      omega

theorem transfer (proof : ¬ z.test.Feasible) (d : Data z x) :
    ∃ r ∈ z.targets, z.Agrees x r := by
  apply Classical.byContradiction
  intro no
  apply proof
  refine ⟨x,d.bound,d.initial,fun i => ?_⟩
  change Covers x (z.choices[i]?.getD [[]])
  cases h : z.choices[i]? with
  | some y => exact d.option no (List.mem_of_getElem? h)
  | none => exact ⟨[],by simp,fun _ e => by simp at e⟩

#print axioms transfer
end Hobbs.MiddleGraph.Plan
