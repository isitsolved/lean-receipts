import PolyCenter

namespace CubeCells
noncomputable section
open Classical

theorem Reach.lattice {S : Finset Pt} {x y : Pt} (h : Reach S x y) :
    ∀ i, ∃ d : ℤ, y i-x i=d := by
  induction h with
  | same => intro i; exact ⟨0,by simp⟩
  | @step a b _ hb hstep ih =>
    obtain ⟨j,hstep,hrest⟩ := hstep
    intro i
    obtain ⟨d,hd⟩ := ih i
    by_cases hi : i=j
    · subst i
      rcases le_or_gt 0 (b j-a j) with hpos|hneg
      · rw [abs_of_nonneg hpos] at hstep
        refine ⟨d+1,?_⟩; push_cast; linarith
      · rw [abs_of_neg hneg] at hstep
        refine ⟨d-1,?_⟩; push_cast; linarith
    · exact ⟨d,by rwa [hrest _ hi]⟩

/-- Every face-connected configuration in rational coordinates is a
translate of integer lattice cells. -/
theorem translated_lattice {S : Finset Pt} (h : Polycube S) :
    ∃ t : Pt, ∀ y∈S, ∃ z : Fin 3 → ℤ, ∀i, y i = t i+z i := by
  obtain ⟨t,ht,hr⟩ := h
  refine ⟨t,fun y hy => ?_⟩
  choose z hz using (hr y hy).lattice
  exact ⟨z,fun i => by linarith [hz i]⟩

private def axial (n : ℕ) (i : Fin 3) : ℚ := if i=0 then n else 0

private theorem axial_inj : Function.Injective axial := by
  intro a b he
  have h := congrFun he 0
  simpa [axial] using h

private theorem has_poly (n : ℕ) : ∃S : Finset Pt, Polycube S ∧ S.card=n+1 := by
  let S := (Finset.range (n+1)).image axial
  have mem (k : ℕ) (h : k≤n) : axial k∈S :=
    Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
  refine ⟨S,⟨axial 0,mem 0 (Nat.zero_le _),?_⟩,?_⟩
  · intro z hz
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hz
    have hkn := Finset.mem_range.mp hk
    have path (m : ℕ) (hm : m≤n) : Reach S (axial 0) (axial m) := by
      induction m with
      | zero => exact .same
      | succ m ih =>
        refine .step (ih (by omega)) (mem _ hm) ⟨0,?_,?_⟩
        · simp [axial]
        · intro i hi; simp [axial,hi]
    exact path _ (by omega)
  · rw [Finset.card_image_of_injective _ axial_inj,Finset.card_range]

def feasible (n k : ℕ) : Prop := ∃S : Finset Pt, Polycube S ∧ S.card=n ∧ nclasses (centered S)=k

private theorem exists_feasible (n : ℕ) : ∃ k, feasible (n+1) k := by
  obtain ⟨S,hS,hc⟩ := has_poly n
  exact ⟨_,S,hS,hc,rfl⟩

/-- Least number of distinct orbits of a polycube with n cells. The
barycenter equivalence theorem includes all translational placements of
each signed permutation. The n=0 extension is immaterial to the tail. -/
def minimumClasses : ℕ → ℕ
  | 0 => 0
  | n+1 => Nat.find (exists_feasible n)

theorem reflects_minimum (n : ℕ) : feasible (n+1) (minimumClasses (n+1)) :=
  Nat.find_spec (exists_feasible n)

theorem minimum_le {n m : ℕ} (h : feasible n m) : minimumClasses n ≤ m := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ k => exact Nat.find_min' (exists_feasible k) h

/-- Feasible polycubes with a 48-cell orbit and all 48 symmetries. -/
def growingShape (n m : ℕ) : Prop :=
  ∃S : Finset Pt, Polycube S ∧ Full S ∧ (∃x∈S,Free x) ∧ S.card=n ∧ nclasses S=m

theorem minimum_size (n : ℕ) : n≤48*minimumClasses n := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ k =>
    obtain ⟨S,hp,hc,hm⟩ := reflects_minimum k
    have h := size_bound (centered S)
    rwa [hm,card_centered,hc] at h

theorem growing_min {n m : ℕ} (h : growingShape n m) : minimumClasses n ≤ m := by
  obtain ⟨S,hp,hf,_,hc,hm⟩ := h
  apply minimum_le
  refine ⟨S,hp,hc,?_⟩
  obtain ⟨v,hv,_⟩ := hp
  rwa [centered_full hf ⟨v,hv⟩]

theorem optimal_growing (n : ℕ) (h : 47*minimumClasses n<n) :
    growingShape n (minimumClasses n) := by
  cases n with
  | zero => omega
  | succ k =>
    obtain ⟨S,hp,hc,hm⟩ := reflects_minimum k
    have hsize : (centered S).card=k+1 := (card_centered S).trans hc
    obtain ⟨hf,hfree⟩ := high_symmetry (S:=centered S) (by omega)
    exact ⟨centered S,centered_poly hp,hf,hfree,hsize,hm⟩

theorem growing_step {n m : ℕ} (h : growingShape n m) : growingShape (n+48) (m+1) := by
  obtain ⟨S,hp,hf,hfr,rfl,rfl⟩ := h
  obtain ⟨T,htp,htf,htfr,htc,htm⟩ := grow_count hp hf hfr
  exact ⟨T,htp,htf,htfr,htc,htm⟩

end
end CubeCells
