import HeZhang.FaceQuotas

namespace HeZhang.FacialMap

theorem packing_length {V : Type} [DecidableEq V] (xs ys : List V)
    (hd : xs.Nodup) (contained : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp hd
    have present := contained x (by simp)
    have h := ih (ys.erase x) tail (fun y hy => (List.mem_erase_of_ne
      (show y ≠ x from fun e => fresh (e ▸ hy))).mpr (contained y (by simp [hy])))
    rw [List.length_erase_of_mem present] at h
    have := List.length_pos_of_mem present
    simp only [List.length_cons]
    omega

variable {n : Nat} (G : Map n)

theorem square_capacity (fs : List (List (Fin n))) (hd : fs.Nodup)
    (hm : ∀ f ∈ fs, f ∈ G.faces) : squares fs ≤ 6 := by
  rw [← six_squares G]
  unfold squares
  simp only [List.countP_eq_length_filter]
  apply packing_length _ _ (hd.filter _)
  intro f hf
  obtain ⟨h₁,h₂⟩ := List.mem_filter.mp hf
  exact List.mem_filter.mpr ⟨hm f h₁,h₂⟩

theorem disjoint_capacity (fs : List (List (Fin n))) (hm : ∀ f ∈ fs, f ∈ G.faces)
    (disj : fs.Pairwise (fun f g => ∀ x ∈ f, x ∉ g)) : fs.flatten.length ≤ n := by
  have nd : fs.flatten.Nodup := by
    apply List.pairwise_flatten.mpr
    refine ⟨fun f hf => (G.facial f (hm f hf)).1, disj.imp ?_⟩
    intro f g sep x hx y hy eq
    exact sep x hx (eq ▸ hy)
  simpa using packing_length fs.flatten (List.finRange n) nd (fun x _ => by simp [List.finRange,List.mem_ofFn])

theorem clar_packing_bound (k : Nat) (hk : faceSize G true k) : 6*k ≤ n + 12 := by
  obtain ⟨_,fs,hd,rfl,faces,disj⟩ := hk
  have hm := fun f hf => (faces f hf).1
  have sq := square_capacity G fs hd hm
  have cap := disjoint_capacity G fs hm (disj rfl)
  have len := boundary_count fs (fun f hf => (G.facial f (hm f hf)).2)
  have : (fs.flatMap darts).length = fs.flatten.length := by
    simp [List.length_flatMap, Function.comp_def, darts_length]
  omega

/-- This resolves the Clar upper bound in both classes where the large
color contains at least four squares. -/
theorem clar_le_large_color (A : List (List (Fin n))) (hm : ∀ f ∈ A, f ∈ G.faces)
    (hA : CoversOnce A) (sq : 4 ≤ squares A) (k : Nat) (hk : faceSize G true k) :
    k ≤ A.length := by
  have := color_incidence G A hm hA
  have := clar_packing_bound G k hk
  omega

end HeZhang.FacialMap
#print axioms HeZhang.FacialMap.clar_packing_bound
#print axioms HeZhang.FacialMap.clar_le_large_color
