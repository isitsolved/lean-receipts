import HeZhang.SphereDual

namespace HeZhang.FacialMap
variable {n : Nat} (G : Map n)

theorem finRange_nodup (k : Nat) : (List.finRange k).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  have e := congrArg Fin.val eq
  simp at e
  omega

theorem darts_nodup : (G.faces.flatMap darts).Nodup := by
  apply G.embedding.symm.nodup
  apply List.pairwise_flatMap.mpr
  constructor
  · intro x _
    apply List.pairwise_map.mpr
    exact (G.simple x).1.imp (fun h e => h (congrArg Prod.snd e))
  · apply (finRange_nodup n).imp
    intro x y xy a ha b hb eq
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hb
    exact xy (congrArg Prod.fst eq)

private theorem same_face {fs : List (List (Fin n))} (nd : (fs.flatMap darts).Nodup)
    {f g} (hf : f ∈ fs) (hg : g ∈ fs) {d} (df : d ∈ darts f) (dg : d ∈ darts g) :
    f = g := by
  induction fs with
  | nil => simp at hf
  | cons t ts ih =>
    change (darts t ++ ts.flatMap darts).Nodup at nd
    obtain ⟨_,tail,sep⟩ := List.pairwise_append.mp nd
    rcases List.mem_cons.mp hf with rfl|hfTail <;> rcases List.mem_cons.mp hg with rfl|hg
    · rfl
    · exact False.elim (sep _ df _ (List.mem_flatMap.mpr ⟨_,hg,dg⟩) rfl)
    · exact False.elim (sep _ dg _ (List.mem_flatMap.mpr ⟨_,hfTail,df⟩) rfl)
    · exact ih tail hfTail hg

def owner (x y : Fin n) := (G.faces.find? (fun f => (x,y) ∈ darts f)).getD []

theorem owner_of_mem {f} (hf : f ∈ G.faces) {x y} (hd : (x,y) ∈ darts f) :
    owner G x y = f := by
  unfold owner
  cases h : G.faces.find? (fun s => decide ((x,y) ∈ darts s)) with
  | none =>
    have := List.find?_eq_none.mp h f hf
    simp [hd] at this
  | some g =>
    exact same_face (darts_nodup G) (List.mem_of_find?_eq_some h) hf
      (by simpa using List.find?_some h) hd

theorem faces_nodup : G.faces.Nodup := by
  have sep := (List.pairwise_flatMap.mp (darts_nodup G)).2
  apply sep.imp_of_mem
  intro f g hf _ disjoint eq
  subst g
  have len := (G.facial f hf).2
  have pos : 0 < (darts f).length := by rw [darts_length]; omega
  obtain ⟨d,hd⟩ := List.length_pos_iff_exists_mem.mp pos
  exact disjoint d hd d hd rfl

/-- Equality across the two owners of each real primal edge forces a
face label to be constant, the kernel statement for the dual incidence map. -/
theorem dual_kernel {α : Type} (label : List (Fin n) → α)
    (zero : ∀ x y, y ∈ G.neighbors x → label (owner G x y) = label (owner G y x))
    {f g} (hf : f ∈ G.faces) (hg : g ∈ G.faces) : label f = label g := by
  apply dual_constant label _ hf hg
  intro a ha b hb x y da db
  have eq := zero x y (touch_adj ha da)
  rcases da with d|d <;> rcases db with e|e
  · rw [← owner_of_mem G ha d, ← owner_of_mem G hb e]
  · simpa [owner_of_mem G ha d,owner_of_mem G hb e] using eq
  · simpa [owner_of_mem G ha d,owner_of_mem G hb e] using eq.symm
  · rw [← owner_of_mem G ha d, ← owner_of_mem G hb e]

end HeZhang.FacialMap
#print axioms HeZhang.FacialMap.dual_kernel
