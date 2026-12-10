import HeZhang.ClarPacking

namespace HeZhang.FacialMap
variable {n : Nat} {G : Map n}

private def matched (M : Perfect G) (d : Fin n × Fin n) := M.mate d.1 == d.2

private theorem per_face (M : Perfect G) (f : List (Fin n)) (hf : f.Nodup)
    (ha : alternating M f) : f.length ≤ 2*((darts f).countP (matched M)) := by
  let ds := (darts f).filter (matched M)
  have h := packing_length f (ds.map Prod.fst ++ ds.map Prod.snd) hf (by
    intro x hx
    obtain ⟨⟨u,v⟩,hd,h⟩ := ha x hx
    change (u = x ∧ v = M.mate x) ∨ (v = x ∧ u = M.mate x) at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · apply List.mem_append_left
      exact List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨hd,by simp [matched]⟩,rfl⟩
    · apply List.mem_append_right
      exact List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨hd,by simp [matched,M.invol]⟩,rfl⟩)
  simpa [ds,List.countP_eq_length_filter,Nat.two_mul] using h

private theorem count_once {V : Type} [DecidableEq V] (vs : List V) (x : V) (nd : vs.Nodup)
    (mem : x ∈ vs) : vs.countP (fun y => x == y) = 1 := by
  induction vs with
  | nil => simp at mem
  | cons v vs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    by_cases eq : x = v
    · subst v
      have z : vs.countP (fun y => x == y) = 0 := List.countP_eq_zero.mpr (by
        intro y hy; simp; exact fun h => fresh (h ▸ hy))
      simp [List.countP_cons,z]
    · have tail : x ∈ vs := (List.mem_cons.mp mem).resolve_left eq
      simp [List.countP_cons,eq,ih rest tail]

private theorem total_matched (M : Perfect G) :
    (G.faces.flatMap darts).countP (matched M) = n := by
  rw [G.embedding.countP_eq]
  have total (vs : List (Fin n)) :
      (vs.flatMap fun v => (G.neighbors v).map (v, ·)).countP (matched M) = vs.length := by
    induction vs with
    | nil => rfl
    | cons v vs ih =>
      simp only [List.flatMap_cons,List.countP_append,List.countP_map,ih,List.length_cons]
      have h := count_once _ _ (G.simple v).1 (M.adjacent v)
      change (G.neighbors v).countP (fun y => M.mate v == y) + vs.length = _
      omega
  simpa using total (List.finRange n)

private theorem incidence_packing (M : Perfect G) (fs pool : List (List (Fin n)))
    (hd : fs.Nodup) (hm : ∀ f ∈ fs, f ∈ pool)
    (ha : ∀ f ∈ fs, f.Nodup ∧ alternating M f) :
    fs.flatten.length ≤ 2*((pool.flatMap darts).countP (matched M)) := by
  letI : BEq (List (Fin n)) := instBEqOfDecidableEq
  induction fs generalizing pool with
  | nil => simp
  | cons f fs ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp hd
    have present := hm f (by simp)
    have small := ih (pool.erase f) nd (fun g hg => (List.mem_erase_of_ne
      (show g ≠ f from fun e => fresh (e ▸ hg))).mpr (hm g (by simp [hg])))
      (fun g hg => ha g (by simp [hg]))
    have perm : pool.Perm (f :: pool.erase f) := List.perm_cons_erase present
    have p := perm.flatMap_right darts
    rw [p.countP_eq]
    obtain ⟨ndf,alt⟩ := ha f (by simp)
    have one := per_face M f ndf alt
    simp only [List.flatten_cons,List.length_append,List.flatMap_cons,List.countP_append]
    rw [Nat.mul_add]
    exact Nat.add_le_add one small

theorem fries_packing_bound (k : Nat) (hk : faceSize G false k) : 3*k ≤ n+6 := by
  obtain ⟨M,fs,nd,rfl,faces,_⟩ := hk
  have hm := fun f hf => (faces f hf).1
  have cap := incidence_packing M fs G.faces nd hm
    (fun f hf => ⟨(G.facial f (hm f hf)).1,(faces f hf).2⟩)
  rw [total_matched] at cap
  have h := boundary_count fs (fun f hf => (G.facial f (hm f hf)).2)
  have sq := square_capacity G fs nd hm
  have : (fs.flatMap darts).length = fs.flatten.length := by
    simp [List.length_flatMap, Function.comp_def, darts_length]
  omega

theorem fries_le_two_colors (A B C : List (List (Fin n)))
    (partition : (A ++ B ++ C).Perm G.faces)
    (aCover : CoversOnce A) (bCover : CoversOnce B) (cCover : CoversOnce C)
    (ab : B.length ≤ A.length) (bc : C.length ≤ B.length)
    (k : Nat) (hk : faceSize G false k) : k ≤ A.length + B.length := by
  have h := ordered_face_quotas G A B C partition aCover bCover cCover ab bc
  have a := color_incidence G A (fun f hf => partition.mem_iff.mp (by simp [hf])) aCover
  have b := color_incidence G B (fun f hf => partition.mem_iff.mp (by simp [hf])) bCover
  have cap := fries_packing_bound k hk
  rcases h with h | h | h | h <;> obtain ⟨ha,hb,_,_⟩ := h <;> omega

end HeZhang.FacialMap
#print axioms HeZhang.FacialMap.fries_packing_bound
#print axioms HeZhang.FacialMap.fries_le_two_colors
