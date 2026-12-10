import HeZhangSphere.Branch222SourceRelay

namespace HeZhang.FacialMap.Sphere.Branch222
open Matrix
open scoped BigOperators Matrix
variable {n : ℕ} {G : Map n}

private theorem three_nonzero {a b c : ZMod 3} (an : a ≠ 0) (bn : b ≠ 0) (cn : c ≠ 0) (zero : a+b+c = 0) :
    a = b ∧ a = c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    first | exact ⟨rfl,rfl⟩ | exact False.elim (an rfl) | exact False.elim (bn rfl) |
      exact False.elim (cn rfl) | exact False.elim ((show ¬ _ from by decide) zero)

/-- The proper three-coloring proceeds in one cyclic order on all
bipartition-oriented dual edges. -/
theorem cyclic_order (P : Bipartition G) (c : Face G → ZMod 3)
    (proper : ∀ e, c (left G e) ≠ c (right G e)) :
    ∃ sign : ZMod 3, sign ≠ 0 ∧ ∀ e : Edge G, c (tail P e) - c (head P e) = sign := by
  classical
  let delta (d : Dart G) := c (faceOf G d) - c (faceOf G (reverseDart G d))
  have anti (d : Dart G) : delta (reverseDart G d) = -delta d := by simp [delta,neg_sub]
  have nz (d : Dart G) : delta d ≠ 0 := by
    obtain ⟨e,rfl⟩ := (orientations G).surjective d
    cases e with
    | inl e => exact sub_ne_zero.mpr (proper e)
    | inr e => exact (anti e.val).symm ▸ neg_ne_zero.mpr (sub_ne_zero.mpr (proper e))
  have closed : (fun e : Edge G => delta e.val) ∈ LinearMap.ker (incidence (src G) (dst G))ᵀ.mulVecLin := by
    rw [←dual_exactness]
    refine ⟨c,funext ?_⟩
    intro e
    exact incidence_apply (left G) (right G) c e
  have star (x : Fin n) (d f : Dart G) (dx : d.val.1 = x) (fx : f.val.1 = x) : delta d = delta f := by
    let S := Finset.univ.filter (fun d : Dart G => d.val.1 = x)
    have eq := congrFun (LinearMap.mem_ker.mp closed) x
    change (((incidence (src G) (dst G))ᵀ).mulVecLin (fun e => delta e.val)) x = 0 at eq
    rw [show (((incidence (src G) (dst G))ᵀ).mulVecLin (fun e => delta e.val)) x =
      ∑ d : Dart G, if d.val.1 = x then delta d else 0 from sum_orientations G (fun d => d.val.1) x delta (fun e => anti e.val),
      ←Finset.sum_filter] at eq
    change (∑ d ∈ S, delta d) = 0 at eq
    have count := Fintype.card_congr (starEquiv G x)
    rw [Fintype.card_subtype,Fintype.card_coe,List.toFinset_card_of_nodup (G.simple x).1,G.cubic] at count
    change S.card = 3 at count
    obtain ⟨a,b,t,ab,at',bt,shape⟩ := Finset.card_eq_three.mp count
    have dz : d ∈ ({a,b,t} : Finset (Dart G)) := shape ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _,dx⟩
    have fz : f ∈ ({a,b,t} : Finset (Dart G)) := shape ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _,fx⟩
    rw [shape,Finset.sum_insert (by simp [ab,at']),Finset.sum_pair bt] at eq
    have same := three_nonzero (nz a) (nz b) (nz t) (by simpa [add_assoc] using eq)
    simp only [Finset.mem_insert,Finset.mem_singleton] at dz fz
    have sameA (u : Dart G) (on : u = a ∨ u = b ∨ u = t) : delta u = delta a := by
      rcases on with rfl|rfl|rfl
      · rfl
      · exact same.1.symm
      · exact same.2.symm
    exact (sameA d dz).trans (sameA f fz).symm
  have neighbor (x : Fin n) : ∃ y, y ∈ G.neighbors x :=
    List.exists_mem_of_length_pos (show 0 < (G.neighbors x).length by rw [G.cubic]; decide)
  let mark (x : Fin n) := delta (dartOf G (neighbor x).choose_spec)
  have defn (d : Dart G) : mark d.val.1 = delta d :=
    star _ (dartOf G (neighbor d.val.1).choose_spec) d rfl rfl
  let normalized (x : Fin n) := if P.part x then -mark x else mark x
  have agree (e : Edge G) : normalized (src G e) = normalized (dst G e) := by
    have w := P.cross _ _ (adjacent G e.val)
    change P.part (dst G e) = !P.part (src G e) at w
    have srcEq := defn e.val
    have dstEq := (defn (reverseDart G e.val)).trans (anti e.val)
    change mark (src G e) = _ at srcEq
    change mark (dst G e) = _ at dstEq
    cases b : P.part (src G e) <;> simp [normalized,b,w,srcEq,dstEq]
  let o : Fin n := ⟨0,by have := G.order; omega⟩
  refine ⟨normalized o,?_ ,?_⟩
  · unfold normalized mark; split <;> simp [nz]
  intro e
  rw [←primal_connected G normalized agree (src G e) o]
  change _ = if P.part (src G e) then -mark (src G e) else mark (src G e)
  have markEq := defn e.val
  change mark (src G e) = _ at markEq
  cases b : P.part (src G e) <;> simp [tail,head,b,markEq,delta,left,right,neg_sub]

/-- A pair of colors occurs with a unique direction in the oriented dual. -/
theorem color_pair_direction (P : Bipartition G) (c : Face G → ZMod 3)
    (proper : ∀ e, c (left G e) ≠ c (right G e)) {e f : Edge G}
    (swapOne : c (tail P e) = c (head P f)) (swapTwo : c (head P e) = c (tail P f)) : False := by
  obtain ⟨s,sn,h⟩ := cyclic_order P c proper
  have h' := h e
  rw [swapOne,swapTwo,←neg_sub,h f] at h'
  fin_cases s <;> first | exact sn rfl | exact (show ¬ _ from by decide) h'

#print axioms cyclic_order
end HeZhang.FacialMap.Sphere.Branch222
