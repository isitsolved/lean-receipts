import PolyBasic

namespace CubeCells

private def farther (r : ℚ) : ℚ := if 0 ≤ r then r+1 else r-1

private theorem farther_abs (r : ℚ) : |farther r|=|r|+1 := by
  unfold farther
  split_ifs with h
  · rw [abs_of_nonneg h,abs_of_nonneg (by linarith)]
  · rw [abs_of_neg (lt_of_not_ge h),abs_of_neg (by linarith)]
    ring

private def push (x : Pt) (d : Fin 3) : Pt := Function.update x d (farther (x d))

private theorem push_adj (x : Pt) (d : Fin 3) : Adj x (push x d) := by
  refine ⟨d,?_,fun k hk => Function.update_of_ne hk _ _⟩
  simp only [push,Function.update_self,farther]
  split_ifs <;> norm_num

private theorem push_free (x : Pt) (d : Fin 3) (hmax : ∀i, |x i| ≤ |x d|)
    (hf : Free x) : Free (push x d) := by
  intro g h eq
  apply hf
  ext i
  have hi := congrFun eq i
  change sign (g.2 i) * push x d (g.1 i) = sign (h.2 i) * push x d (h.1 i) at hi
  have he_abs : |push x d (g.1 i)|=|push x d (h.1 i)| := by
    have ha := congrArg abs hi
    simp only [abs_mul] at ha
    have hs (b : Bool) : |sign b|=1 := by cases b <;> norm_num [sign]
    simpa only [hs,one_mul] using ha
  have hm (j k : Fin 3) (abs_eq : |push x d j|=|push x d k|) (hj : j=d) : k=d := by
    by_contra hk
    rw [hj,push,Function.update_self,Function.update_of_ne hk,farther_abs] at abs_eq
    linarith [hmax k]
  by_cases hg : g.1 i=d
  · have hh := hm _ _ he_abs hg
    rw [hg,hh] at hi
    simp only [push,Function.update_self] at hi
    have hn : farther (x d) ≠ 0 := by
      intro hz
      have := farther_abs (x d)
      rw [hz,abs_zero] at this
      linarith [abs_nonneg (x d)]
    have hs := mul_right_cancel₀ hn hi
    simp only [act,hg,hh,hs]
  · have hh : h.1 i≠d := fun hh => hg (hm _ _ he_abs.symm hh)
    simpa only [act,push,Function.update_of_ne hg,Function.update_of_ne hh] using hi

/-- Every finite polycube with a free cell has an adjacent free exterior
cell. In this assertion the underlying set need not be connected. -/
theorem free_exterior (S : Finset Pt) (h : ∃x∈S, Free x) :
    ∃x∈S, ∃y∉S, Adj x y ∧ Free y := by
  classical
  let A := (S.filter Free) ×ˢ (Finset.univ : Finset (Fin 3))
  obtain ⟨x,hx,hfree⟩ := h
  have hA : A.Nonempty := ⟨(x,0),Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hx,hfree⟩,Finset.mem_univ _⟩⟩
  obtain ⟨⟨v,d⟩,hvd,hm⟩ := A.exists_max_image (fun p => |p.1 p.2|) hA
  have hv := (Finset.mem_product.mp hvd).1
  obtain ⟨hvs,hvf⟩ := Finset.mem_filter.mp hv
  have hmax (i : Fin 3) : |v i| ≤ |v d| :=
    hm (v,i) (Finset.mem_product.mpr ⟨hv,Finset.mem_univ _⟩)
  have hnew := push_free v d hmax hvf
  refine ⟨v,hvs,push v d,?_,push_adj v d,hnew⟩
  intro hi
  have bad := hm (push v d,d) (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hi,hnew⟩,Finset.mem_univ _⟩)
  change |push v d d| ≤ |v d| at bad
  rw [push,Function.update_self,farther_abs] at bad
  linarith

/-- The additional 48 cells form one orbit. All old cells stay connected
and every new cell is attached to an old face neighbor. -/
theorem grow (S : Finset Pt) (hp : Polycube S) (hfull : Full S) (hfree : ∃ x∈S, Free x) :
    ∃ y, Free y ∧ Disjoint S (orbit y) ∧
      Polycube (S ∪ orbit y) ∧ Full (S ∪ orbit y) := by
  obtain ⟨x,hx,y,hy,had,hyf⟩ := free_exterior S hfree
  refine ⟨y,hyf,?_,?_,?_⟩
  · refine Finset.disjoint_left.mpr (fun z hz hzo => ?_)
    obtain ⟨g,rfl⟩ := mem_orbit.mp hzo
    exact hy (by simpa only [act_inv] using hfull (invSym g) (act g y) hz)
  · obtain ⟨root,hr,hrp⟩ := hp
    refine ⟨root,Finset.mem_union_left _ hr,fun z hz => ?_⟩
    obtain old|new := Finset.mem_union.mp hz
    · exact (hrp z old).mono Finset.subset_union_left
    · obtain ⟨g,rfl⟩ := mem_orbit.mp new
      exact .step ((hrp (act g x) (hfull g x hx)).mono Finset.subset_union_left) hz (adj_act g had)
  · intro g z hz
    obtain old|new := Finset.mem_union.mp hz
    · exact Finset.mem_union_left _ (hfull g z old)
    · exact Finset.mem_union_right _ (act_orbit_mem g new)

end CubeCells
