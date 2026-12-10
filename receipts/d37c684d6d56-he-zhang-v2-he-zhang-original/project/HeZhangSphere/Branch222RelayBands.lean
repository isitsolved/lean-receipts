import HeZhangSphere.Branch222Exits

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600 Branch330
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- At the earlier saddle's height the common fractional peak and the
other integer peak are joined by the later saddle. The early integer
peak stays separate even when the later saddle lies at exactly that height. -/
theorem relay_regions {u v w : Fin n} {p t : Face G}
    (early : MixedExit P r u p w) (late : MixedExit P r v t w) (uv : u ≠ v)
    (order : height P r (center u) ≤ height P r (center v)) :
    let D := fun z : Site G => height P r (center u) < height P r z ∨ z = center v
    Via D (corner t) (center w) ∧ ¬Via D (corner p) (corner t) := by
  dsimp only
  let D := fun z : Site G => height P r (center u) < height P r z ∨ z = center v
  have lift {a z} (e : ExitTo P r v a z) : Via D (center v) z := by
    have hv : D (center v) := Or.inr rfl
    have sub {x : Site G} (h : height P r (center v) < height P r x) : D x := Or.inl (order.trans_lt h)
    exact ⟨hv,(Relation.ReflTransGen.single ⟨e.1,hv,sub e.2.1⟩).trans
      (e.2.2.mono (fun _ _ h => ⟨h.1,sub h.2.1,sub h.2.2⟩))⟩
  obtain ⟨a,b,hp,hw⟩ := late.arms
  have path := via_symm (lift hp)
  have region : Via D (corner t) (center w) := ⟨path.1,path.2.trans (lift hw).2⟩
  exact ⟨region,fun join => early.peer v uv order ⟨join.1,join.2.trans region.2⟩⟩

variable {A B C : List (List (Fin n))}
variable (part : (A ++ B ++ C).Perm G.faces)
variable (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
variable (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
include part ac bc cc qa qb qc

/-- In either floor order the two external integer vacancies can be moved
simultaneously to the actual corners just above their respective saddles.
All lower levels below both arms remain the original potential. -/
theorem relay_vacancies (ra : r.val ∈ A) (sq : r.val.length = 4)
    (none : saddles P r = ∅) {u v w : Fin n} {p t : Face G}
    (pb : p.val ∈ B) (tc : t.val ∈ C) (first : MixedExit P r u p w) (second : MixedExit P r v t w) :
    ∃ (i j : Face G) (F : Fin n → ℚ), i.val ∈ B ∧ j.val ∈ C ∧
      height P r (corner i) = 6*(level P r u + 1) ∧ height P r (corner j) = 6*(level P r v + 1) ∧
      Binary P F ∧ (support P F).card+3 = 2*A.length+B.length ∧
      (∀ x, level P r x ≤ min (level P r u) (level P r v) → F x = initial P r x) ∧
      ∀ g : Face G, occupancyQ P F g = 1 - (if g = r then 1 else 0) -
        (if g = i then 1 else 0) - (if g = j then 1 else 0) := by
  obtain ⟨i,hi,ap⟩ := first.integerArm
  obtain ⟨j,hj,bt⟩ := second.integerArm
  let c := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  have cp := (ap.endpoint P r c proper).1
  have ct := (bt.endpoint P r c proper).1
  obtain ⟨abnd,_,sep⟩ := List.pairwise_append.mp (part.nodup_iff.mpr (faces_nodup G))
  have ab {l} (a : l ∈ A) (b : l ∈ B) := (List.pairwise_append.mp abnd).2.2 l a l b rfl
  have ca {l} (a : l ∈ A) (b : l ∈ C) := sep l (List.mem_append_left _ a) l b rfl
  have cb {l} (b : l ∈ B) (d : l ∈ C) := sep l (List.mem_append_right _ b) l d rfl
  have pA : p.val ∉ A := fun a => ab a pb
  have tA : t.val ∉ A := fun a => ca a tc
  have tB : t.val ∉ B := fun b => cb b tc
  have cr : c r = 0 := by simp [c,classColor,ra]
  have cp' : c p = 1 := by simp [c,classColor,pA,pb]
  have ct' : c t = 2 := by simp [c,classColor,tA,tB]
  change c p = c i at cp
  change c t = c j at ct
  have ci : c i = 1 := cp.symm.trans cp'
  have cj : c j = 2 := ct.symm.trans ct'
  have ib : i.val ∈ B := by
    by_contra out
    by_cases ia : i.val ∈ A <;> simp [c,classColor,ia,out] at ci
    all_goals revert ci; decide
  have jc : j.val ∈ C := by
    have cls := part.mem_iff.mpr (List.mem_toFinset.mp j.property)
    by_contra out
    by_cases ja : j.val ∈ A <;> by_cases jb : j.val ∈ B <;> simp [ja,jb,out] at cls <;> simp [c,classColor,ja,jb] at cj
    all_goals revert cj; decide
  have dif : c i ≠ c j := by rw [ci,cj]; decide
  obtain ⟨F,bin,card,lo,occ⟩ := pair_strands P r c proper ap bt dif
  have old := (no_integer_saddle_profile P r part ac bc cc qa qb qc ra sq none).2.2.2.2
  have rp : r ≠ p := fun e => pA (e ▸ ra)
  have rt : r ≠ t := fun e => tA (e ▸ ra)
  have pt : p ≠ t := fun e => tB (e ▸ pb)
  have sum := three_holes P r rp rt pt first.integer second.integer none (old.trans (balanced_sizes part ac bc cc qa qb qc).2.2.symm)
  rw [initial_support] at card
  refine ⟨i,j,F,ib,jc,hi,hj,bin,by omega,fun x hx => lo x (by omega),?_⟩
  intro g
  rw [occ]
  linarith [sum g]

#print axioms relay_regions
#print axioms relay_vacancies
end HeZhang.FacialMap.Sphere.Branch222
