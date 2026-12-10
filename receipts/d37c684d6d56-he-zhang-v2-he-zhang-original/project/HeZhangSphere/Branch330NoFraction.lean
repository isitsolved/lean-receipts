import HeZhangSphere.Branch330Peaks
import HeZhangSphere.Branch600Repair

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600 Classical
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- One budget counts the two site types without double counting equal heights. -/
theorem saddle_counts (sq : r.val.length = 4) :
    (Finset.univ.filter (fun g : Face G => 2 ≤ arity P r g)).card +
    (Finset.univ.filter (fun x : Fin n => Critical P r (center x))).card ≤ 2 := by
  classical
  let C := Finset.univ.filter (fun g : Face G => 2 ≤ arity P r g)
  let F := Finset.univ.filter (fun x : Fin n => Critical P r (center x))
  let S := C.image corner ∪ F.image center
  have bound := joint_budget P r sq (S := S) (by
    intro z h
    rcases Finset.mem_union.mp h with a|b
    · obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp a
      exact (Finset.mem_filter.mp hq).2
    · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp b
      exact (Finset.mem_filter.mp hx).2)
  have ds : Disjoint (C.image corner) (F.image center) := by
    apply Finset.disjoint_left.mpr
    rintro z hz hw
    obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨_,_,e⟩ := Finset.mem_image.mp hw
    cases e
  dsimp only [S] at bound
  rwa [Finset.card_union_of_disjoint ds,Finset.card_image_of_injective _ (fun _ _ => Site.corner.inj),
    Finset.card_image_of_injective _ (fun _ _ => Site.center.inj)] at bound

/-- Every actual integer saddle in the no-fractional-saddle case can be
repaired up a monochromatic ascent to an actual higher A peak. The binary
support and its cost refer to the same constructed potential. -/
theorem integer_repair {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : ∀ x : Fin n, ¬ Critical P r (center x))
    {s : Face G} (saddle : 2 ≤ arity P r s) :
    ∃ (p : Face G) (f : Fin n → ℚ), p.val ∈ A ∧ arity P r p = 0 ∧
      height P r (corner s) < height P r (corner p) ∧ Binary P f ∧
      (supp P f).card + 3 = 2*A.length+B.length ∧
      (∀ x, level P r x < height P r (corner s)/6 → f x = initial P r x) ∧
      ∀ g, occupancyQ P f g = arity P r g + (if g = p then 1 else 0) - (if g = s then 1 else 0) := by
  classical
  have count := fractional_peaks_le P r part ac bc cc qa qb qc ra sq
  simp [none] at count
  obtain ⟨dest,path⟩ := saddle_strand P r saddle
  let c := classColor (G := G) A B
  have prop := classColor_proper part ac bc cc
  have ep := path.endpoint P r c prop
  cases dest with
  | center x =>
    have npeak : ¬ CenterPeak P r x := by
      by_contra pk
      have hit : x ∈ Finset.univ.filter (fun x : Fin n => decide (CenterPeak P r x)) := by simp [pk]
      simp_all
    exact False.elim (npeak ep)
  | corner p =>
    have cs := saddle_root_color P r c prop saddle
    have ca : c p = 0 := ep.1.trans (cs.trans (by simp [c,classColor,ra]))
    have pa : p.val ∈ A := by
      by_contra h
      by_cases b : p.val ∈ B <;> simp [c,classColor,h,b] at ca
      all_goals revert ca; decide
    have monot {q v} (route : Strand P r q v) (a : Face G) :
        v = corner a → (q = a ∨ height P r (corner q) < height P r (corner a)) := by
      induction route with
      | peak z => intro eq; exact Or.inl (Site.corner.inj eq)
      | blackEnd | whiteEnd => simp
      | extend step path ih =>
        intro e
        have up := step.rise
        rcases ih e with eq|lt
        · subst_vars; right; omega
        · right; omega
    have strictly := (monot path p rfl).resolve_left (fun eq => by have := ep.2; subst s; omega)
    obtain ⟨f,unit,card,low,occ⟩ := path.repair P r
    have orig : supp P (initial P r) = Finset.univ.filter (selected P r) := by
      ext e
      change (e ∈ Finset.univ.filter (fun e => 0 < load P (fun x => (level P r x : ℚ)) e)) ↔ _
      by_cases h : selected P r e <;> simp [height_load,h]
    have budget := (exact_profile P r part ac bc cc qa qb qc ra sq).2.2.2
    exact ⟨p,f,pa,ep.2,strictly,unit,by rw [card,orig]; exact budget,low,occ⟩

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.saddle_counts
#print axioms HeZhang.FacialMap.Sphere.Branch330.integer_repair
