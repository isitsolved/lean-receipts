import HeZhangSphere.Branch222IntegerTerminalRays
import HeZhangSphere.Branch411NineStartRim
import HeZhangSphere.Branch600Corners

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600 Branch411 Seam
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

theorem terminal_selected_is_gate {s h} (cut : BoundaryAt s (level P r) h)
    {e : Edge G} {g : Face G} (inc : g ∈ sides e)
    (heightG : height P r (corner g) = 6*(h+1)) (side : s g = !s r)
    (sel : selected P r e) : e ∈ gateEdges G (highShore P r s h) := by
  classical
  let R := highShore P r s h
  have levels := Branch330.selected_at_height P r sel inc
  rw [heightG] at levels
  obtain ⟨sg,dg⟩ := side_contains inc
  have adj : dst G e ∈ G.neighbors (src G e) := adjacent G e.val
  have gap : level P r (src G e) + 1 = level P r (dst G e) ∨
      level P r (dst G e) + 1 = level P r (src G e) := by
    cases c : P.part (src G e)
    · have order := (level_step r adj c).resolve_left sel
      exact Or.inr order.symm
    · have black : P.part (dst G e) = false := by simp [P.cross _ _ adj,c]
      have order := (level_step r (G.symmetric _ _ adj) black).resolve_left sel.symm
      exact Or.inl order.symm
  have notR {v : Fin n} (levelV : level P r v = h) : R v = false := by
    simp [R,highShore,highPart,levelV]
  have yesR {v : Fin n} (vg : v ∈ g.val) (levelV : level P r v = h+1) : R v = true := by
    have gt : h < level P r v := by omega
    exact decide_eq_true ⟨gt,side ▸ strict_off_level cut gt.ne' vg⟩
  apply (gateEdges_iff e).mpr
  change R (src G e) ≠ R (dst G e)
  rcases gap with gt|lt
  · have m : max (level P r (src G e)) (level P r (dst G e)) = level P r (dst G e) :=
      max_eq_right (by omega)
    rw [m] at levels
    simp [notR (show level P r (src G e) = h by omega),yesR dg (show level P r (dst G e) = h+1 by omega)]
  · have m : max (level P r (src G e)) (level P r (dst G e)) = level P r (src G e) :=
      max_eq_left (by omega)
    rw [m] at levels
    simp [notR (show level P r (dst G e) = h by omega),yesR sg (show level P r (src G e) = h+1 by omega)]

/-- Each corner of the old high rim sees its actual whole original
layer load. Faces of the wrong height or outside this shore see no
positive rim load. -/
theorem old_high_rim_face_mass {s h} (cut : BoundaryAt s (level P r) h) (g : Face G) :
    faceMass P (highShore P r s h) g.val =
      if height P r (corner g) = 6*(h+1) ∧ s g = !s r then ↑(arity P r g) else 0 := by
  classical
  let R := highShore P r s h
  let U := gateEdges G R
  obtain ⟨bin,eq,whereR⟩ := old_high_indicator P r cut
  have degree := (Branch330.degree_eq_occupancy P (indicator R) bin g).1
  change supp P (indicator R) = U at eq
  rw [eq,←mass_cast] at degree
  have side {e : Edge G} (eg : tail P e = g) : g ∈ sides e := by
    rw [←eg,Branch330.main_sides P e]
    simp
  have onSide {e : Edge G} (eu : e ∈ U) (gside : g ∈ sides e) : s g = !s r := by
    obtain ⟨srcG,dstG⟩ := side_contains gside
    have ne := (gateEdges_iff e).mp eu
    change R (src G e) ≠ R (dst G e) at ne
    cases u : R (src G e)
    · have hi : R (dst G e) = true := by cases b : R (dst G e) <;> simp_all
      exact (of_decide_eq_true hi).2 g dstG
    · exact (of_decide_eq_true u).2 g srcG
  change faceMass P R g.val = _
  by_cases good : height P r (corner g) = 6*(h+1) ∧ s g = !s r
  · rw [if_pos good]
    have same : Finset.univ.filter (fun e => e ∈ U ∧ tail P e = g) =
        Finset.univ.filter (fun e => e ∈ supp P (Branch600.initial P r) ∧ tail P e = g) := by
      ext e
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      refine and_congr_left (fun eg => ?_)
      have sel : e ∈ supp P (Branch600.initial P r) ↔ selected P r e := by
        simp only [supp,Finset.mem_filter,Finset.mem_univ,true_and]
        change 0 < load P (fun v => (level P r v : ℚ)) e ↔ _
        rw [height_load]
        split <;> simp_all
      rw [sel]
      exact ⟨fun he => (whereR e (eq.symm ▸ he)).1,
        terminal_selected_is_gate P r cut (side eg) good.1 good.2⟩
    have raw := (Branch330.degree_eq_occupancy P (Branch600.initial P r) (initial_binary P r) g).1
    rw [initial_occ] at raw
    rw [same,raw] at degree
    exact_mod_cast degree.symm
  · rw [if_neg good]
    have empty : Finset.univ.filter (fun e => e ∈ U ∧ tail P e = g) = ∅ := by
      apply Finset.eq_empty_of_forall_not_mem
      intro e he
      obtain ⟨eu,eg⟩ := (Finset.mem_filter.mp he).2
      exact good ⟨(whereR e (eq.symm ▸ eu)).2 g (side eg),onSide eu (side eg)⟩
    rw [empty,Finset.card_empty,Nat.cast_zero] at degree
    exact_mod_cast degree.symm

/-- For any actual face class, a constant-level cut has one third of
its old high perimeter counted by that class's next-layer port loads. -/
theorem original_rim_class_mass {s h} (cut : BoundaryAt s (level P r) h)
    {X : List (List (Fin n))} (cov : CoversOnce X) :
    (boundaryLength (G := G) (highShore P r s h) : ℤ) =
      3*(X.map (faceMass P (highShore P r s h))).sum := by
  classical
  let R := highShore P r s h
  let val (v : Fin n) := if R v then spin P v else (0 : ℤ)
  have closed (x y) (hx : R x = true) (adj : y ∈ G.neighbors x) (hy : h+1 ≤ level P r y) : R y = true := by
    obtain ⟨f,_,_,xf,yf,_,_⟩ := edge_faces adj
    have sx := (of_decide_eq_true hx).2 f xf
    exact decide_eq_true ⟨by omega,fun g yg => (strict_off_level cut (by omega : level P r y ≠ h)
      (f := f) yf g yg).trans sx⟩
  have mass := component_mass P r (h+1) R (fun x hx => (of_decide_eq_true hx).1) closed
  have add (xs : List (List (Fin n))) : (xs.map (faceMass P R)).sum = (xs.flatten.map val).sum := by
    induction xs with
    | nil => rfl
    | cons l ls ih => simp [faceMass,List.flatten_cons,List.map_append,List.sum_append,val] at ih ⊢; exact ih
  have total := (add X).trans (cov.map val).sum_eq
  rw [←List.sum_toFinset _ (List.nodup_finRange n)] at total
  rw [show (List.finRange n).toFinset = Finset.univ from by ext; simp] at total
  change _ = ∑ v, val v at total
  rw [total]
  exact mass.symm

#print axioms old_high_rim_face_mass
#print axioms original_rim_class_mass

end HeZhang.FacialMap.Sphere.Branch222
