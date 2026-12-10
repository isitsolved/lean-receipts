import HeZhangSphere.Branch600Width
import HeZhangSphere.Branch222Vacancies
import HeZhangSphere.Branch330EndBands
import HeZhangSphere.SeamForcing

namespace HeZhang.FacialMap.Sphere.Branch600
open Site Fold
variable {n : Nat} {G : Map n} (P : Bipartition G) (r : Face G)
variable {p : Face G} {f : Fin n → ℚ} {x y : Fin n} {s : Face G → Bool} {k : Nat}

theorem Anchored.peak_pure (a : Anchored P r p f x y) (h : BalancedLevel P r s f x y k) :
    Strict s (s p) y := by
  let m (v : Fin n) : Nat := if v = y then 1 else 0
  have cut : BoundaryAt s m 0 := by
    intro e d
    have exc : ¬atVertex y e := by
      intro inc
      apply d (h.sealed e (Finset.mem_filter.mpr ⟨by simp,?_⟩))
      simp only [anchoredPotential,anchor_load,if_pos inc]
      rcases a.layers.binary e with t|t <;> rw [t] <;> positivity
    have ends := not_or.mp exc
    simp [m,ends]
  exact strict_off_level cut (by simp [m] : m y ≠ 0) a.peakVertex

theorem flat_occupancy (g : Face G) (f : Fin n → ℚ) (j : ℚ) (flat : ∀ v ∈ g.val, f v = j) :
    occupancyQ P f g = 0 := by
  have eq := Branch222.boundary_occupancy P f g
  have z : Branch411.boundaryLoad P f g = 0 := by
    unfold Branch411.boundaryLoad
    rw [show ((darts g.val).map (fun d => if P.part d.1 then f d.2 - f d.1 else f d.1 - f d.2)) =
        (darts g.val).map (fun _ => (0 : ℚ)) from ?_]
    · simp
    · apply List.map_congr_left
      intro d hd
      have m := dart_ends hd
      simp [flat _ m.1,flat _ m.2]
  linarith

theorem Anchored.shore_faces (a : Anchored P r p f x y) (h : BalancedLevel P r s f x y k)
    (g : Face G) : s g = !s r ↔ ∃ v ∈ g.val, highPart (corrected P r f) s (!s r) k v = true := by
  classical
  constructor
  · intro sg
    have ge {t : Face G} (st : s t = !s r) {v} (vt : v ∈ t.val) : k ≤ corrected P r f v := by
      by_contra! low
      have eq := (a.layers.low_incident_root P r h.cut low t vt).symm.trans st
      cases b : s r <;> simp [b] at eq
    have add {v} (vg : v ∈ g.val) (gt : k < corrected P r f v) :
        ∃ w ∈ g.val, highPart (corrected P r f) s (!s r) k w = true :=
      ⟨v,vg,decide_eq_true ⟨gt,sg ▸ strict_off_level h.cut gt.ne' (f := g) vg⟩⟩
    by_cases gp : g = p
    · subst g
      obtain ⟨e,inc,pos⟩ := a.peakBase
      have pure := a.peak_pure P r h
      have side : s (left G e) = !s r := by
        apply Eq.trans _ sg
        apply pure
        rcases inc with eq|eq <;> exact eq ▸ (by first | exact (side_contains (Finset.mem_insert_self _ _ : left G e ∈ sides e)).1 | exact (side_contains (Finset.mem_insert_self _ _ : left G e ∈ sides e)).2)
      have ends := side_contains (Finset.mem_insert_self _ _ : left G e ∈ sides e)
      have lo := ge side ends.1
      have lo' := ge side ends.2
      apply add a.peakVertex
      have cross := P.cross _ _ (adjacent G e.val)
      change P.part (dst G e) = !P.part (src G e) at cross
      unfold load at pos
      rw [←a.layers.cast_corrected P r _,←a.layers.cast_corrected P r _] at pos
      rcases inc with eq|eq
      · rw [eq,a.peakBlack] at pos
        simp only [Bool.false_eq_true,if_false,sub_pos,Nat.cast_lt] at pos
        omega
      · rw [eq,a.peakBlack] at cross
        have wh : P.part (src G e) = true := by cases i : P.part (src G e) <;> simp [i] at cross ⊢
        simp only [wh,if_true,eq,sub_pos,Nat.cast_lt] at pos
        omega
    have gr : g ≠ r := by rintro rfl; cases b : s g <;> simp [b] at sg
    have occ := a.layers.regular g
    simp [gp,gr] at occ
    apply Classical.byContradiction
    intro none
    have flat (v : Fin n) (vg : v ∈ g.val) : f v = (k : ℚ) := by
      have le : corrected P r f v ≤ k := by
        exact le_of_not_gt (fun gt => none (add vg gt))
      rw [←a.layers.cast_corrected P r v,le_antisymm le (ge sg vg)]
    linarith [flat_occupancy P g f k flat]
  · rintro ⟨v,vg,hv⟩
    exact (of_decide_eq_true hv).2 g vg

variable {A B C : List (List (Fin n))}
variable (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
variable (qa : squares A = 6) (qb : squares B = 0) (qc : squares C = 0)

include part ac bc cc qa qb qc in
theorem Anchored.exact_six (a : Anchored P r p f x y) (sq : r.val.length = 4)
    (h : BalancedLevel P r s f x y k) :
    let R := highPart (corrected P r f) s (!s r) k
    boundaryLength (G := G) R = 6 ∧ largeShore R ∧ largeShore (fun v => !R v) := by
  classical
  let R := highPart (corrected P r f) s (!s r) k
  have diff : s r ≠ !s r := by cases b : s r <;> simp
  have faces := a.shore_faces P r h
  have outside (v : Fin n) (vr : v ∈ r.val) : R v = false := by
    cases t : R v
    · rfl
    · exact False.elim (diff ((of_decide_eq_true t).2 r vr))
  obtain ⟨_,_,_,v,d,vd⟩ := (by
    obtain ⟨v,vm⟩ := List.exists_mem_of_length_pos (show 0 < r.val.length by omega)
    obtain ⟨u,w,uw,tu,tw⟩ := two_neighbors (List.mem_toFinset.mp r.property) vm
    exact ⟨v,u,w,(touch_ends tu).2,(touch_ends tw).2,uw⟩ :
      ∃ v u w : Fin n, u ∈ r.val ∧ w ∈ r.val ∧ u ≠ w)
  have low : largeShore (fun v => !R v) := ⟨_,_,by simp [outside _ v],by simp [outside _ d],vd⟩
  obtain ⟨g,sg⟩ : ∃ g, s g = !s r := by
    cases b : s r
    · exact h.yes
    · exact h.no
  obtain ⟨v,_,rv⟩ := (faces g).mp sg
  change R v = true at rv
  have high : largeShore R := by
    apply Classical.byContradiction
    intro small
    have single (w) (rw' : R w = true) : w = v := by exact Classical.byContradiction (fun ne => small ⟨w,v,rw',rv,ne⟩)
    have facial : ∀ t : Face G, s t = !s r ↔ v ∈ t.val := by
      intro t
      rw [faces]
      exact ⟨fun ⟨w,wt,rw'⟩ => single w rw' ▸ wt,fun vt => ⟨v,vt,rv⟩⟩
    have ch := Branch330.facial_shore_charge (P := P) v s (!s r) facial
    rw [h.zero] at ch
    cases b : P.part v <;> simp [b] at ch
  have nz : boundaryLength (G := G) R ≠ 0 := by
    intro z
    obtain ⟨w,_,rw',_,_⟩ := low
    have eq := empty_boundary_constant R z v w
    simp_all
  have nt : boundaryLength (G := G) R ≠ 3 := by
    intro three
    have forced := forcing_budget_lower part ac bc cc (Seam.complete_of_three_cut P R three high low)
    have size := (quota_geometry part ac bc cc qa qb qc).2.2.1
    omega
  have mass := a.layers.plateau_mass P r h.cut (h.zero _)
  have lim := a.width_six P r sq h
  change (boundaryLength (G := G) R : ℤ) = _ at mass
  change boundaryLength (G := G) R ≤ 6 at lim
  change boundaryLength (G := G) R = 6 ∧ _
  exact ⟨by omega,high,low⟩

end HeZhang.FacialMap.Sphere.Branch600
#print axioms HeZhang.FacialMap.Sphere.Branch600.Anchored.exact_six
