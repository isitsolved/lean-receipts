import HeZhangSphere.Branch330IntegerLargeCap
import HeZhangSphere.Branch330Inward

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)
variable {A B C : List (List (Fin n))}

/-- No moved vertex belongs to the strict B component. A moved vertex
follows its actual rhombus into an A strand in the other component. -/
theorem IntegerPeakPair.inward_fixed_on_B_component {t : Face G}
    (peaks : IntegerPeakPair P r t A B)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4)
    (saddle : 2 ≤ arity P r t) (none : ∀ v : Fin n, ¬Critical P r (center v))
    {f : Fin n → ℚ} (uses : InwardUses P r t f)
    (fixed : ∀ v, level P r v < height P r (corner t)/6 → f v = initial P r v)
    {v : Fin n}
    (vToB : Via (fun z => height P r (corner t) < height P r z) (center v) (corner peaks.bPeak)) :
    f v = initial P r v := by
  classical
  by_contra ne
  let c := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  have tColor : c t = 0 := (saddle_root_color P r c proper saddle).trans (main_class_A_iff.mpr ra)
  obtain ⟨q,d,b,w,m,qColor,hit⟩ := uses c proper v ne
  let H := height P r (corner t)
  let D (v : Site G) := H < height P r v
  have keep : H/6 ≤ level P r v :=
    le_of_not_gt (fun low => ne (fixed v low))
  have qm := height_mod P r (corner q)
  have tm := height_mod P r (corner t)
  simp [phase] at qm tm
  have band := m.band P r
  have vLevel : level P r v = height P r (corner q)/6 := hit.elim
    (fun eq => eq.symm ▸ band.1) (fun eq => eq.symm ▸ band.2.1)
  have qHigh : H ≤ height P r (corner q) := by unfold H at keep ⊢; omega
  have bHigh : D (center b) := qHigh.trans_lt m.start.high
  have wHigh : D (center w) := by
    have wm := height_mod P r (center w)
    simp [phase,m.white] at wm
    have wl := band.2.1
    unfold level at wl
    change H < height P r (center w)
    omega
  have dHigh : D (corner d) := wHigh.trans m.whiteLow
  have wd : Via D (center w) (corner d) :=
    ⟨wHigh,Relation.ReflTransGen.single ⟨Spoke.back m.target,wHigh,dHigh⟩⟩
  have vd : Via D (center v) (corner d) := hit.elim
    (fun eq => eq.symm ▸ ⟨bHigh,(Relation.ReflTransGen.single ⟨Spoke.across m.across,bHigh,wHigh⟩).trans wd.2⟩)
    (fun eq => eq.symm ▸ wd)
  obtain ⟨z,path⟩ : ∃ z, Strand P r d z := by
    rcases m.continues P r with peak|⟨u,wedge⟩
    · exact ⟨corner d,.peak peak⟩
    · exact wedge_strand P r wedge
  have endpoint := path.endpoint P r c proper
  cases z with
  | center v' =>
    exact no_fractional_center_peak P r part ac bc cc qa qb qc ra sq none v' endpoint
  | corner a =>
    have dA : c d = 0 := (m.same_color P r c proper).symm.trans (qColor.trans tColor)
    have aA : a.val ∈ A := (main_class_A_iff (B := B)).mp (endpoint.1.trans dA)
    have da := strand_above P r path dHigh
    have V : Via D (center v) (corner a) := ⟨vd.1,vd.2.trans da.2⟩
    rcases (peaks.vacancies a).1 endpoint.2 with ar|aa|ap
    · have aHigh : D (corner a) := (via_symm V).1
      rw [ar] at aHigh
      simp [D,H,root_height] at aHigh
    · exact peaks.separate (aa ▸ (show Via D (corner a) (corner peaks.bPeak)
        from ⟨(via_symm V).1,(via_symm V).2.trans vToB.2⟩))
    · exact main_A_not_B part aA (ap.symm ▸ peaks.bColor)

/-- All actual rim centroids of a strict B-component corner stay in its
component because an integral corner strictly above the saddle is at
least one whole level higher. -/
theorem IntegerPeakPair.rim_in_B_component {t g : Face G} (peaks : IntegerPeakPair P r t A B)
    (gToB : Via (fun z => height P r (corner t) < height P r z) (corner g) (corner peaks.bPeak))
    {v : Fin n} (vg : v ∈ g.val) :
    Via (fun z => height P r (corner t) < height P r z) (center v) (corner peaks.bPeak) := by
  have gm := height_mod P r (corner g)
  have tm := height_mod P r (corner t)
  simp [phase] at gm tm
  have h : height P r (corner t) < height P r (corner g) := gToB.1
  have vh : height P r (corner t) < height P r (center v) := by
    have rad := height_of_radius P r vg
    cases co : P.part v <;> simp [phase,co] at rad <;> omega
  exact ⟨vh,(Relation.ReflTransGen.single ⟨Spoke.back vg,vh,h⟩).trans gToB.2⟩

/-- The load of every actual edge incident to a corner in the strict B
component is untouched by the inward repair. -/
theorem IntegerPeakPair.inward_load_fixed_on_B_component {t : Face G}
    (peaks : IntegerPeakPair P r t A B)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4)
    (saddle : 2 ≤ arity P r t) (none : ∀ v : Fin n, ¬Critical P r (center v))
    {f : Fin n → ℚ} (uses : InwardUses P r t f)
    (fixed : ∀ v, level P r v < height P r (corner t)/6 → f v = initial P r v)
    {g : Face G} (gToB : Via (fun z => height P r (corner t) < height P r z) (corner g) (corner peaks.bPeak))
    {e : Edge G} (side : g ∈ sides e) :
    load P f e = load P (initial P r) e := by
  obtain ⟨l,r'⟩ := side_contains side
  have F {v : Fin n} (vg : v ∈ g.val) : f v = initial P r v :=
    peaks.inward_fixed_on_B_component P r part ac bc cc qa qb qc ra sq saddle none uses fixed
      (peaks.rim_in_B_component P r gToB vg)
  unfold load
  rw [F l,F r']

/-- Both incoming and outgoing rim edges of the B peak have zero load
after the inward repair. -/
theorem IntegerPeakPair.inward_zero_on_B_peak {t : Face G}
    (peaks : IntegerPeakPair P r t A B)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4)
    (saddle : 2 ≤ arity P r t) (none : ∀ v : Fin n, ¬Critical P r (center v))
    {f : Fin n → ℚ} (uses : InwardUses P r t f)
    (fixed : ∀ v, level P r v < height P r (corner t)/6 → f v = initial P r v)
    {e : Edge G} (side : peaks.bPeak ∈ sides e) : load P f e = 0 := by
  have pVia : Via (fun z => height P r (corner t) < height P r z)
      (corner peaks.bPeak) (corner peaks.bPeak) := ⟨peaks.bAbove,.refl⟩
  rw [peaks.inward_load_fixed_on_B_component P r part ac bc cc qa qb qc ra sq saddle none uses fixed pVia side]
  let p := peaks.bPeak
  have pr : p ≠ r := fun e => main_A_not_B part ra (e ▸ peaks.bColor)
  have p0 : arity P r p = 0 := (peaks.vacancies p).mpr (Or.inr (Or.inr rfl))
  have mod := height_mod P r (corner p)
  simp [phase] at mod
  have levelAt (v : Fin n) (vp : v ∈ p.val) :
      level P r v = height P r (corner p)/6 - 1 := by
    have low := zero_arity_centers P r pr p0 v vp
    have rad := height_of_radius P r vp
    unfold level
    cases co : P.part v <;> simp [phase,co] at rad <;> omega
  obtain ⟨l,r'⟩ := side_contains side
  unfold initial
  rw [height_load]
  simp [selected,levelAt _ l,levelAt _ r']

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.IntegerPeakPair.inward_fixed_on_B_component
#print axioms HeZhang.FacialMap.Sphere.Branch330.IntegerPeakPair.rim_in_B_component
#print axioms HeZhang.FacialMap.Sphere.Branch330.IntegerPeakPair.inward_load_fixed_on_B_component
#print axioms HeZhang.FacialMap.Sphere.Branch330.IntegerPeakPair.inward_zero_on_B_peak
