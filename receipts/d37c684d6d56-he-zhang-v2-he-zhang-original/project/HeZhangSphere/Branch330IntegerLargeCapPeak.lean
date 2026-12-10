import HeZhangSphere.Branch330IntegerLargeCapRepair
import HeZhangSphere.Branch330MainPathCaps

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
open private face_at three_at side_at from HeZhangSphere.Branch330MainPathCaps
variable {n : ℕ} {G : Map n} (P Q : Bipartition G) (r : Face G)
variable {A B C : List (List (Fin n))}

/-- An ascending edge into the B peak has a triangular cap with an actual
selected base and an unselected closing arc in the inward repair. The A
corner may be the saddle itself: the white endpoint of the base is then
below the modified bands, and the black endpoint lies in the B component. -/
theorem integer_large_peak_cap {t : Face G} (peaks : IntegerPeakPair P r t A B)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4)
    (step : ∀ e : Edge G, classColor A B (head Q e) = classColor A B (tail Q e)+1)
    (saddle : 2 ≤ arity P r t) (none : ∀ x : Fin n, ¬Critical P r (center x))
    {f : Fin n → ℚ} (uses : InwardUses P r t f)
    (fixed : ∀ v, level P r v < height P r (corner t)/6 → f v = initial P r v)
    {a : Face G} {k : ℕ} (_hk : 0 < k) (aA : a.val ∈ A)
    (ah : height P r (corner a) = 6*k) (ph : height P r (corner peaks.bPeak) = 6*(k+1))
    (aSide : a = t ∨ Via (fun z => height P r (corner t) < height P r z) (corner a) (corner peaks.bPeak))
    (ap : MainArc Q a peaks.bPeak) :
    ∃ (c : Face G) (base close : Edge G), c.val ∈ C ∧
      tail Q base = c ∧ head Q base = a ∧ load P f base = 1 ∧
      0 < load P (layerPotential P r k) base ∧
      tail Q close = peaks.bPeak ∧ head Q close = c ∧ load P f close = 0 := by
  classical
  let p := peaks.bPeak
  change height P r (corner p) = 6*(k+1) at ph
  let D (z : Site G) := height P r (corner t) < height P r z
  have pB : p.val ∈ B := peaks.bColor
  have p0 : arity P r p = 0 := (peaks.vacancies p).mpr (Or.inr (Or.inr rfl))
  have pr : p ≠ r := fun ep => main_A_not_B part ra (ep ▸ pB)
  have pVia : Via D (corner p) (corner p) := ⟨peaks.bAbove,.refl⟩
  have noPeak := no_fractional_center_peak P r part ac bc cc qa qb qc ra sq none
  obtain ⟨e,ta,hp⟩ := ap
  have esp : sides e = {a,p} := by rw [main_sides Q e,ta,hp]
  have adj : dst G e ∈ G.neighbors (src G e) := adjacent G e.val
  have cross := P.cross _ _ adj
  obtain ⟨x,xe,xx⟩ : ∃ x : Fin n, atVertex x e ∧ P.part x = false := by
    cases hx : P.part (src G e)
    · exact ⟨_,.inl rfl,hx⟩
    · exact ⟨_,.inr rfl,by simpa [hx] using cross⟩
  have xa := side_at xe (by rw [esp]; simp : a ∈ sides e)
  have xp := side_at xe (by rw [esp]; simp : p ∈ sides e)
  obtain ⟨c,cC,xc⟩ := face_at part (fun _ hc => by simp [hc]) cc x
  obtain ⟨ncA,ncB⟩ := main_C_not_AB part cC
  have ca : c ≠ a := fun h => ncA (h.symm ▸ aA)
  have pc : p ≠ c := fun h => ncB (h ▸ pB)
  obtain ⟨base,xb,sidesBase⟩ := incident_dual_edge xc xa ca
  obtain ⟨close,_,sidesClose⟩ := incident_dual_edge xp xc pc
  have cc' := (main_class_C_iff part).mpr cC
  have ac' := (main_class_A_iff (B := B)).mpr aA
  have pc' := main_class_B part pB
  obtain ⟨tb,hb⟩ := main_oriented_edge Q step sidesBase cc' (by
    have z : (2 : ZMod 3)+1 = 0 := by decide
    rw [z]; exact ac')
  obtain ⟨tc,hc⟩ := main_oriented_edge Q step sidesClose pc' (by simpa using cc')
  have baseAdj : dst G base ∈ G.neighbors (src G base) := adjacent G base.val
  obtain ⟨y,xy,yb,yy⟩ : ∃ y : Fin n, x ≠ y ∧ atVertex y base ∧ P.part y = true := by
    rcases xb with sx|dx
    · exact ⟨dst G base,sx ▸ (unequal G base.val),.inr rfl,by simp [P.cross _ _ baseAdj,sx,xx]⟩
    · have rev := P.cross _ _ (G.symmetric _ _ baseAdj)
      exact ⟨src G base,dx ▸ (unequal G base.val).symm,.inl rfl,by simp [rev,dx,xx]⟩
  have ya := side_at yb (by rw [sidesBase]; simp : a ∈ sides base)
  have yc := side_at yb (by rw [sidesBase]; simp : c ∈ sides base)
  have np : y ∉ p.val := by
    intro yp
    have sub : starFaces (G := G) x ⊆ starFaces (G := G) y := by
      intro g hg
      have gx := (Finset.mem_filter.mp hg).2
      rcases three_at part ac bc cc aA pB cC xa xp xc gx with rfl|rfl|rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ya⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,yp⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,yc⟩
    exact xy (starFaces_unique sub)
  have yrad := height_of_radius P r ya
  simp [phase,yy] at yrad
  have ylow : height P r (center y)+2 = height P r (corner a) := by
    refine yrad.resolve_left ?_
    intro high
    obtain ⟨b,bB,yb'⟩ := face_at part (fun _ hb => by simp [hb]) bc y
    have rad := height_of_radius P r yb'
    simp [phase,yy] at rad
    have neq := AB_no_equal_high_of_no_fractional P r part ac bc cc qa qb qc ra sq none aA bB ya yb' yy
      (by omega)
    have beq : height P r (corner b) = height P r (corner p) := by omega
    have yToB : Via D (center y) (corner p) := by
      rcases aSide with atT|upper
      · exact peaks.highWhiteToB y (atT ▸ ya) yy (atT ▸ (show height P r (corner a) < height P r (center y) by omega))
      · exact peaks.rim_in_B_component P r upper ya
    have bToB := peaks.bViaOfIncident P r yb' (beq.symm ▸ peaks.bAbove) yToB
    have bp : b ≠ p := fun eq => np (eq ▸ yb')
    have lt := peaks.b_component_strict_maximum P r noPeak bp bToB
    exact (Nat.ne_of_lt lt) beq
  have xrad := height_of_radius P r xp
  have lx := zero_arity_centers P r pr p0 x xp
  simp [phase,xx] at xrad
  have xlevel : level P r x = k := by unfold level; omega
  have ylevel : level P r y = k-1 := by unfold level; omega
  have old : selected P r base := by
    unfold selected
    rcases xb with hx|hx <;> rcases yb with hy|hy
    · exact False.elim (xy (hx.symm.trans hy))
    · rw [hx,hy,xlevel,ylevel]; omega
    · rw [hx,hy,xlevel,ylevel]; omega
    · exact False.elim (xy (hx.symm.trans hy))
  have pos := main_layer_of_selected P r old (by rw [sidesBase]; simp : a ∈ sides base) ah
  have keepX : f x = initial P r x :=
    peaks.inward_fixed_on_B_component P r part ac bc cc qa qb qc ra sq saddle none uses fixed
      (peaks.rim_in_B_component P r pVia xp)
  have keepY : f y = initial P r y := by
    rcases aSide with atT|upper
    · exact fixed y (by rw [←atT,ah,ylevel]; omega)
    · exact peaks.inward_fixed_on_B_component P r part ac bc cc qa qb qc ra sq saddle none uses fixed
        (peaks.rim_in_B_component P r upper ya)
  have baseLoad : load P f base = 1 := by
    have orig : load P (initial P r) base = 1 := by unfold initial; simp [height_load,old]
    obtain ⟨srcKeep,dstKeep⟩ :
        f (src G base) = initial P r (src G base) ∧ f (dst G base) = initial P r (dst G base) := by
      rcases xb with hx|hx <;> rcases yb with hy|hy
      · exact False.elim (xy (hx.symm.trans hy))
      · exact ⟨hx.symm ▸ keepX,hy.symm ▸ keepY⟩
      · exact ⟨hy.symm ▸ keepY,hx.symm ▸ keepX⟩
      · exact False.elim (xy (hx.symm.trans hy))
    unfold load at orig ⊢
    rw [srcKeep,dstKeep,orig]
  have closeSide : p ∈ sides close := by rw [sidesClose]; simp
  have closeLoad : load P f close = 0 :=
    peaks.inward_zero_on_B_peak P r part ac bc cc qa qb qc ra sq saddle none uses fixed closeSide
  exact ⟨c,base,close,cC,tb,hb,baseLoad,pos,tc,hc,closeLoad⟩

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.integer_large_peak_cap
