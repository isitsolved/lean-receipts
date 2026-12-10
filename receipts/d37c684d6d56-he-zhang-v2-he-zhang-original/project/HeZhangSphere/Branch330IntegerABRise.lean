import HeZhangSphere.Branch330MainPathRise
import HeZhangSphere.ClassPatch

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
open private missing_corner_wedge from HeZhangSphere.Branch330MainPathBridge
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)
variable {A B C : List (List (Fin n))}
variable (part : (A ++ B ++ C).Perm G.faces)
  (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
  (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
  (ra : r.val ∈ A) (sq : r.val.length = 4)
include part ac bc cc qa qb qc ra sq

theorem no_fractional_center_peak
    (none : ∀ x : Fin n, ¬Critical P r (center x)) (x : Fin n) :
    ¬CenterPeak P r x := by
  classical
  have bound := fractional_peaks_le P r part ac bc cc qa qb qc ra sq
  simp [none] at bound
  intro peak
  have m : x ∈ Finset.univ.filter (fun v => decide (CenterPeak P r v)) := by simp [peak]
  simp_all

theorem C_regular_330 {g : Face G} (gC : g.val ∈ C) : arity P r g = 1 := by
  have zero := (exact_profile P r part ac bc cc qa qb qc ra sq).1
  have two := (profile part ac bc cc qa qb qc P r ra sq).2.2.2
  have val : valence P r g.val = arity P r g := by
    simp [valence,List.mem_toFinset.mp g.property]
  have not0 : arity P r g ≠ 0 := fun h => List.count_eq_zero.mp zero
    (List.mem_map.mpr ⟨_,gC,val.trans h⟩)
  have not2 : arity P r g ≠ 2 := fun h => List.count_eq_zero.mp two
    (List.mem_map.mpr ⟨_,gC,val.trans h⟩)
  have upper := arity_le_two P r sq g
  omega

/-- In a distance without fractional saddles, no C corner has an inward
high wedge. Its strand would end at a C vacancy or at a centroid peak. -/
theorem C_no_high_wedge_of_no_fractional
    (none : ∀ x : Fin n, ¬Critical P r (center x))
    {g : Face G} {v : Fin n} (gC : g.val ∈ C) : ¬HighWedge P r g v := by
  intro wedge
  obtain ⟨last,path⟩ := wedge_strand P r wedge
  have dest := path.endpoint P r (classColor A B) (classColor_proper part ac bc cc)
  cases last with
  | center x => exact no_fractional_center_peak P r part ac bc cc qa qb qc ra sq none x dest
  | corner f =>
    have fC := (main_class_C_iff part).mp (dest.1.trans ((main_class_C_iff part).mpr gC))
    have reg := C_regular_330 P r part ac bc cc qa qb qc ra sq fC
    omega

/-- An A and a B corner meeting the same higher white centroid have
different heights even when the square source has an integer saddle. -/
theorem AB_no_equal_high_of_no_fractional
    (none : ∀ x : Fin n, ¬Critical P r (center x))
    {a b : Face G} (aA : a.val ∈ A) (bB : b.val ∈ B) {w : Fin n}
    (wa : w ∈ a.val) (wb : w ∈ b.val) (white : P.part w = true)
    (high : height P r (corner a) < height P r (center w)) :
    height P r (corner a) ≠ height P r (corner b) := by
  intro eq
  have ab : a ≠ b := fun e => main_A_not_B part aA (e.symm ▸ bB)
  have other_C {g : Face G} (wg : w ∈ g.val) (ga : g ≠ a) (gb : g ≠ b) : g.val ∈ C := by
    have cases : g.val ∈ A ∨ g.val ∈ B ∨ g.val ∈ C := by
      simpa [or_assoc] using part.mem_iff.mpr (List.mem_toFinset.mp g.property)
    exact (cases.resolve_left (fun m => ga (Subtype.ext (common_vertex_unique
      (cover_separates ac) m aA wg wa)))).resolve_left
      (fun m => gb (Subtype.ext (common_vertex_unique (cover_separates bc) m bB wg wb)))
  have noCenter := no_fractional_center_peak P r part ac bc cc qa qb qc ra sq none w
  have reg (g : Face G) (wg : w ∈ g.val) (ga : g ≠ a) (gb : g ≠ b)
      (_ : height P r (corner g) = height P r (corner a)+6) : arity P r g = 1 :=
    C_regular_330 P r part ac bc cc qa qb qc ra sq (other_C wg ga gb)
  obtain ⟨g,v,wg,ga,gb,_,wedge⟩ := missing_corner_wedge P r wa wb ab white eq high noCenter reg
  exact C_no_high_wedge_of_no_fractional P r part ac bc cc qa qb qc ra sq none (other_C wg ga gb) wedge

/-- Every higher white centroid on an A corner supplies a strictly
ascending AB edge. The A corner may be the double saddle. -/
theorem AB_rise_at_white_of_no_fractional
    (none : ∀ x : Fin n, ¬Critical P r (center x))
    {a : Face G} (aA : a.val ∈ A) {w : Fin n}
    (wa : w ∈ a.val) (white : P.part w = true)
    (high : height P r (corner a) < height P r (center w)) :
    ∃ (b : Face G) (e : Edge G), b.val ∈ B ∧ w ∈ b.val ∧ atVertex w e ∧ sides e = {a,b} ∧
      height P r (corner b) = height P r (corner a)+6 := by
  obtain ⟨l,lB,wl⟩ := List.mem_flatten.mp (bc.mem_iff.mpr (List.mem_finRange w))
  let b : Face G := ⟨l,List.mem_toFinset.mpr (part.mem_iff.mp (by simp [lB]))⟩
  have wb : w ∈ b.val := wl
  have ab : a ≠ b := fun e => main_A_not_B part aA (e.symm ▸ lB)
  obtain ⟨e,we,edges⟩ := incident_dual_edge wa wb ab
  have different := AB_no_equal_high_of_no_fractional P r part ac bc cc qa qb qc ra sq
    none aA lB wa wb white high
  have ah := height_of_radius P r wa
  have bh := height_of_radius P r wb
  simp [phase,white] at ah bh
  exact ⟨b,e,lB,wb,we,edges,by omega⟩

/-- Every actual source fan supplies distinct rising AB ports on its
two rim neighbors. In particular the predecessor of a low saddle wedge
has a choice of two actual AB edges into the saddle layer. -/
theorem two_rising_AB_ports_of_fan
    (none : ∀ x : Fin n, ¬Critical P r (center x))
    {a : Face G} {v : Fin n} (fan : Fan P r a v) :
    ∃ b₁ b₂ : Face G, ∃ e₁ e₂ : Edge G, b₁ ≠ b₂ ∧ b₁.val ∈ B ∧ b₂.val ∈ B ∧
      sides e₁ = {a,b₁} ∧ sides e₂ = {a,b₂} ∧
      height P r (corner b₁) = height P r (corner a)+6 ∧
      height P r (corner b₂) = height P r (corner a)+6 := by
  have aA := main_class_A_iff.mp ((fan_root_color P r (classColor A B)
    (classColor_proper part ac bc cc) fan).trans (main_class_A_iff.mpr ra))
  obtain ⟨x,y,xy,tx,ty⟩ := two_neighbors (List.mem_toFinset.mp a.property) fan.2.1
  have xA := (touch_ends tx).2
  have yA := (touch_ends ty).2
  have vx := touch_adj (List.mem_toFinset.mp a.property) tx
  have vy := touch_adj (List.mem_toFinset.mp a.property) ty
  have xw : P.part x = true := by simp [P.cross _ _ vx,fan.1]
  have yw : P.part y = true := by simp [P.cross _ _ vy,fan.1]
  obtain ⟨b₁,e₁,b₁B,xb,_,s₁,h₁⟩ := AB_rise_at_white_of_no_fractional P r part ac bc cc
    qa qb qc ra sq none aA xA xw (fan_neighbor_high P r fan xA vx)
  obtain ⟨b₂,e₂,b₂B,yb,_,s₂,h₂⟩ := AB_rise_at_white_of_no_fractional P r part ac bc cc
    qa qb qc ra sq none aA yA yw (fan_neighbor_high P r fan yA vy)
  have different : b₁ ≠ b₂ := by
    intro eq
    have y₁ : y ∈ b₁.val := eq.symm ▸ yb
    have aNe : a ≠ b₁ := fun eq => main_A_not_B part aA (eq.symm ▸ b₁B)
    have touch := (Disk.two_common_touch aNe xy xA xb yA y₁).1
    have adj := touch_adj (List.mem_toFinset.mp a.property) touch
    have co := P.cross _ _ adj
    simp [xw,yw] at co
  exact ⟨b₁,b₂,e₁,e₂,different,b₁B,b₂B,s₁,s₂,h₁,h₂⟩

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.C_regular_330
#print axioms HeZhang.FacialMap.Sphere.Branch330.C_no_high_wedge_of_no_fractional
#print axioms HeZhang.FacialMap.Sphere.Branch330.AB_no_equal_high_of_no_fractional
#print axioms HeZhang.FacialMap.Sphere.Branch330.AB_rise_at_white_of_no_fractional
#print axioms HeZhang.FacialMap.Sphere.Branch330.two_rising_AB_ports_of_fan
