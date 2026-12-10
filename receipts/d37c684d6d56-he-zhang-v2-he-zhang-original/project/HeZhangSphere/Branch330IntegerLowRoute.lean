import HeZhangSphere.Branch330IntegerLayers
import HeZhangSphere.Branch330IntegerABRise
import HeZhangSphere.Branch330IntegerKind
import HeZhangSphere.Branch330MainPathRayPorts

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
open private follows_has_arrival from HeZhangSphere.Branch330MainPathRayPorts
variable {n : ℕ} {G : Map n}

/-- The lower ray uses the prescribed actual A tip and opens every
strictly lower circle before the two high components split. -/
theorem integer_low_ray_to_saddle (P Q : Bipartition G) (r : Face G)
    {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4)
    (orient : Q = P ∨ Q = reverseMainOrientation P)
    (step : ∀ e : Edge G, classColor A B (head Q e) = classColor A B (tail Q e)+1)
    (none : ∀ w : Fin n, ¬Critical P r (center w))
    {t a pA pB : Face G} {b : Fin n} {k : ℕ}
    (saddle : 2 ≤ arity P r t) (lev : height P r (corner t) = 6*(k+2))
    (fan : Fan P r a b) (aA : a.val ∈ A) (ah : height P r (corner a) = 6*(k+1))
    (peaks : ∀ g : Face G, g ≠ r → arity P r g = 0 → g = pA ∨ g = pB)
    (bridge : Via (fun z => height P r (corner t) ≤ height P r z) (corner pA) (corner pB)) :
    ∃ path : RayPorts P Q r A B k a,
      ∀ j : Fin (k+1), Nonempty (OrientedOpenedLayer P Q r (j.val+1) (path.removed j)) := by
  obtain ⟨_,_,_,_,_,only⟩ := no_fractional_integer_kind P r part ac bc cc qa qb qc ra sq none saddle
  have ar : a ≠ r := by intro eq; rw [eq,root_height] at ah; omega
  obtain ⟨a₀,b₀,_,prev⟩ := fan_predecessor P r fan ar
  obtain ⟨z,arrival⟩ := follows_has_arrival fan prev
  have apA : height P r (corner t) ≤ height P r (corner pA) := bridge.1
  have apB : height P r (corner t) ≤ height P r (corner pB) := (via_symm bridge).1
  have regular (g : Face G) (i : ℕ) (i0 : 0 < i) (ik : i ≤ k+1)
      (hg : height P r (corner g) = 6*i) : arity P r g = 1 := by
    have gr : g ≠ r := by intro eq; rw [eq,root_height] at hg; omega
    have nz : arity P r g ≠ 0 := by
      intro h
      rcases peaks g gr h with rfl|rfl <;> omega
    have high : ¬2 ≤ arity P r g := by
      intro many
      rw [only g many,lev] at hg
      omega
    omega
  obtain ⟨path⟩ := ray_ports_to_wedge part ac bc cc ra orient step regular aA ah le_rfl arrival.wedge
  have noCenter := no_fractional_center_peak P r part ac bc cc qa qb qc ra sq none
  have opening (j : Fin (k+1)) :
      Nonempty (OrientedOpenedLayer P Q r (j.val+1) (path.removed j)) := by
    have mono {z : Site G} (h : height P r (corner t) ≤ height P r z) :
        6*(j.val+1) < height P r z := by have := j.isLt; omega
    have pathBridge : Via (fun z => 6*(j.val+1) < height P r z) (corner pA) (corner pB) :=
      ⟨mono bridge.1,bridge.2.mono (fun _ _ e => ⟨e.1,mono e.2.1,mono e.2.2⟩)⟩
    obtain ⟨d⟩ := open_layer_below_peak_bridge P r noCenter peaks pathBridge
      (fun g => regular g (j.val+1) (by omega) (by have := j.isLt; omega))
      _ (path.port j).2.2
    exact d.oriented orient
  exact ⟨path,opening⟩

/-- Along either actual root ray ending at the double saddle, the low
AB route opens all layers up to the penultimate A corner. The last A
corner retains its two distinct ascending AB neighbors in the saddle band. -/
theorem integer_low_route_to_saddle (P Q : Bipartition G) (r : Face G)
    {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4)
    (orient : Q = P ∨ Q = reverseMainOrientation P)
    (step : ∀ e : Edge G, classColor A B (head Q e) = classColor A B (tail Q e)+1)
    (none : ∀ w : Fin n, ¬Critical P r (center w))
    {t pA pB : Face G} {v : Fin n} {k : ℕ}
    (saddle : 2 ≤ arity P r t) (lev : height P r (corner t) = 6*(k+2))
    (wa : LowWedge P r t v)
    (peaks : ∀ g : Face G, g ≠ r → arity P r g = 0 → g = pA ∨ g = pB)
    (bridge : Via (fun z => height P r (corner t) ≤ height P r z) (corner pA) (corner pB)) :
    ∃ (a : Face G) (b : Fin n) (path : RayPorts P Q r A B k a),
      Arrival P r a b t v ∧
      (∀ j : Fin (k+1), Nonempty (OrientedOpenedLayer P Q r (j.val+1) (path.removed j))) ∧
      ∃ b₁ b₂ : Face G, ∃ e₁ e₂ : Edge G, b₁ ≠ b₂ ∧ b₁.val ∈ B ∧ b₂.val ∈ B ∧
        sides e₁ = {a,b₁} ∧ sides e₂ = {a,b₂} ∧
        height P r (corner b₁) = 6*(k+2) ∧ height P r (corner b₂) = 6*(k+2) := by
  obtain ⟨a,b,fan,arr⟩ := low_wedge_predecessor P r wa
  have ah : height P r (corner a) = 6*(k+1) := by have := arr.unitRise; omega
  have aA := main_class_A_iff.mp ((fan_root_color P r (classColor A B)
    (classColor_proper part ac bc cc) fan).trans (main_class_A_iff.mpr ra))
  obtain ⟨path,opening⟩ := integer_low_ray_to_saddle P Q r part ac bc cc qa qb qc ra sq
    orient step none saddle lev fan aA ah peaks bridge
  obtain ⟨b₁,b₂,e₁,e₂,ne,b₁B,b₂B,s₁,s₂,b₁H,b₂H⟩ :=
    two_rising_AB_ports_of_fan P r part ac bc cc qa qb qc ra sq none fan
  exact ⟨a,b,path,arr,opening,b₁,b₂,e₁,e₂,ne,b₁B,b₂B,s₁,s₂,by omega,by omega⟩

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.integer_low_route_to_saddle
#print axioms HeZhang.FacialMap.Sphere.Branch330.integer_low_ray_to_saddle
