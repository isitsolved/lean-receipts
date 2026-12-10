import HeZhangSphere.Branch330SaddleFreeLayers
import HeZhangSphere.Branch600Rim

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600 Matrix
open scoped Matrix
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- The indicator of the primal high side selects precisely the level
arcs at the given threshold. -/
noncomputable def layerPotential (h : ℕ) (x : Fin n) : ℚ := if h ≤ level P r x then 1 else 0

theorem layer_load (h : ℕ) (e : Edge G) :
    load P (layerPotential P r h) e =
      if (h ≤ level P r (src G e)) ≠ (h ≤ level P r (dst G e)) then 1 else 0 := by
  have adj : dst G e ∈ G.neighbors (src G e) := adjacent G e.val
  have flip := P.cross _ _ adj
  cases p : P.part (src G e)
  · have order := level_step r adj p
    by_cases a : h ≤ level P r (src G e) <;> by_cases b : h ≤ level P r (dst G e) <;>
      simp [load,layerPotential,p,a,b] <;> omega
  · have col : P.part (dst G e) = false := by simpa [p] using flip
    have order := level_step r (G.symmetric _ _ adj) col
    by_cases a : h ≤ level P r (src G e) <;> by_cases b : h ≤ level P r (dst G e) <;>
      simp [load,layerPotential,p,a,b] <;> omega

private theorem high_black {R : Fin n → Bool} {e : Edge G}
    (pos : 0 < load P (indicator R) e) :
    (P.part (src G e) = false ∧ R (src G e) = true ∧ R (dst G e) = false) ∨
    (P.part (src G e) = true ∧ R (src G e) = false ∧ R (dst G e) = true) := by
  cases p : P.part (src G e) <;> cases a : R (src G e) <;> cases b : R (dst G e) <;>
    simp_all [load,indicator] <;> linarith

set_option maxHeartbeats 800000 in
/-- The directed support of a binary shore indicator has one strongly
connected component when the two primal shores are connected and every
indicator edge has nonnegative load. -/
theorem indicator_closed_constant (R : Fin n → Bool)
    (nn : ∀ e : Edge G, 0 ≤ load P (indicator R) e)
    (high : ∀ x y, R x = true → R y = true →
      Branch222.PrimalPath (G := G) (fun v => R v = true) x y)
    (low : ∀ x y, R x = false → R y = false →
      Branch222.PrimalPath (G := G) (fun v => R v = false) x y)
    (s : Face G → Bool)
    (closed : ∀ e : Edge G, 0 < load P (indicator R) e →
      s (tail P e) = true → s (head P e) = true)
    {e d : Edge G} (ep : 0 < load P (indicator R) e) (dp : 0 < load P (indicator R) d) :
    s (tail P e) = s (tail P d) := by
  classical
  let q := indicator R
  let A := incidence (K := ℚ) (src G) (dst G)
  let B := incidence (K := ℚ) (left G) (right G)
  let t := A.mulVecLin q
  let w (e : Edge G) := if s (tail P e) then t e else 0
  have same := constant_on_support P q nn s closed
  have inc (e : Edge G) (g : Face G) : B e g * w e =
      if s g then B e g * t e else 0 := by
    by_cases pos : 0 < load P q e
    · have eq := same e pos
      by_cases hl : left G e = g <;> by_cases hr : right G e = g
      · simp [B,incidence,hl,hr]
      · have ht : s (tail P e) = s g := by
          cases c : P.part (src G e)
          · simp [tail,c,hl]
          · simpa [head,c,hl] using eq
        simp [B,incidence,w,hl,hr,ht]
      · have ht : s (tail P e) = s g := by
          cases c : P.part (src G e)
          · simpa [head,c,hr] using eq
          · simp [tail,c,hr]
        simp [B,incidence,w,hl,hr,ht]
      · simp [B,incidence,hl,hr]
    have eq : load P q e = 0 := le_antisymm (le_of_not_gt pos) (nn e)
    have z : t e = 0 := by
      rw [show t = A.mulVecLin q from rfl,incidence_apply]
      unfold load at eq
      cases c : P.part (src G e) <;> simp [c] at eq <;> linarith
    simp [w,z]
  have bal : Bᵀ.mulVecLin t = 0 := LinearMap.mem_ker.mp
    (chain_zero (K := ℚ) G (LinearMap.mem_range_self A.mulVecLin q))
  have ker : w ∈ LinearMap.ker Bᵀ.mulVecLin := by
    apply LinearMap.mem_ker.mpr
    funext g
    have eq := congrFun bal g
    change (∑ e, B e g * t e) = 0 at eq
    change (∑ e, B e g * w e) = 0
    simp_rw [inc]
    cases c : s g <;> simp [c,eq]
  obtain ⟨z,hz⟩ := (exactness (K := ℚ) G).ge ker
  have jump (e) : z (src G e) - z (dst G e) = w e := by
    simpa only [incidence_apply] using congrFun hz e
  have equal (x y : Fin n) (xy : y ∈ G.neighbors x) (same : R x = R y) :
      z x = z y := by
    let e := undirected (dartOf G xy)
    have qat : q x = q y := by simp [q,indicator,same]
    have ends : src G e = x ∧ dst G e = y ∨ src G e = y ∧ dst G e = x := by
      unfold src dst
      rw [show e.val.val = edge x y from edge_pair _]
      unfold edge; split <;> simp
    have wt := jump e
    have tt : t e = q (src G e) - q (dst G e) := incidence_apply _ _ _ _
    rcases ends with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] at wt tt <;> simp [w,tt,qat] at wt <;> linarith
  have sameAlong {D : Fin n → Prop} (val : ∀ x y, D x → D y →
      R x = R y) {x y} (p : Branch222.PrimalPath (G := G) D x y) : z x = z y := by
    induction p with
    | refl => rfl
    | tail _ step ih => exact ih.trans (equal _ _ step.1 (val _ _ step.2.1 step.2.2))
  have sameHigh (x y) (hx : R x = true) (hy : R y = true) : z x = z y :=
    sameAlong (fun _ _ a b => a.trans b.symm) (high x y hx hy)
  have sameLow (x y) (hx : R x = false) (hy : R y = false) : z x = z y :=
    sameAlong (fun _ _ a b => a.trans b.symm)
      (low x y hx hy)
  have load'(e : Edge G) : load P z e = if s (tail P e) then load P q e else 0 := by
    have zz := jump e
    have tt : t e = q (src G e) - q (dst G e) := incidence_apply _ _ _ _
    cases c : P.part (src G e) <;> cases b : s (tail P e) <;>
      simp [w,tt,load,b,c] at zz ⊢ <;> linarith
  have ez := load' e
  have dz := load' d
  have eq : load P z e = load P z d := by
    rcases high_black P ep with ⟨ec,eh,el⟩|⟨ec,el,eh⟩ <;>
    rcases high_black P dp with ⟨dc,dh,dl⟩|⟨dc,dl,dh⟩ <;> simp only [load,ec,dc,Bool.false_eq_true,if_false,if_true]
    · rw [sameHigh _ _ eh dh,sameLow _ _ el dl]
    · rw [sameHigh _ _ eh dh,sameLow _ _ el dl]
    · rw [sameHigh _ _ eh dh,sameLow _ _ el dl]
    · rw [sameHigh _ _ eh dh,sameLow _ _ el dl]
  change 0 < load P q e at ep
  change 0 < load P q d at dp
  rw [ez,dz] at eq
  cases a : s (tail P e) <;> cases b : s (tail P d) <;>
    simp only [a,b,Bool.false_eq_true,if_true,if_false] at eq ⊢ <;> linarith

/-- The original full level indicator is a connected two-shore case
of the indicator support theorem. -/
theorem layer_closed_constant (h : ℕ)
    (high : ∀ x y, h ≤ level P r x → h ≤ level P r y →
      Branch222.PrimalPath (G := G) (fun v => h ≤ level P r v) x y)
    (low : ∀ x y, level P r x < h → level P r y < h →
      Branch222.PrimalPath (G := G) (fun v => level P r v < h) x y)
    (s : Face G → Bool)
    (closed : ∀ e : Edge G, 0 < load P (layerPotential P r h) e →
      s (tail P e) = true → s (head P e) = true)
    {e d : Edge G} (ep : 0 < load P (layerPotential P r h) e) (dp : 0 < load P (layerPotential P r h) d) :
    s (tail P e) = s (tail P d) := by
  let R (v : Fin n) := decide (h ≤ level P r v)
  have same : indicator R = layerPotential P r h := by
    funext v
    simp [R,indicator,layerPotential]
  have nn (e : Edge G) : 0 ≤ load P (indicator R) e := by rw [same,layer_load]; split <;> norm_num
  have high' (x y : Fin n) (hx : R x = true) (hy : R y = true) :
      Branch222.PrimalPath (G := G) (fun v => R v = true) x y :=
    (high x y (of_decide_eq_true hx) (of_decide_eq_true hy)).mono
      (fun _ _ h => ⟨h.1,decide_eq_true h.2.1,decide_eq_true h.2.2⟩)
  have low' (x y : Fin n) (hx : R x = false) (hy : R y = false) :
      Branch222.PrimalPath (G := G) (fun v => R v = false) x y :=
    (low x y (lt_of_not_ge (of_decide_eq_false hx)) (lt_of_not_ge (of_decide_eq_false hy))).mono
      (fun _ _ h => ⟨h.1,decide_eq_false (not_le_of_gt h.2.1),decide_eq_false (not_le_of_gt h.2.2)⟩)
  exact indicator_closed_constant P R nn high' low' s (same.symm ▸ closed)
    (same.symm ▸ ep) (same.symm ▸ dp)

/-- Each nonempty layer of a saddle-free square distance is strongly
connected as a directed graph on its incident faces. -/
theorem saddle_free_layer_path {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (free : ∀ z : Site G, ¬Critical P r z)
    (h : ℕ) {e d : Edge G}
    (ep : 0 < load P (layerPotential P r h) e) (dp : 0 < load P (layerPotential P r h) d) :
    Relation.ReflTransGen (fun u v => ∃ a : Edge G,
      0 < load P (layerPotential P r h) a ∧ tail P a = u ∧ head P a = v) (tail P e) (tail P d) := by
  classical
  let adj (u v : Face G) := ∃ a : Edge G, 0 < load P (layerPotential P r h) a ∧ tail P a = u ∧ head P a = v
  let s (g : Face G) := decide (Relation.ReflTransGen adj (tail P e) g)
  have closed (a : Edge G) (pos : 0 < load P (layerPotential P r h) a)
      (hit : s (tail P a) = true) : s (head P a) = true :=
    decide_eq_true ((of_decide_eq_true hit : Relation.ReflTransGen adj _ _).tail ⟨a,pos,rfl,rfl⟩)
  have eq := layer_closed_constant P r h
    (fun _ _ => (saddle_free_primal_levels P r part ac bc cc qa qb qc ra sq free h).1)
    (fun _ _ => (saddle_free_primal_levels P r part ac bc cc qa qb qc ra sq free h).2) s closed ep dp
  have here : s (tail P e) = true := decide_eq_true Relation.ReflTransGen.refl
  exact of_decide_eq_true (eq.symm.trans here)

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.layer_closed_constant
#print axioms HeZhang.FacialMap.Sphere.Branch330.saddle_free_layer_path
#print axioms HeZhang.FacialMap.Sphere.Branch330.indicator_closed_constant
