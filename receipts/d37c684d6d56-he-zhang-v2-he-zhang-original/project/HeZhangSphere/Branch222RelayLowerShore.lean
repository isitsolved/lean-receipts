import HeZhangSphere.Branch222FractionalCutLayers

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch330
open Branch600 (saddles)
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem spoke_shore_constant {s : Face G → Bool} {D : Site G → Prop}
    (strict : ∀ x, D (center x) → ∀ q, x ∈ q.val → Strict s (s q) x)
    {a b : Face G} (joined : Via D (corner a) (corner b)) : s a = s b := by
  have through {z : Site G} (walk : Relation.ReflTransGen (fun x y => Spoke x y ∧ D x ∧ D y) (corner a) z) :
      match z with
      | corner q => s q = s a
      | center x => Strict s (s a) x := by
    induction walk with
    | refl => rfl
    | tail _ step prev =>
      obtain ⟨edge,dx,dy⟩ := step
      cases edge with
      | out inc => exact prev ▸ strict _ dy _ inc
      | back inc => exact prev _ inc
      | across adj =>
        obtain ⟨g,_,_,xg,yg,_,_⟩ := edge_faces adj
        exact (prev g xg) ▸ strict _ dy g yg
  exact (through joined.2).symm

/-- A missed lower cut whose old levels end at `k` is constant on the
entire original high disk. Before either fractional saddle, the two
actual exit paths connect all points above this threshold. -/
theorem mixed_lower_high_shore_constant
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    {s : Face G → Bool} {k : ℕ}
    (below : k < min (level P r u) (level P r v))
    (cut : ∀ e : Edge G, s (left G e) ≠ s (right G e) →
      level P r (src G e) ≤ k ∧ level P r (dst G e) ≤ k)
    {a b : Face G} (ha : 6*k < height P r (corner a)) (hb : 6*k < height P r (corner b)) : s a = s b := by
  let h := 6*k+4
  have above {q : Face G} (qh : 6*k < height P r (corner q)) : h < height P r (corner q) := by
    have mod := height_mod P r (corner q)
    simp [phase] at mod
    dsimp [h]
    omega
  have beforeB : h < height P r (center u) := by
    have less : k < level P r u := below.trans_le (min_le_left _ _)
    unfold level at less
    dsimp [h]
    omega
  have beforeC : h < height P r (center v) := by
    have less : k < level P r v := below.trans_le (min_le_right _ _)
    unfold level at less
    dsimp [h]
    omega
  have path := mixed_high_region_below P r part ac bc cc qa qb qc ra sq none pb tc first second
    beforeB beforeC (above ha) (above hb)
  let mask (x : Fin n) : ℕ := if level P r x ≤ k then 0 else 1
  have bd : BoundaryAt s mask 0 := fun e diff => by simp only [mask,if_pos (cut e diff).1,if_pos (cut e diff).2, and_self]
  refine spoke_shore_constant (D := fun z => h < height P r z) ?_ path
  intro x xh q xq
  have hn : ¬level P r x ≤ k := by
    have mod := height_mod P r (center x)
    unfold level
    cases co : P.part x <;> simp [phase,co] at mod <;> dsimp [h] at xh <;> omega
  exact strict_off_level bd (by simp [mask,hn]) xq

/-- The corresponding strict low disk, below both old levels of the
missed cut, belongs entirely to the root shore. -/
theorem mixed_lower_root_shore_constant {s : Face G → Bool} {k : ℕ}
    (cut : ∀ e : Edge G, s (left G e) ≠ s (right G e) →
      k-1 ≤ level P r (src G e) ∧ k-1 ≤ level P r (dst G e))
    {q : Face G} (below : height P r (corner q) < 6*(k-1)) : s q = s r := by
  have rh : height P r (corner r) < 6*(k-1) := by rw [root_height]; omega
  have path := spoke_low_connected P r below rh
  let mask (x : Fin n) : ℕ := if k-1 ≤ level P r x then 0 else 1
  have bd : BoundaryAt s mask 0 := fun e diff => by simp only [mask,if_pos (cut e diff).1,if_pos (cut e diff).2, and_self]
  refine spoke_shore_constant (D := fun z => height P r z < 6*(k-1)) ?_ path
  intro x xh g xg
  have hn : ¬ k-1 ≤ level P r x := by unfold level; omega
  exact strict_off_level bd (by rw [show mask x = 1 by exact if_neg hn]; decide) xg

#print axioms mixed_lower_high_shore_constant
#print axioms mixed_lower_root_shore_constant
end HeZhang.FacialMap.Sphere.Branch222
