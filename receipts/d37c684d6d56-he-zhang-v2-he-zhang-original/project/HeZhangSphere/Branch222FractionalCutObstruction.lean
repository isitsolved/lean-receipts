import HeZhangSphere.Branch222FractionalCutAssembly

namespace HeZhang.FacialMap.Sphere.Branch222
open Branch600 Branch330
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- The original layer of a withdrawn edge. -/
noncomputable def oldEdgeLayer (e : Edge G) : ℕ :=
  max (level P r (src G e)) (level P r (dst G e))

/-- The first original layer met by a missed bond of the actual relay
support. Both shores and an internal matching are available to the
individual geometric cut exclusions. -/
structure RelayBond (A B C : List (List (Fin n))) (f : Fin n → ℚ)
    (ab bc ca : List (Edge G)) (floor : ℕ) where
  matching : Perfect G
  shore : Face G → Bool
  band : ℚ
  firstLayer : ℕ
  nonempty : ∃ q, shore q = true
  proper : ∃ q, shore q = false
  insideConnected : ConnectedSide (fun q => shore q = true)
  outsideConnected : ConnectedSide (fun q => shore q = false)
  flat : ∀ e : Edge G, shore (left G e) ≠ shore (right G e) → f (src G e) = band ∧ f (dst G e) = band
  balanced : ∀ b, charge P shore b = 0
  paired : ∀ b x, Strict shore b x → Strict shore b (matching.mate x)
  covered : ∀ b, 2 ≤ shoreCount shore b A ∧ shoreCount shore b A = shoreCount shore b B ∧
    shoreCount shore b A = shoreCount shore b C
  first : ∀ e : Edge G, shore (left G e) ≠ shore (right G e) → selected P r e →
    firstLayer ≤ oldEdgeLayer P r e
  firstCrossings : ∀ b : Bool, ∃ e : Edge G, shore (tail P e) = b ∧ shore (head P e) = !b ∧
    selected P r e ∧ oldEdgeLayer P r e = firstLayer ∧ (e ∈ ab ∨ e ∈ bc ∨ e ∈ ca)
  lowPair : firstLayer < floor → ∃ a ∈ ab, ∃ d ∈ ca, a ≠ d ∧
    shore (tail P a) = shore (head P d) ∧ shore (tail P d) = shore (head P a) ∧
    (∀ u : Edge G, (shore (left G u) ≠ shore (right G u) ∧ selected P r u ∧
      oldEdgeLayer P r u = firstLayer) ↔ u = a ∨ u = d)

/-- Failing to force with an exact relay support yields a genuine missed
bond and its first touched original layer, with both directions present. -/
theorem relay_bond_of_failure {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (separate : ¬Disk.AdjacentSquares G)
    {f : Fin n → ℚ} (bin : Binary P f) (unit : ∀ g, occupancyQ P f g = 1)
    {ab bc' ca : List (Edge G)}
    (loads : ∀ e, load P f e = load P (initial P r) e + toggle P r ab e + toggle P r bc' e + toggle P r ca e)
    {floor : ℕ} (bcHigh : ∀ e ∈ bc', selected P r e → floor ≤ oldEdgeLayer P r e)
    (onceA : OneRemovalPerLayer P r ab) (onceC : OneRemovalPerLayer P r ca)
    (failure : ¬forcing G (primalEdges G (support P f))) : Nonempty (RelayBond P r A B C f ab bc' ca floor) := by
  classical
  obtain ⟨M,s,h,yes,no,ct,cf,flat,zero,paired,number⟩ := unit_missed_bond P part ac bc cc bin unit failure
  obtain ⟨e,cross,sel,_⟩ := relay_bond_has_removed_edge P r part ac bc cc ra sq separate loads unit
    yes no ct cf flat (zero _) (fun b => (number b).1)
  let hit (j : ℕ) := ∃ d : Edge G, s (left G d) ≠ s (right G d) ∧ selected P r d ∧ oldEdgeLayer P r d = j
  have existsHit : ∃ j, hit j := ⟨_,e,cross,sel,rfl⟩
  let k := Nat.find existsHit
  have least (d : Edge G) (cross : s (left G d) ≠ s (right G d)) (sel : selected P r d) :
      k ≤ oldEdgeLayer P r d := Nat.find_min' existsHit ⟨d,cross,sel,rfl⟩
  obtain ⟨d,dc,ds,dk⟩ := Nat.find_spec existsHit
  refine ⟨⟨M,s,h,k,yes,no,ct,cf,flat,zero,paired,number,least,?_,?_⟩⟩
  · intro b
    exact relay_bond_layer_opposite_removals P r loads flat k dc ds dk b
  · intro early
    exact relay_bond_low_layer_pair P r loads flat onceA onceC bcHigh early dc ds dk

/-- Assemble forcing once the geometric cases exclude the first touched
layer of a bond of the supplied exact candidate. -/
theorem forcing_from_relay_bonds {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (separate : ¬Disk.AdjacentSquares G)
    {f : Fin n → ℚ} (bin : Binary P f) (unit : ∀ g, occupancyQ P f g = 1)
    {ab bc' ca : List (Edge G)}
    (loads : ∀ e, load P f e = load P (initial P r) e + toggle P r ab e + toggle P r bc' e + toggle P r ca e)
    {floor : ℕ} (bcHigh : ∀ e ∈ bc', selected P r e → floor ≤ oldEdgeLayer P r e)
    (onceA : OneRemovalPerLayer P r ab) (onceC : OneRemovalPerLayer P r ca)
    (excluded : RelayBond P r A B C f ab bc' ca floor → False) :
    forcing G (primalEdges G (support P f)) := by
  by_contra failure
  obtain ⟨bond⟩ := relay_bond_of_failure P r part ac bc cc ra sq separate bin unit loads bcHigh onceA onceC failure
  exact excluded bond

#print axioms relay_bond_of_failure
#print axioms forcing_from_relay_bonds
end HeZhang.FacialMap.Sphere.Branch222
