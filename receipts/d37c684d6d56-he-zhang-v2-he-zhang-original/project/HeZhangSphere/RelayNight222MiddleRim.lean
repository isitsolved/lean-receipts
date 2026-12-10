import HeZhangSphere.Branch222FractionalCutGate
import HeZhangSphere.Branch222Vacancies

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Branch600 Branch330
open private dart_rim_data at_edge_value from HeZhangSphere.Branch222FractionalCutGate

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private def rimVariation (f : Fin n → ℚ) (a : Fin n) (rest : List (Fin n)) (b : Fin n) : ℚ :=
  match rest with
  | [] => |f a - f b|
  | x :: xs => |f a - f x| + rimVariation f x xs b

private theorem rimVariation_endpoint (f : Fin n → ℚ) (a b : Fin n) (xs : List (Fin n)) :
    |f a - f b| ≤ rimVariation f a xs b := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    calc
      |f a - f b| ≤ |f a - f x| + |f x - f b| := by
        convert abs_add_le (f a - f x) (f x - f b) using 2; ring
      _ ≤ rimVariation f a (x :: xs) b := add_le_add_left (ih x) _

private theorem rimVariation_via (f : Fin n → ℚ) (a b x : Fin n) (xs : List (Fin n))
    (hx : x ∈ a :: xs) :
    |f a - f x| + |f x - f b| ≤ rimVariation f a xs b := by
  induction xs generalizing a with
  | nil =>
    simp only [List.mem_singleton] at hx
    subst x
    simp [rimVariation]
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with eq | hx'
    · subst x
      simpa using rimVariation_endpoint f a b (y :: ys)
    · have tri : |f a - f x| ≤ |f a - f y| + |f y - f x| := by
        convert abs_add_le (f a - f y) (f y - f x) using 2; ring
      have rest := ih y hx'
      change _ ≤ |f a - f y| + rimVariation f y ys b
      linarith

private theorem rimVariation_zip (f : Fin n → ℚ) (a b : Fin n) (xs : List (Fin n)) :
    (((a :: xs).zip (xs ++ [b])).map (fun d => |f d.1 - f d.2|)).sum =
      rimVariation f a xs b := by
  induction xs generalizing a with
  | nil => simp [rimVariation]
  | cons x xs ih => simp [ih, rimVariation]

private theorem face_unit_potential_range {f : Fin n → ℚ} {g : Face G} (bin : Binary P f)
    (unit : occupancyQ P f g = 1) {a b : Fin n} (ag : a ∈ g.val) (bg : b ∈ g.val) :
    |f a - f b| ≤ 1 := by
  have gm := List.mem_toFinset.mp g.property
  have bounds := (G.facial _ gm).2
  have zipped : ((darts g.val).map Prod.fst) = g.val := by
    have perm : (g.val.rotateLeft 1).Perm g.val := by
      dsimp only [List.rotateLeft]
      split
      · rfl
      · exact List.perm_append_comm.trans (List.take_append_drop .. ▸ List.Perm.refl _)
    unfold darts
    exact List.map_fst_zip perm.length_eq.ge
  obtain ⟨⟨x,y⟩,dartOn,eq⟩ := List.mem_map.mp (show a ∈ (darts g.val).map Prod.fst by rwa [zipped])
  change x = a at eq
  subst x
  let val (p : Fin n × Fin n) := if P.part p.1 then f p.2 - f p.1 else f p.1 - f p.2
  let var (p : Fin n × Fin n) := |f p.1 - f p.2|
  have same (p) (hp : p ∈ darts g.val) : val p = var p := by
    let dp : Dart G := ⟨p, List.mem_toFinset.mpr (List.mem_flatMap.mpr
      ⟨g.val,gm,hp⟩)⟩
    have eq : val p = load P f (undirected dp) := by
      change val dp.val = _
      have h := P.cross _ _ (adjacent G dp)
      unfold val load src dst
      simp only [edge_pair]
      unfold edge
      by_cases le : dp.val.1 ≤ dp.val.2 <;> cases k : P.part dp.val.1 <;> simp [le,k,h]
    have nonnegative : 0 ≤ val p := by
      rw [eq]
      rcases bin (undirected dp) with h | h <;> simp [h]
    cases k : P.part p.1
    · have h : 0 ≤ f p.1 - f p.2 := by simpa [val,k] using nonnegative
      simp [val,var,k,abs_of_nonneg h]
    · have h : 0 ≤ f p.2 - f p.1 := by simpa [val,k] using nonnegative
      simp [val,var,k,abs_sub_comm (f p.1) (f p.2),abs_of_nonneg h]
  have total := boundary_occupancy P f g
  rw [unit] at total
  change ((darts g.val).map val).sum = _ at total
  rw [List.map_congr_left same] at total
  obtain ⟨tail,verts,edges⟩ := start_at_dart (by omega) dartOn
  have cyc : darts (a::y::tail) = (a::y::tail).zip ((y::tail)++[a]) := by
    have h : ¬(a::y::tail).length ≤ 1 := by simp
    simp [darts,List.rotateLeft,h,Nat.mod_eq_of_lt (by simp : 1 < (a::y::tail).length)]
  have mass := (edges.map var).sum_eq
  change ((darts (a::y::tail)).map (fun d => |f d.1-f d.2|)).sum = _ at mass
  rw [cyc,rimVariation_zip,total] at mass
  have lower := rimVariation_via f a a b (y::tail) (verts.mem_iff.mpr bg)
  rw [mass,abs_sub_comm (f b) (f a)] at lower
  linarith

/-- With one old wedge edge withdrawn and the other retained, the
incoming white is a minimum of the repaired potential on the face. -/
theorem relay_night_terminal_white_le {f : Fin n → ℚ} (bin : Binary P f)
    {q : Face G} (unit : occupancyQ P f q = 1) {z : Fin n} (wedge : LowWedge P r q z)
    {old : Edge G} (atOld : atVertex z old)
    (keep : ∀ e, q ∈ sides e → selected P r e → e ≠ old →
      load P f e = load P (initial P r) e) {x : Fin n} (xq : x ∈ q.val) :
    f z ≤ f x := by
  obtain ⟨v,vAdj,vOld,_⟩ := at_edge_value P atOld
  have qm := List.mem_toFinset.mp q.property
  obtain ⟨a,b,ab,ta,tb⟩ := two_neighbors qm wedge.1
  obtain ⟨y,ty,yv⟩ : ∃ y, Touch q.val z y ∧ y ≠ v := by
    by_cases eq : a = v
    · exact ⟨b,tb,fun h => ab (eq.trans h.symm)⟩
    · exact ⟨a,ta,eq⟩
  let e := undirected (dartOf G (touch_adj qm ty))
  obtain ⟨on,ends⟩ := dart_rim_data ty
  change (src G e = z ∧ dst G e = y) ∨ (src G e = y ∧ dst G e = z) at ends
  have different : e ≠ old := by
    intro eq
    have vAt : atVertex v e := eq.symm ▸ vOld
    have vz : v ≠ z := fun eq' => (G.simple z).2 (eq' ▸ vAdj)
    rcases ends with ⟨l,h⟩ | ⟨l,h⟩ <;> rcases vAt with a | a
    · exact vz (a.symm.trans l)
    · exact yv (h.symm.trans a)
    · exact yv (l.symm.trans a)
    · exact vz (a.symm.trans h)
  have black : P.part y = false := by simp [P.cross _ _ (touch_adj qm ty),wedge.2.1]
  have high := wedge.2.2.2 y ty
  have low := wedge.2.2.1
  have yrad := height_of_radius P r (touch_ends ty).2
  have zrad := height_of_radius P r wedge.1
  have ym := height_mod P r (center y)
  have zm := height_mod P r (center z)
  have qm' := height_mod P r (corner q)
  have diff : level P r z ≠ level P r y := by
    simp [phase,black,wedge.2.1] at yrad zrad ym zm qm'
    unfold level
    omega
  have chosen : selected P r e := by
    change level P r (src G e) ≠ level P r (dst G e)
    rcases ends with ⟨l,h⟩ | ⟨l,h⟩
    · simpa [l,h] using diff
    · simpa [l,h] using diff.symm
  have unchanged := keep e on chosen different
  have one : load P f e = 1 := by
    rw [unchanged]
    unfold initial
    rw [height_load,if_pos chosen]
  have value : f y - f z = 1 := by
    rcases ends with ⟨l,h⟩ | ⟨l,h⟩ <;> simpa [load,l,h,black,wedge.2.1] using one
  have range := (abs_le.mp (face_unit_potential_range P bin unit (touch_ends ty).2 xq)).2
  linarith

#print axioms relay_night_terminal_white_le
#print axioms face_unit_potential_range

end HeZhang.FacialMap.Sphere.Branch222
