import HeZhangSphere.Branch411Below

namespace HeZhang.FacialMap.Sphere.Branch411
open Fold Site Branch600 Classical
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem Repaired.first_black {k q f} (rep : Repaired P r k q f) (pos : 0 < k) :
    ∃ b ∈ r.val, P.part b = false ∧ 0 < f b := by
  induction rep with
  | root => omega
  | @extend k p u t z f rep fan ar ih =>
    cases k with
    | zero =>
      cases rep
      refine ⟨u,fan.2.1,fan.1,?_⟩
      have nn : (0 : ℚ) ≤ (level P r u : ℚ) := by positivity
      simp [rhombusPotential,initial]; split <;> linarith
    | succ j =>
      obtain ⟨b,br,black,lt⟩ := ih (by omega)
      exact ⟨b,br,black,by unfold rhombusPotential; split_ifs <;> linarith⟩

private theorem Repaired.unique_zero_black {k q f} (rep : Repaired P r k q f)
    (pos : 0 < k) (sq : r.val.length = 4) {x y : Fin n}
    (bx : P.part x = false) (by' : P.part y = false) (zx : f x = 0) (zy : f y = 0) : x = y := by
  have root {v} (black : P.part v = false) (zero : f v = 0) : v ∈ r.val := by
    have old : level P r v = 0 := by
      rcases rep.range P r v with a|a <;> unfold initial at a
      · exact_mod_cast a.symm.trans zero
      · have nn : (0 : ℚ) ≤ (level P r v : ℚ) := by positivity
        linarith
    obtain ⟨g,vg,gh⟩ := black_has_low_corner P r black
    have cm := height_mod P r (corner g)
    simp [phase] at cm
    have gr : g = r := by
      by_contra nr
      obtain ⟨w,_,lo⟩ := lower_incident_center P r nr
      unfold level at old; omega
    exact gr ▸ vg
  obtain ⟨b,br,black,positive⟩ := rep.first_black P r pos
  let bases := r.val.filter (fun u => !P.part u)
  have mem {v} (vr : v ∈ r.val) (c : P.part v = false) : v ∈ bases := by simp [bases,vr,c]
  have total := (List.filter_append_perm P.part r.val).length_eq
  have count := face_whites P r
  simp only [List.length_append] at total
  have len : bases.length = 2 := by unfold bases; omega
  by_contra xy
  have xn : x ≠ b := by rintro rfl; linarith
  have yn : y ≠ b := by rintro rfl; linarith
  have cap := packing_length [x,y,b] bases (by simp [xy,xn,yn])
    (by simp [mem (root bx zx) bx,mem (root by' zy) by',mem br black])
  simp [len] at cap

/-- A nonempty repaired ray cannot miss a cut on level zero. The root
has only two black centers and its first rhombus raises one of them.
The other alone cannot support a closed boundary. -/
theorem Repaired.no_zero_cut {k q f} (rep : Repaired P r k q f) (pos : 0 < k)
    (sq : r.val.length = 4) (s : Face G → Bool) (hi : ∃ g, s g = true) (lo : ∃ g, s g = false) :
    ¬∀ e : Edge G, s (left G e) ≠ s (right G e) → f (src G e) = 0 ∧ f (dst G e) = 0 := by
  intro cut
  let mask (v : Fin n) : ℕ := if f v = 0 then 0 else 1
  have bc : BoundaryAt s mask 0 := fun e diff => by simp [mask,(cut e diff).1,(cut e diff).2]
  have allWhite {v} (white : P.part v = true) {g : Face G} (vg : v ∈ g.val) : Strict s (s g) v := by
    obtain ⟨S⟩ := link_exists (G := G) v
    have black (i) : P.part (S.nbr i) = false := by simp [P.cross _ _ (S.adjacent i),white]
    obtain ⟨u,rest⟩ : ∃ u : Fin 3, ∀ i, i ≠ u → f (S.nbr i) ≠ 0 := by
      by_cases ex : ∃ i, f (S.nbr i) = 0
      · obtain ⟨u,zu⟩ := ex
        exact ⟨u,fun i iu zi => iu (S.nbrs (rep.unique_zero_black P r pos sq (black i) (black u) zi zu))⟩
      · exact ⟨0,fun i _ zi => ex ⟨i,zi⟩⟩
    have shore (i) : s (S.face i) = s (S.face u) := by
      by_cases eq : i = u
      · rw [eq]
      obtain ⟨j,ji,ju⟩ := (by decide : ∀ i u : Fin 3, ∃ j, j ≠ i ∧ j ≠ u) i u
      have pure := strict_off_level bc (show mask (S.nbr j) ≠ 0 by simp [mask,rest j ju])
        (touch_ends ((S.touches u j).mpr ju.symm)).2
      exact pure _ (touch_ends ((S.touches i j).mpr ji.symm)).2
    intro t vt
    obtain ⟨i,rfl⟩ := S.corners _ vg
    obtain ⟨j,rfl⟩ := S.corners _ vt
    exact (shore j).trans (shore i).symm
  have same (e : Edge G) : s (left G e) = s (right G e) := by
    have l := side_contains (Finset.mem_insert_self _ _ : left G e ∈ sides e)
    have d := side_contains (show right G e ∈ sides e by simp [sides])
    cases b : P.part (src G e) with
    | true => exact allWhite b d.1 _ l.1
    | false =>
      have w := P.cross _ _ (adjacent G e.val)
      change P.part (dst G e) = !P.part (src G e) at w
      simp [b] at w
      exact allWhite w d.2 _ l.2
  obtain ⟨a,ha⟩ := hi
  obtain ⟨b,hb⟩ := lo
  have eq := dual_connected G s same a b
  simp [ha,hb] at eq

/-- If the double terminal is in the first integer layer, the exclusions
of the bottom and all upper levels meet, so either wedge gives the exact
completely forcing upper bound without a separate geometric certificate. -/
theorem first_layer_double {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 4) (qb : squares B = 1) (qc : squares C = 1)
    (ra : r.val ∈ A) (sq : r.val.length = 4) {t z w} (saddle : 2 ≤ arity P r t)
    (one : height P r (corner t) ≤ 6) (l : LowWedge P r t z) (l' : LowWedge P r t w) (ne : z ≠ w) :
    cfSize G (2*A.length+B.length) := by
  obtain ⟨k,f,p,x,rep,_,_,_,_,card,bad⟩ :=
    double_failure_below P r part ac bc cc qa qb qc ra sq saddle l l' ne
  let U := support P (anchorPotential P f x)
  have force : forcing G (primalEdges G U) := by
    by_contra fail
    obtain ⟨s,h,short,yes,no,_,_,_,cut,_⟩ := bad fail
    have pos : 0 < k := by
      cases rep with
      | root => simp [arity,lows,below,root_height] at saddle
      | extend => omega
    obtain rfl : h = 0 := by omega
    exact rep.no_zero_cut P r pos sq s yes no (by simpa using cut)
  exact ⟨primalEdges G U,U.nodup_toList.map (fun _ _ h => Subtype.ext (Subtype.ext h)),
    by simpa [U,primalEdges] using card,fun _ he => by
      obtain ⟨e,_,rfl⟩ := List.mem_map.mp he
      exact ⟨e.property,adjacent G e.val⟩,force⟩

end HeZhang.FacialMap.Sphere.Branch411
#print axioms HeZhang.FacialMap.Sphere.Branch411.Repaired.no_zero_cut
#print axioms HeZhang.FacialMap.Sphere.Branch411.first_layer_double
