import HeZhangSphere.Branch330MainPathRise
import HeZhangSphere.Branch600Anchor
import HeZhangSphere.ClassPatch
import HeZhangSphere.PatchContact

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
variable {n : ℕ} {G : Map n}
variable {A B C : List (List (Fin n))}

private theorem face_at (part : (A ++ B ++ C).Perm G.faces)
    {X : List (List (Fin n))} (sub : ∀ f ∈ X, f ∈ A ++ B ++ C) (cov : CoversOnce X)
    (x : Fin n) : ∃ f : Face G, f.val ∈ X ∧ x ∈ f.val := by
  obtain ⟨f,fx,xf⟩ := List.mem_flatten.mp (cov.mem_iff.mpr (List.mem_finRange x))
  exact ⟨⟨f,List.mem_toFinset.mpr (part.mem_iff.mp (sub f fx))⟩,fx,xf⟩

private theorem three_at (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    {x : Fin n} {a b c : Face G} (aA : a.val ∈ A) (bB : b.val ∈ B) (cC : c.val ∈ C)
    (xa : x ∈ a.val) (xb : x ∈ b.val) (xc : x ∈ c.val)
    {f : Face G} (xf : x ∈ f.val) : f = a ∨ f = b ∨ f = c := by
  have cl : f.val ∈ A ∨ f.val ∈ B ∨ f.val ∈ C := by
    simpa [or_assoc] using part.mem_iff.mpr (List.mem_toFinset.mp f.property)
  rcases cl with fA|fB|fC
  · exact Or.inl (Subtype.ext (common_vertex_unique (cover_separates ac) fA aA xf xa))
  · exact Or.inr (Or.inl (Subtype.ext (common_vertex_unique (cover_separates bc) fB bB xf xb)))
  · exact Or.inr (Or.inr (Subtype.ext (common_vertex_unique (cover_separates cc) fC cC xf xc)))

private theorem side_at {x : Fin n} {e : Edge G} (atx : atVertex x e) {f : Face G}
    (side : f ∈ sides e) : x ∈ f.val := by
  obtain ⟨u,v⟩ := side_contains side
  rcases atx with rfl|rfl <;> assumption

private theorem main_head_side (Q : Bipartition G) (e : Edge G) : head Q e ∈ sides e := by
  rw [main_sides Q e]; simp

/-- If a selected edge meets a corner at an integer level, its load on
that layer is positive. -/
theorem main_layer_of_selected (P : Bipartition G) (r : Face G) {e : Edge G}
    (hit : selected P r e) {f : Face G} (side : f ∈ sides e)
    {h : ℕ} (lev : height P r (corner f) = 6*h) :
    0 < load P (layerPotential P r h) e := by
  have size := (selected_at_height P r hit side).symm.trans lev
  change level P r (src G e) ≠ level P r (dst G e) at hit
  rw [layer_load,if_pos]
  · norm_num
  · by_cases lt : level P r (src G e) ≤ level P r (dst G e)
    · rw [max_eq_right lt] at size
      have smaller : ¬h ≤ level P r (src G e) := by omega
      have larger : h ≤ level P r (dst G e) := by omega
      simp [smaller,larger]
    · rw [max_eq_left (by omega)] at size
      have smaller : ¬h ≤ level P r (dst G e) := by omega
      have larger : h ≤ level P r (src G e) := by omega
      simp [smaller,larger]

private theorem neighbor_face_gap (P : Bipartition G) (r : Face G)
    {x : Fin n} {a b : Face G} (xa : x ∈ a.val) (xb : x ∈ b.val) :
    height P r (corner a) ≤ height P r (corner b)+6 ∧
      height P r (corner b) ≤ height P r (corner a)+6 := by
  have aa := height_of_radius P r xa
  have bb := height_of_radius P r xb
  cases xp : P.part x <;> simp [phase,xp] at aa bb <;> omega

/-- A selected edge at a root vertex is the base of its triangular cap. -/
private theorem root_cap_at_with_centroid (P Q : Bipartition G) (r : Face G)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (step : ∀ d, classColor A B (head Q d) = classColor A B (tail Q d) + 1)
    (ra : r.val ∈ A) {b : Face G} (bB : b.val ∈ B)
    {x : Fin n} {base : Edge G} (xr : x ∈ r.val) (xb : x ∈ b.val)
    (xe : atVertex x base) (hit : selected P r base) :
    ∃ c : Face G, height P r (corner b) = 6 ∧ MainArc Q r b ∧
      tail Q base = b ∧ head Q base = c ∧
      0 < load P (layerPotential P r 1) base ∧ MainArc Q c r ∧ c.val ∈ C ∧ x ∈ c.val := by
  classical
  obtain ⟨c,cC,xc⟩ := face_at part (fun _ hc => by simp [hc]) cc x
  have colr := (main_class_A_iff (B := B)).mpr ra
  have colb := main_class_B part bB
  have colc := (main_class_C_iff part).mpr cC
  have rb : r ≠ b := fun eq => main_A_not_B part ra (eq.symm ▸ bB)
  have cr : c ≠ r := fun eq => (main_C_not_AB part cC).1 (eq.symm ▸ ra)
  have br : b ≠ r := rb.symm
  obtain ⟨e,_,es⟩ := incident_dual_edge xr xb rb
  obtain ⟨d,_,ds⟩ := incident_dual_edge xc xr cr
  obtain ⟨er,eb⟩ := main_oriented_edge Q step es colr (by simpa using colb)
  obtain ⟨dc,dr⟩ := main_oriented_edge Q step ds colc (by
    have z : (2 : ZMod 3)+1 = 0 := by decide
    rw [z]; exact colr)
  have absent : r ∉ sides base := by
    intro side
    apply root_missed P r base _ hit
    simpa [sides,eq_comm] using side
  have only {f : Face G} (side : f ∈ sides base) : f = b ∨ f = c :=
    (three_at part ac bc cc ra bB cC xr xb xc (side_at xe side)).resolve_left
      (fun h => absent (h ▸ side))
  have ab : sides base = {b,c} := by
    have left := only (main_tail_side Q base)
    have right := only (main_head_side Q base)
    have orient := step base
    rw [main_sides Q base]
    rcases left with l|l <;> rcases right with r'|r'
    · rw [l,r',colb] at orient
      exact ((by decide : (1 : ZMod 3) ≠ 1+1) orient).elim
    · rw [l,r']
    · rw [l,r',Finset.pair_comm]
    · rw [l,r',colc] at orient
      exact ((by decide : (2 : ZMod 3) ≠ 2+1) orient).elim
  obtain ⟨tb,hc⟩ := main_oriented_edge Q step ab colb (by simpa using colc)
  have bh : height P r (corner b) = 6 := by
    have gap := (neighbor_face_gap P r xr xb).2
    rw [root_height] at gap
    have m := height_mod P r (corner b)
    simp [phase] at m
    obtain ⟨v,_,h⟩ := lower_incident_center P r br
    omega
  have pos := main_layer_of_selected P r hit
    (by rw [ab]; simp : b ∈ sides base) (h := 1) (by simpa using bh)
  exact ⟨c,bh,⟨e,er,eb⟩,tb,hc,pos,⟨d,dc,dr⟩,cC,xc⟩

/-- The first-layer cap works at any prescribed upward root port. -/
theorem root_cap_from_with_centroid (P Q : Bipartition G) (r : Face G)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (step : ∀ d, classColor A B (head Q d) = classColor A B (tail Q d) + 1)
    (ra : r.val ∈ A) {b : Face G} (bB : b.val ∈ B) (rb : MainArc Q r b) :
    ∃ (c : Face G) (base : Edge G), height P r (corner b) = 6 ∧
      tail Q base = b ∧ head Q base = c ∧
      0 < load P (layerPotential P r 1) base ∧ MainArc Q c r ∧ c.val ∈ C ∧
      ∃ x ∈ r.val, x ∈ b.val ∧ x ∈ c.val ∧ P.part x = true := by
  classical
  obtain ⟨e,ta,hb⟩ := rb
  have es : sides e = {r,b} := by rw [main_sides Q e,ta,hb]
  have adj : dst G e ∈ G.neighbors (src G e) := adjacent G e.val
  obtain ⟨x,xe,xWhite⟩ : ∃ x : Fin n, atVertex x e ∧ P.part x = true := by
    cases hx : P.part (src G e)
    · exact ⟨_,Or.inr rfl,by simp [P.cross _ _ adj,hx]⟩
    · exact ⟨_,Or.inl rfl,hx⟩
  have xr := side_at xe (by rw [es]; simp : r ∈ sides e)
  have xb := side_at xe (by rw [es]; simp : b ∈ sides e)
  obtain ⟨y,adjXY,yr⟩ : ∃ y ∈ G.neighbors x, y ∉ r.val := by
    obtain ⟨i,j,ne,ti,tj⟩ := two_neighbors (List.mem_toFinset.mp r.property) xr
    by_contra all
    push_neg at all
    have sub : (G.neighbors x).toFinset ⊆ {i,j} := by
      intro y hy
      have xy := List.mem_toFinset.mp hy
      have touch := Disk.facial_induced xy xr (all y xy)
      rcases Disk.two_rim_options ti tj ne touch with rfl|rfl <;> simp
    have card := Finset.card_le_card sub
    rw [List.toFinset_card_of_nodup (G.simple x).1,G.cubic] at card
    simp [ne] at card
  let base := undirected (dartOf G adjXY)
  have ends : (src G base = x ∧ dst G base = y) ∨ (src G base = y ∧ dst G base = x) := by
    have pair : base.val.val = FacialMap.edge x y := edge_pair _
    unfold src dst
    rw [pair]
    unfold FacialMap.edge
    split <;> simp
  have rise := anchor_base (P := P) xWhite xr adjXY yr
  have atX : atVertex x base := ends.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)
  have hit : selected P r base := by
    unfold selected
    rcases ends with ⟨s,t⟩|⟨s,t⟩ <;> rw [s,t] <;> omega
  obtain ⟨c,lev,_,tb,hc,pos,close,cC,xc⟩ := root_cap_at_with_centroid P Q r part ac bc cc step ra bB xr xb atX hit
  exact ⟨c,base,lev,tb,hc,pos,close,cC,x,xr,xb,xc,xWhite⟩

theorem saddle_free_root_cap_from (P Q : Bipartition G) (r : Face G)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (step : ∀ d, classColor A B (head Q d) = classColor A B (tail Q d) + 1)
    (ra : r.val ∈ A) {b : Face G} (bB : b.val ∈ B) (rb : MainArc Q r b) :
    ∃ (c : Face G) (base : Edge G), height P r (corner b) = 6 ∧
      tail Q base = b ∧ head Q base = c ∧
      0 < load P (layerPotential P r 1) base ∧ MainArc Q c r := by
  obtain ⟨c,e,bh,et,eh,pos,close,_,_⟩ :=
    root_cap_from_with_centroid P Q r part ac bc cc step ra bB rb
  exact ⟨c,e,bh,et,eh,pos,close⟩

/-- A square source has a genuine triangular cap. Its selected base
leads from B to C on the first layer in positive color order. -/
theorem saddle_free_root_cap (P Q : Bipartition G) (r : Face G)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (step : ∀ d, classColor A B (head Q d) = classColor A B (tail Q d) + 1)
    (ra : r.val ∈ A) (sq : r.val.length = 4) :
    ∃ (b c : Face G) (base : Edge G), b.val ∈ B ∧ height P r (corner b) = 6 ∧
      MainArc Q r b ∧ tail Q base = b ∧ head Q base = c ∧
      0 < load P (layerPotential P r 1) base ∧ MainArc Q c r := by
  obtain ⟨x,_,_,base,xr,_,_,_,xe,bsel,_⟩ := square_anchor P r sq
  obtain ⟨b,bB,xb⟩ := face_at part (fun _ hb => by simp [hb]) bc x
  obtain ⟨c,bh,rb,tb,hc,pos,close,_,_⟩ := root_cap_at_with_centroid P Q r part ac bc cc step ra bB xr xb xe
    (Finset.mem_filter.mp bsel).2
  exact ⟨b,c,base,bB,bh,rb,tb,hc,pos,close⟩

/-- Every edge from the last A layer into the B peak admits a cap.
The opposite edge sits on the last layer and points from C back to A. -/
theorem saddle_free_peak_cap (P Q : Bipartition G) (r : Face G)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (free : ∀ z : Site G, ¬Critical P r z)
    (step : ∀ d, classColor A B (head Q d) = classColor A B (tail Q d) + 1)
    {a p : Face G} {k : ℕ} (kp : 0 < k) (aA : a.val ∈ A) (pB : p.val ∈ B)
    (ah : height P r (corner a) = 6*k) (ph : height P r (corner p) = 6*(k+1))
    (above : ∀ g : Face G, g ≠ p → height P r (corner g) < height P r (corner p))
    (arity0 : arity P r p = 0) (ap : MainArc Q a p) :
    ∃ (c : Face G) (base : Edge G), tail Q base = c ∧ head Q base = a ∧
      0 < load P (layerPotential P r k) base ∧ MainArc Q p c := by
  classical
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
  obtain ⟨cap,_,sidesCap⟩ := incident_dual_edge xp xc pc
  have cc' := (main_class_C_iff part).mpr cC
  have ac' := (main_class_A_iff (B := B)).mpr aA
  have pc' := main_class_B part pB
  obtain ⟨tb,hb⟩ := main_oriented_edge Q step sidesBase cc' (by
    have z : (2 : ZMod 3)+1 = 0 := by decide
    rw [z]; exact ac')
  obtain ⟨tc,hc⟩ := main_oriented_edge Q step sidesCap pc' (by simpa using cc')
  have baseAdj : dst G base ∈ G.neighbors (src G base) := adjacent G base.val
  obtain ⟨y,xy,yb,yy⟩ : ∃ y : Fin n, x ≠ y ∧ atVertex y base ∧ P.part y = true := by
    rcases xb with sx|dx
    · exact ⟨dst G base,sx ▸ (unequal G base.val),
        .inr rfl,by simp [P.cross _ _ baseAdj,sx,xx]⟩
    · have rev := P.cross _ _ (G.symmetric _ _ baseAdj)
      exact ⟨src G base,dx ▸ (unequal G base.val).symm,.inl rfl,by simp [rev,dx,xx]⟩
  have ya := side_at yb (by rw [sidesBase]; simp : a ∈ sides base)
  have yc := side_at yb (by rw [sidesBase]; simp : c ∈ sides base)
  have np : y ∉ p.val := by
    intro yp
    have sub : starFaces (G := G) x ⊆ starFaces (G := G) y := by
      intro f hf
      have fx := (Finset.mem_filter.mp hf).2
      rcases three_at part ac bc cc aA pB cC xa xp xc fx with rfl|rfl|rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ya⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,yp⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,yc⟩
    exact xy (starFaces_unique sub)
  have yrad := height_of_radius P r ya
  simp [phase,yy] at yrad
  have ylow : height P r (center y)+2 = height P r (corner a) := by
    refine yrad.resolve_left ?_
    intro high
    obtain ⟨b,bB,yb⟩ := face_at part (fun _ hb => by simp [hb]) bc y
    have rad := height_of_radius P r yb
    simp [phase,yy] at rad
    have neq := saddle_free_AB_no_equal_high P r part ac bc cc qa qb qc ra sq free aA bB ya yb yy (by omega)
    have beq : height P r (corner b) = height P r (corner p) := by omega
    by_cases bp : b = p
    · exact np (bp ▸ yb)
    · have lt := above b bp
      omega
  have pr : p ≠ r := fun ep => main_A_not_B part ra (ep ▸ pB)
  have xrad := height_of_radius P r xp
  have lx := zero_arity_centers P r pr arity0 x xp
  simp [phase,xx] at xrad
  have xlevel : level P r x = k := by unfold level; omega
  have ylevel : level P r y = k-1 := by unfold level; omega
  have hit : selected P r base := by
    unfold selected
    rcases xb with hx|hx <;> rcases yb with hy|hy
    · exact False.elim (xy (hx.symm.trans hy))
    · rw [hx,hy,xlevel,ylevel]; omega
    · rw [hx,hy,xlevel,ylevel]; omega
    · exact False.elim (xy (hx.symm.trans hy))
  have pos := main_layer_of_selected P r hit (by rw [sidesBase]; simp : a ∈ sides base) ah
  exact ⟨c,base,tb,hb,pos,⟨cap,tc,hc⟩⟩

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.saddle_free_root_cap
#print axioms HeZhang.FacialMap.Sphere.Branch330.saddle_free_root_cap_from
#print axioms HeZhang.FacialMap.Sphere.Branch330.saddle_free_peak_cap
#print axioms HeZhang.FacialMap.Sphere.Branch330.root_cap_from_with_centroid
