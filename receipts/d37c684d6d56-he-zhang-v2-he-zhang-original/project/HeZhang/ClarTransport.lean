import HeZhang.DartOwner

namespace HeZhang.FacialMap

private def nextIndex (length i : Nat) := if i+1 < length then i+1 else 0

private theorem dart_positions {V : Type} {f : List V} {x y : V}
    (long : 2 < f.length) (hd : (x,y) ∈ darts f) :
    ∃ (i : Nat) (hi : i < f.length) (hj : nextIndex f.length i < f.length),
      f[i] = x ∧ f[nextIndex f.length i] = y := by
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp hd
  have ilt : i < f.length := by simpa [darts_length] using hi
  have slt : nextIndex f.length i < f.length := by unfold nextIndex; split <;> omega
  refine ⟨i,ilt,slt,?_,?_⟩
  all_goals unfold darts at eq
  all_goals rw [List.getElem_zip] at eq
  · exact (Prod.mk.inj eq).1
  · have h := (Prod.mk.inj eq).2
    simp only [List.rotateLeft, show ¬f.length ≤ 1 by omega, if_false,
      Nat.mod_eq_of_lt (show 1 < f.length by omega)] at h
    by_cases hs : i+1 < f.length
    · rw [List.getElem_append_left (by simp; omega),List.getElem_drop] at h
      simpa [nextIndex,hs,Nat.add_comm] using h
    · rw [List.getElem_append_right (by simp; omega),List.getElem_take] at h
      have hz : i - (f.length - 1) = 0 := by omega
      simpa [nextIndex,hs,hz] using h

private theorem position_unique {V : Type} {f : List V} (hd : f.Nodup)
    {i j : Nat} {hi : i < f.length} {hj : j < f.length} (eq : f[i] = f[j]) : i = j := by
  have pair := List.pairwise_iff_getElem.mp hd
  by_cases hij : i < j
  · exact False.elim (pair i j hi hj hij eq)
  by_cases hji : j < i
  · exact False.elim (pair j i hj hi hji eq.symm)
  omega

theorem distinct_sides_of_edge {n} (G : Map n) {x y : Fin n} (hxy : y ∈ G.neighbors x) :
    ∃ f ∈ G.faces, ∃ g ∈ G.faces, f ≠ g ∧ x ∈ f ∧ y ∈ f ∧ x ∈ g ∧ y ∈ g := by
  have side {u v : Fin n} (h : v ∈ G.neighbors u) : ∃ f ∈ G.faces, (u,v) ∈ darts f := by
    apply List.mem_flatMap.mp
    apply G.embedding.mem_iff.mpr
    exact List.mem_flatMap.mpr ⟨u,by simp [List.finRange,List.mem_ofFn],List.mem_map.mpr ⟨v,h,rfl⟩⟩
  obtain ⟨f,hf,df⟩ := side hxy
  obtain ⟨g,hg,dg⟩ := side (G.symmetric x y hxy)
  have long (k) (hk : k ∈ G.faces) : 2 < k.length := by
    rcases (G.facial k hk).2 with h | h <;> omega
  obtain ⟨i,hi,si,fx,fy⟩ := dart_positions (long f hf) df
  obtain ⟨j,hj,sj,gy,gx⟩ := dart_positions (long g hg) dg
  refine ⟨f,hf,g,hg,?_,fx ▸ List.getElem_mem hi,fy ▸ List.getElem_mem si,
    gx ▸ List.getElem_mem sj,gy ▸ List.getElem_mem hj⟩
  intro eq
  subst g
  have ij := position_unique (G.facial f hf).1 (fy.trans gy.symm)
  have ji := position_unique (G.facial f hf).1 (gx.trans fx.symm)
  have := long f hf
  unfold nextIndex at ij ji
  split at ij <;> split at ji <;> omega

theorem common_vertex_unique {V : Type} {fs : List (List V)}
    (sep : fs.Pairwise (fun f g => ∀ x ∈ f, x ∉ g))
    {f g : List V} (hf : f ∈ fs) (hg : g ∈ fs) {x : V} (fx : x ∈ f) (gx : x ∈ g) : f = g := by
  induction fs with
  | nil => simp at hf
  | cons t ts ih =>
    obtain ⟨apart,tail⟩ := List.pairwise_cons.mp sep
    rcases List.mem_cons.mp hf with rfl | fTail
    · rcases List.mem_cons.mp hg with rfl | hg
      · rfl
      · exact False.elim (apart _ hg _ fx gx)
    · rcases List.mem_cons.mp hg with rfl | hg
      · exact False.elim (apart _ fTail _ gx fx)
      · exact ih tail fTail hg

theorem cover_separates {n} {fs : List (List (Fin n))} (hc : CoversOnce fs) :
    fs.Pairwise (fun f g => ∀ x ∈ f, x ∉ g) := by
  have nd := hc.nodup_iff.mpr (finRange_nodup n)
  exact (List.pairwise_flatten.mp nd).2.imp fun h x hx hy => h x hx x hy rfl

/-- Three colors identify the covering face across an edge: the two edge
faces already use distinct colors, so two disjoint covering faces have only
the third color available. -/
private theorem adjacent_packing_color {n} (G : Map n) (color : List (Fin n) → Fin 3)
    (unique : ∀ {f g} {x : Fin n}, f ∈ G.faces → g ∈ G.faces →
      x ∈ f → x ∈ g → color f = color g → f = g)
    {fs : List (List (Fin n))} (included : ∀ f ∈ fs, f ∈ G.faces)
    (sep : fs.Pairwise (fun f g => ∀ x ∈ f, x ∉ g))
    {x y f g} (adj : y ∈ G.neighbors x) (hf : f ∈ fs) (hg : g ∈ fs)
    (hx : x ∈ f) (hy : y ∈ g) : color f = color g := by
  by_cases equal : f = g
  · exact congrArg color equal
  obtain ⟨s,hs,t,ht,st,xs,ys,xt,yt⟩ := distinct_sides_of_edge G adj
  have avoid {w} (hw : w ∈ G.faces) (xw : x ∈ w) (yw : y ∈ w) :
      color f ≠ color w ∧ color g ≠ color w := by
    constructor
    · intro e
      have fw := unique (included f hf) hw hx xw e
      exact equal (common_vertex_unique sep hf hg (fw ▸ yw) hy)
    · intro e
      have gw := unique (included g hg) hw hy yw e
      exact equal (common_vertex_unique sep hf hg hx (gw ▸ xw))
  have cs : color s ≠ color t := fun e => st (unique hs ht xs xt e)
  obtain ⟨fs',gs⟩ := avoid hs xs ys
  obtain ⟨ft,gt⟩ := avoid ht xt yt
  omega

/-- Any packing covering all but at most two vertices is monochromatic:
3-connectivity lets us propagate its color through the covered vertices. -/
theorem near_full_monochromatic {n} (G : Map n) (color : List (Fin n) → Fin 3)
    (unique : ∀ {f g} {x : Fin n}, f ∈ G.faces → g ∈ G.faces →
      x ∈ f → x ∈ g → color f = color g → f = g)
    (fs : List (List (Fin n))) (included : ∀ f ∈ fs, f ∈ G.faces)
    (sep : fs.Pairwise (fun f g => ∀ x ∈ f, x ∉ g))
    (full : n ≤ fs.flatten.length + 2) : ∃ c, ∀ f ∈ fs, color f = c := by
  classical
  let holes := (List.finRange n).filter (fun x => x ∉ fs.flatten)
  have outside (x : Fin n) : x ∉ holes ↔ x ∈ fs.flatten := by
    simp [holes,List.finRange,List.mem_ofFn]
  have flatNd : fs.flatten.Nodup := List.pairwise_flatten.mpr
    ⟨fun f hf => (G.facial f (included f hf)).1,
     sep.imp (fun h x hx y hy (e : x = y) => h x hx (e ▸ hy))⟩
  have nd : (fs.flatten ++ holes).Nodup := List.pairwise_append.mpr
    ⟨flatNd,(finRange_nodup n).filter _,fun x hx y hy e => (outside y).mpr (e ▸ hx) hy⟩
  have cap := packing_length _ (List.finRange n) nd (by intros; simp [List.finRange,List.mem_ofFn])
  simp only [List.length_append,List.length_finRange] at cap
  have short : holes.length ≤ 2 := by omega
  have order := G.order
  obtain ⟨root,covered⟩ := List.exists_mem_of_length_pos (show 0 < fs.flatten.length by omega)
  obtain ⟨base,hb,rb⟩ := List.mem_flatten.mp covered
  refine ⟨color base,?_⟩
  intro f hf
  have fl := (G.facial f (included f hf)).2
  obtain ⟨x,hx⟩ := List.exists_mem_of_length_pos (show 0 < f.length by omega)
  have reach := G.connected holes short root x ((outside root).mpr covered)
    ((outside x).mpr (List.mem_flatten.mpr ⟨f,hf,hx⟩))
  have along {v} (path : Reach (fun u w => w ∈ G.neighbors u) holes root v) :
      ∀ g ∈ fs, v ∈ g → color g = color base := by
    induction path with
    | start _ =>
      intro g hg hrg
      exact congrArg color (common_vertex_unique sep hg hb hrg rb)
    | @step u v prev adj _ ih =>
      intro g hg hvg
      have safe : u ∉ holes := by cases prev <;> assumption
      obtain ⟨t,ht,ut⟩ := List.mem_flatten.mp ((outside u).mp safe)
      exact (adjacent_packing_color G color unique included sep adj ht hg ut hvg).symm.trans (ih t ht ut)
  exact along reach f hf hx

theorem clar_le_largest_class {n} (G : Map n) (A B C : List (List (Fin n)))
    (partition : (A ++ B ++ C).Perm G.faces)
    (aCover : CoversOnce A) (bCover : CoversOnce B) (cCover : CoversOnce C)
    (ab : B.length ≤ A.length) (bc : C.length ≤ B.length)
    (k : Nat) (hk : faceSize G true k) : k ≤ A.length := by
  classical
  apply Classical.byContradiction
  intro larger
  obtain ⟨_,fs,nd,rfl,faces,disjoint⟩ := hk
  have inc := fun f hf => (faces f hf).1
  have sep := disjoint rfl
  have quotas := ordered_face_quotas G A B C partition aCover bCover cCover ab bc
  have atLeastTwo : 2 ≤ squares A := by
    rcases quotas with h | h | h | h <;> obtain ⟨ha,_,_,_⟩ := h <;> omega
  have len := color_incidence G A (fun f hf => partition.mem_iff.mp (by simp [hf])) aCover
  have total := boundary_count fs (fun f hf => (G.facial f (inc f hf)).2)
  have cap := square_capacity G fs nd inc
  have dlen : (fs.flatMap darts).length = fs.flatten.length := by
    simp [List.length_flatMap,Function.comp_def,darts_length]
  have near : n ≤ fs.flatten.length + 2 := by omega
  let color : List (Fin n) → Fin 3 := fun f => if f ∈ A then 0 else if f ∈ B then 1 else 2
  let pool : Fin 3 → List (List (Fin n)) := fun i => if i = 0 then A else if i = 1 then B else C
  have inColor (f) (hf : f ∈ G.faces) : f ∈ pool (color f) := by
    have mem := partition.mem_iff.mpr hf
    simp only [List.mem_append] at mem
    by_cases ha : f ∈ A <;> by_cases hb : f ∈ B <;> simp_all [pool,color]
  have separates (c) := show (pool c).Pairwise (fun f g => ∀ x ∈ f, x ∉ g) by
    unfold pool
    split
    · exact cover_separates aCover
    · split
      · exact cover_separates bCover
      · exact cover_separates cCover
  have unique {f g} {x : Fin n} (hf : f ∈ G.faces) (hg : g ∈ G.faces)
      (hx : x ∈ f) (gx : x ∈ g) (e : color f = color g) : f = g :=
    common_vertex_unique (separates (color g)) (e ▸ inColor f hf) (inColor g hg) hx gx
  obtain ⟨c,hc⟩ := near_full_monochromatic G color unique fs inc sep near
  have bound := packing_length fs (pool c) nd (fun f hf => hc f hf ▸ inColor f (inc f hf))
  have maxSize : (pool c).length ≤ A.length := by
    unfold pool
    split
    · exact Nat.le_refl _
    · split
      · exact ab
      · exact Nat.le_trans bc ab
  exact larger (Nat.le_trans bound maxSize)

#print axioms distinct_sides_of_edge
#print axioms near_full_monochromatic
#print axioms clar_le_largest_class

end HeZhang.FacialMap
