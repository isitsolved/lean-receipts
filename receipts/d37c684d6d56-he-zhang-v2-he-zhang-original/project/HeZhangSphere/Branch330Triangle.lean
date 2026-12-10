import HeZhangSphere.Branch330Splice
import HeZhangSphere.Branch222Vacancies
import HeZhangSphere.DualTriangles

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

theorem empty_star_of_two_holes {x : Fin n} {a b : Face G} (xa : x ∈ a.val) (xb : x ∈ b.val) (ab : a ≠ b)
    {f : Fin n → ℚ} (bin : Binary P f) (ha : occupancyQ P f a = 0) (hb : occupancyQ P f b = 0)
    {e : Edge G} (xe : atVertex x e) : load P f e = 0 := by
  obtain ⟨c,proper⟩ := face_three_color G
  have ne : left G e ≠ right G e := fun eq => proper e (congrArg c eq)
  have on {q : Face G} (h : q ∈ sides e) : x ∈ q.val := by
    obtain ⟨i,j⟩ := side_contains h
    rcases xe with eq|eq
    · exact eq ▸ i
    · exact eq ▸ j
  have xl := on (q := left G e) (by simp [sides])
  have xr := on (q := right G e) (by simp [sides])
  by_cases l : left G e = a ∨ right G e = a
  · exact Branch222.empty_at_hole P f bin ha l
  by_cases t : left G e = b ∨ right G e = b
  · exact Branch222.empty_at_hole P f bin hb t
  have inA : a ≠ left G e := fun eq => l (Or.inl eq.symm)
  have inB : b ≠ left G e := fun eq => t (Or.inl eq.symm)
  rcases triangle_faces xa xb xl ab inA inB xr with eq|eq|eq
  · exact False.elim (l (Or.inr eq))
  · exact False.elim (t (Or.inr eq))
  · exact False.elim (ne eq.symm)

private theorem mix_occ (f g : Fin n → ℚ) (q : Face G) :
    occupancyQ P (fun x => f x + g x - initial P r x) q =
      occupancyQ P f q + occupancyQ P g q - occupancyQ P (initial P r) q := by
  have aux (xs : List (Fin n)) :
      (xs.map (signedValue P (fun x => f x + g x - initial P r x))).sum =
      (xs.map (signedValue P f)).sum + (xs.map (signedValue P g)).sum -
      (xs.map (signedValue P (initial P r))).sum := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons,List.sum_cons,ih]
      unfold signedValue; split <;> ring
  exact aux _

/-- The two actual repair sequences and the anchor determining the final
potential at every primal vertex. -/
def FractionalBands (x : Fin n) (F : Fin n → ℚ) : Prop :=
  ∃ (u g : Face G) (k : ℕ) (f h : Fin n → ℚ), Branch411.Repaired P r k u f ∧ u ≠ r ∧ EndedRay P r (height P r (corner u)/6) ∧
    height P r (corner g) = height P r (corner u)+6 ∧
    x ∈ u.val ∧ x ∈ g.val ∧ Binary P h ∧ InwardBands P r h ∧ InwardUses P r g h ∧
    (∀ (c : Face G → ZMod 3), (∀ e : Edge G, c (left G e) ≠ c (right G e)) → c g ≠ c r) ∧
    (∀ v, level P r v < height P r (corner g)/6 → h v = initial P r v) ∧
    F = anchorPotential P (fun v => f v + h v - initial P r v) x

/-- Any inward move realized by the support in the first high band
starts on a face incident to the anchor. -/
def AnchorFirstInward (x : Fin n) (F : Fin n → ℚ) : Prop :=
  ∀ (a d : Face G) (b w : Fin n), Inward P r a d b w →
    level P r b = level P r x+1 → F b ≠ initial P r b → x ∈ a.val

/-- The local fractional splice with the actual transported holes. Only
the upward strand and face incidences enter. No empty edge star, cost,
or circulation certificate is assumed. -/
theorem fill_entrance {u g p : Face G} {x k f} (outer : Branch411.Repaired P r k u f)
    (arm : Strand P r g (corner p)) (rise : height P r (corner g) = height P r (corner u)+6)
    (xu : x ∈ u.val) (xg : x ∈ g.val) (pu : p ≠ u)
    (ur : u ≠ r) (stopped : EndedRay P r (height P r (corner u)/6))
    (color : ∀ (c : Face G → ZMod 3), (∀ e : Edge G, c (left G e) ≠ c (right G e)) → c g ≠ c r)
    (uSlot : arity P r u = if u = r then 0 else 1)
    (gSlot : arity P r g = if g = p then 0 else 1) :
    ∃ h : Fin n → ℚ, Binary P h ∧ (supp P h).card = (supp P (initial P r)).card + 3 ∧
      (∀ e, atVertex x e → load P h e = 1) ∧
      FractionalBands P r x h ∧ AnchorFirstInward P r x h ∧
      ∀ face, occupancyQ P h face = arity P r face +
        (if face = r then 1 else 0) + (if face = p then 1 else 0) -
        (if face = u then 1 else 0) - (if face = g then 1 else 0) +
        (if x ∈ face.val then 1 else 0) := by
  classical
  obtain ⟨high,both,unit,card,defn,low,highBin,bands,uses,first,occ⟩ := join_repairs P r outer arm rise
  have ug : u ≠ g := by intro eq; rw [eq] at rise; omega
  have gr : g ≠ r := by intro eq; rw [eq,root_height] at rise; omega
  have allFaces (v : Face G) : occupancyQ P both v = arity P r v +
      (if v = r then 1 else 0) + (if v = p then 1 else 0) - (if v = u then 1 else 0) -
      (if v = g then 1 else 0) := by
    rw [funext defn,mix_occ,occ,Branch222.repaired_occupancy P r outer,initial_occ]; ring
  have hu : occupancyQ P both u = 0 := by
    rw [allFaces,uSlot,if_neg pu.symm,if_pos rfl,if_neg ug]
    by_cases ur : u = r <;> simp [ur]
  have hg : occupancyQ P both g = 0 := by
    rw [allFaces,gSlot]; by_cases gp : g = p <;> simp [gp,gr,Ne.symm ug] <;> simp_all
  have empty := fun e (he : atVertex x e) => empty_star_of_two_holes P xu xg ug unit hu hg he
  obtain ⟨newBin,cost⟩ := Branch222.fill_triangle P both unit x empty
  refine ⟨anchorPotential P both x,newBin,cost.trans (congrArg (·+3) card),
    fun e he => by simp [anchor_load,he,empty e he],
    ⟨u,g,k,f,high,outer,ur,stopped,rise,xu,xg,highBin,bands,uses,color,low,by rw [funext defn]⟩,?_,?_⟩
  · intro a d b w move hb changed
    have ub : height P r (corner u)/6 = level P r x := by
      have modU := height_mod P r (corner u)
      have near := height_of_radius P r xu
      have far := height_of_radius P r xg
      cases color : P.part x <;> simp [phase,color] at modU near far <;> unfold level <;> omega
    have hb' : level P r b = height P r (corner g)/6 := by omega
    have bx : b ≠ x := fun eq => by rw [eq] at hb; omega
    have fixed := (outer.invariants P r).2.1 b (by omega : height P r (corner u)/6 ≤ level P r b)
    change f b = initial P r b at fixed
    have eq : anchorPotential P both x b = high b := by
      rw [anchorPotential,defn,fixed,if_neg bx,add_zero,add_comm,add_sub_cancel_right]
    exact (first _ _ _ _ move hb' (fun init => changed (eq.trans init))).symm ▸ xg
  · intro face
    have one (v) : signedValue P (anchorPotential P both x) v = signedValue P both v + if v = x then 1 else 0 := by
      by_cases eq : v = x
      · subst v; cases col : P.part x <;> simp [signedValue,anchorPotential,signed,col] <;> ring
      · simp [signedValue,anchorPotential,eq]
    rw [←allFaces]
    unfold occupancyQ
    rw [←List.sum_toFinset _ (G.facial _ (List.mem_toFinset.mp face.property)).1,
      ←List.sum_toFinset _ (G.facial _ (List.mem_toFinset.mp face.property)).1]
    simp [one,Finset.sum_add_distrib]
end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.fill_entrance
