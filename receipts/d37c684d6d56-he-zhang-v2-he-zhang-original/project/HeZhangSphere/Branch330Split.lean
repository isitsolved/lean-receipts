import HeZhangSphere.Branch330Crossing
import HeZhangSphere.Branch330Above

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold
variable {n : ℕ} {G : Map n}

theorem rim_value {α β : Type} (L : α → β) (f : List α)
    (flat : ∀ d ∈ darts f, L d.1 = L d.2) {a b} (ha : a ∈ f) (hb : b ∈ f) :
    L a = L b := by
  have chain (x t : α) (xs : List α)
      (h : ∀ d ∈ (x :: xs).zip (xs ++ [t]), L d.1 = L d.2) :
      ∀ y ∈ x :: xs, L x = L y := by
    induction xs generalizing x with
    | nil => simp
    | cons v vs ih =>
      intro y hy
      rcases List.mem_cons.mp hy with rfl | mem
      · rfl
      · exact (h (x,v) (by simp [List.zip])).trans
          (ih v (fun d hd => h d (by simpa [List.zip] using Or.inr hd)) y mem)
  cases f with
  | nil => simp at ha
  | cons x xs =>
    have rot : (x::xs).rotateLeft 1 = xs ++ [x] := by
      cases xs <;> simp [List.rotateLeft,Nat.mod_eq_of_lt]
    rw [darts,rot] at flat
    exact (chain x x xs flat a ha).symm.trans (chain x x xs flat b hb)

def Foot : Site G → Fin n → Prop
  | corner g, x => x ∈ g.val
  | center y, x => y = x

/-- Strictly low points communicate through all rims on which the vertex
label is constant. A corner and a centroid can use the same foot. -/
theorem via_value {L : Fin n → ZMod 2} {D : Site G → Prop}
    (rim : ∀ g : Face G, D (corner g) → ∀ x ∈ g.val, ∀ y ∈ g.val, L x = L y)
    (near : ∀ x y, y ∈ G.neighbors x → D (center x) → D (center y) → L x = L y)
    {x t w} (path : Via D (center x) t) (wt : Foot t w) : L x = L w := by
  have go {z} (walk : Relation.ReflTransGen (fun i j => Spoke i j ∧ D i ∧ D j) (center x) z) :
      ∀ v, Foot z v → L x = L v := by
    induction walk with
    | refl => rintro v rfl; rfl
    | tail _ last ih =>
      obtain ⟨st,hi,hj⟩ := last
      cases st with
      | @out f x hx => rintro v rfl; exact ih _ hx
      | @back f x hx => exact fun v hv => (ih _ rfl).trans (rim f hj x hx v hv)
      | @across x y adj => rintro v rfl; exact (ih _ rfl).trans (near _ _ adj hi hj)
  exact go path.2 w wt

/-- A returning dual path among sites in D separates the endpoints of its
closing edge. All other primal edges with two outside endpoints preserve
the resulting label. -/
theorem spoke_separator {b w : Fin n} (adj : w ∈ G.neighbors b) (D : Site G → Prop)
    (nb : ¬D (center b)) (nw : ¬D (center w))
    (path : Via D (corner (left G (undirected (dartOf G adj)))) (corner (right G (undirected (dartOf G adj))))) :
    ∃ R : Fin n → ZMod 2, R b ≠ R w ∧ ∀ x y, y ∈ G.neighbors x → ¬D (center x) → ¬D (center y) →
      ¬((x = b ∧ y = w) ∨ (x = w ∧ y = b)) → R x = R y := by
  let e := undirected (dartOf G adj)
  have epair : e.val.val = edge b w := edge_pair _
  have ends {x y : Fin n} {d : Edge G} (pair : d.val.val = edge x y) :
      (src G d = x ∧ dst G d = y) ∨ (src G d = y ∧ dst G d = x) := by
    unfold src dst; rw [pair]; unfold edge; split <;> simp
  have org := ends epair
  have outside {x y : Fin n} {d : Edge G} (pair : d.val.val = edge x y)
      (hx : ¬D (center x)) (hy : ¬D (center y)) (v) (inc : atVertex v d) : ¬D (center v) := by
    rcases ends pair with ⟨s,t⟩|⟨s,t⟩ <;> rcases inc with a|a
    all_goals first | (rw [←a,s]; assumption) | (rw [←a,t]; assumption)
  obtain ⟨R,jump,flat⟩ := ridge_label path (outside epair nb nw)
  refine ⟨R,?_,?_⟩
  · rcases org with ⟨s,d⟩|⟨s,d⟩ <;> rw [s,d] at jump
    · exact jump
    · exact Ne.symm jump
  · intro x y xy hx hy except
    let d := undirected (dartOf G xy)
    have pair : d.val.val = edge x y := edge_pair _
    have de : d ≠ e := by
      intro eq
      have same : edge x y = edge b w := pair.symm.trans ((congrArg (fun z : Edge G => z.val.val) eq).trans epair)
      apply except
      unfold edge at same; split at same <;> split at same <;> simp_all
    have eq := flat d de (outside pair hx hy)
    rcases ends pair with ⟨s,t⟩|⟨s,t⟩ <;> rw [s,t] at eq
    · exact eq
    · exact eq.symm

variable (P : Bipartition G) (r : Face G)

/-- The two upper corners of a two-thirds saddle are in globally distinct
strict superlevel components of the coned triangulation. -/
theorem two_thirds_split {p b w t} (h : TwoThirds P r p b w t) :
    let e := undirected (dartOf G h.across)
    ¬ Via (fun z => height P r (center w) < height P r z) (corner (left G e)) (corner (right G e)) := by
  classical
  let e := undirected (dartOf G h.across)
  let H := height P r (center w)
  let ht := height P r
  change ¬Via (fun z => H < ht z) (corner (left G e)) (corner (right G e))
  intro path
  obtain ⟨_,k,_,pk,wh⟩ := two_thirds_trace P r h
  have bh := height_of_radius P r h.fan.2.1
  simp [phase,h.fan.1] at bh
  have blow : ht (center b) < H := by change height P r (center b) < height P r (center w); omega
  have tlow : ht (corner t) < H := by dsimp [ht,H]; have := h.low; omega
  obtain ⟨R,bw,hold⟩ := spoke_separator h.across (fun z => H < ht z) (Nat.not_lt_of_ge blow.le)
    (Nat.lt_irrefl _) path
  have agree {x y} (adj : y ∈ G.neighbors x) (hx : ht (center x) ≤ H) (hy : ht (center y) ≤ H) :=
    hold x y adj (Nat.not_lt_of_ge hx) (Nat.not_lt_of_ge hy)
  apply bw
  apply via_value (D := fun z => ht z < H) (L := R) _ _ (spoke_low_connected P r blow tlow) h.opposite
  · intro g hg x xg y yg
    have gmod := height_mod P r (corner g)
    simp [phase] at gmod
    have small : height P r (corner g) ≤ 6*k := by change height P r (corner g) < height P r (center w) at hg; omega
    have vert {v} (vg : v ∈ g.val) : ht (center v) ≤ H := by
      have rr := height_le_step r (MeshStep.radius (P := P) vg)
      change height P r (center v) ≤ height P r (center w)
      cases cv : P.part v <;> simp [phase,cv] at rr <;> omega
    have excluded : ¬(b ∈ g.val ∧ w ∈ g.val) := by
      rintro ⟨bg,wg⟩
      have high := h.fan.2.2 g bg (fun e => h.outside (e ▸ wg))
      omega
    apply rim_value R g.val _ xg yg
    intro d hd
    have uv := dart_ends hd
    exact agree (dart_iff.mpr ⟨_,List.mem_toFinset.mp g.property,hd⟩) (vert uv.1) (vert uv.2) (by
      rintro (⟨a,c⟩|⟨a,c⟩)
      · exact excluded ⟨a ▸ uv.1,c ▸ uv.2⟩
      · exact excluded ⟨c ▸ uv.2,a ▸ uv.1⟩)
  · intro x y adj hx hy
    apply agree adj hx.le hy.le
    rintro (⟨_,rfl⟩|⟨rfl,_⟩)
    · exact Nat.lt_irrefl _ hy
    · exact Nat.lt_irrefl _ hx

theorem two_thirds_sides {p b w t} (h : TwoThirds P r p b w t) {i j : Face G}
    (ij : i ≠ j) (bi : b ∈ i.val) (wi : w ∈ i.val) (bj : b ∈ j.val) (wj : w ∈ j.val) :
    let e := undirected (dartOf G h.across)
    (left G e = i ∧ right G e = j) ∨ (left G e = j ∧ right G e = i) := by
  let e := undirected (dartOf G h.across)
  have pair : e.val.val = edge b w := edge_pair _
  have both {f : Face G} (mem : f ∈ sides e) : b ∈ f.val ∧ w ∈ f.val := by
    obtain ⟨u,v⟩ := side_contains mem
    unfold src at u; unfold dst at v
    rw [pair] at u v; unfold edge at u v; split at u <;> simp_all
  have occurs {f : Face G} (mem : f ∈ sides e) : f = i ∨ f = j := by
    obtain ⟨bf,wf⟩ := both mem
    rcases triangle_faces h.fan.2.1 bi bj (fun e => h.outside (e.symm ▸ wi))
      (fun e => h.outside (e.symm ▸ wj)) ij bf with k | k | k
    · exact False.elim (h.outside (k ▸ wf))
    · exact Or.inl k
    · exact Or.inr k
  obtain ⟨c,proper⟩ := face_three_color G
  have ne : left G e ≠ right G e := fun eq => proper e (congrArg c eq)
  rcases occurs (f := left G e) (by simp [sides]) with l|l <;>
    rcases occurs (f := right G e) (by simp [sides]) with k|k
  · exact False.elim (ne (l.trans k.symm))
  · exact Or.inl ⟨l,k⟩
  · exact Or.inr ⟨l,k⟩
  · exact False.elim (ne (l.trans k.symm))

/-- The two upstairs strands of a two-thirds saddle always have distinct
terminals, including when other saddles lie at the very same height. -/
theorem two_thirds_distinct {p b w t} (h : TwoThirds P r p b w t) {i j : Face G} {z y}
    (ij : i ≠ j) (bi : b ∈ i.val) (wi : w ∈ i.val) (bj : b ∈ j.val) (wj : w ∈ j.val)
    (a : Branch600.Strand P r i z) (d : Branch600.Strand P r j y) : z ≠ y := by
  rintro rfl
  let e := undirected (dartOf G h.across)
  have up {g : Face G} (bg : b ∈ g.val) (wg : w ∈ g.val) :
      height P r (center w) < height P r (corner g) := by
    have rise := h.fan.2.2 g bg (fun e => h.outside (e ▸ wg))
    obtain ⟨_,_,_,pk,wh'⟩ := two_thirds_trace P r h
    omega
  have s := two_thirds_split P r h
  change ¬Via _ (corner (left G e)) (corner (right G e)) at s
  rcases two_thirds_sides P r h ij bi wi bj wj with ⟨l,k⟩|⟨l,k⟩
  · rw [l,k] at s; exact s (shared_end_connects P r a d (up bi wi) (up bj wj))
  · rw [l,k] at s; exact s (shared_end_connects P r d a (up bj wj) (up bi wi))

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.two_thirds_split
#print axioms HeZhang.FacialMap.Sphere.Branch330.two_thirds_distinct
