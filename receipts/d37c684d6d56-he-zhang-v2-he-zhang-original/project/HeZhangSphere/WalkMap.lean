import HeZhangSphere.Boundary

namespace HeZhang.FacialMap.Sphere

/-- A cubic oriented spherical map given by facial walks. A turn from
each incoming dart to a distinct outgoing dart is available in its
face. Neither simplicity of the facial walks nor distinct ownership of
reverse darts is assumed. -/
structure WalkMap (n : ℕ) where
  neighbors : Fin n → List (Fin n)
  simple : ∀ v, (neighbors v).Nodup ∧ v ∉ neighbors v
  symmetric : ∀ u v, v ∈ neighbors u → u ∈ neighbors v
  cubic : ∀ v, (neighbors v).length = 3
  order : 4 ≤ n
  connected : ∀ (s : List (Fin n)), s.length ≤ 2 → ∀ u v, u ∉ s → v ∉ s →
    Reach (fun x y => y ∈ neighbors x) s u v
  faces : List (List (Fin n))
  facialLength : ∀ f ∈ faces, f.length = 4 ∨ f.length = 6
  embedding : (faces.flatMap darts).Perm
    ((List.finRange n).flatMap fun v => (neighbors v).map (v, ·))
  sphere : 2*n + 2*faces.length = (faces.flatMap darts).length + 4
  turn : ∀ x y, y ∈ neighbors x →
    ∃ z ∈ neighbors x, z ≠ y ∧ ∃ f ∈ faces, (y,x) ∈ darts f ∧ (x,z) ∈ darts f

namespace WalkMap
open Matrix
open scoped Matrix
variable {n : ℕ} (W : WalkMap n)

theorem darts_nodup : (W.faces.flatMap darts).Nodup := by
  apply W.embedding.symm.nodup
  apply List.pairwise_flatMap.mpr
  constructor
  · intro x _
    apply List.pairwise_map.mpr
    exact (W.simple x).1.imp (fun h e => h (congrArg Prod.snd e))
  · apply (finRange_nodup n).imp
    intro x y xy a ha b hb eq
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hb
    exact xy (congrArg Prod.fst eq)

theorem face_darts_nodup {f : List (Fin n)} (hf : f ∈ W.faces) : (darts f).Nodup :=
  (List.pairwise_flatMap.mp (W.darts_nodup)).1 _ hf

theorem faces_nodup : W.faces.Nodup := by
  have sep := (List.pairwise_flatMap.mp W.darts_nodup).2
  apply sep.imp_of_mem
  intro f g hf _ disjoint eq
  subst g
  have len := W.facialLength f hf
  obtain ⟨d,hd⟩ := List.exists_mem_of_length_pos
    (show 0 < (darts f).length by rw [darts_length]; omega)
  exact disjoint d hd d hd rfl

theorem mem_dart_iff {x y : Fin n} : (x,y) ∈ W.faces.flatMap darts ↔ y ∈ W.neighbors x := by
  rw [W.embedding.mem_iff]
  simp

abbrev Dart := ↥(W.faces.flatMap darts).toFinset
abbrev Edge := {d : W.Dart // d.val.1 < d.val.2}
abbrev Face := ↥(W.faces.toFinset)

instance : Fintype W.Edge := inferInstanceAs (Fintype {d : W.Dart // d.val.1 < d.val.2})

def dartOf {x y : Fin n} (h : y ∈ W.neighbors x) : W.Dart :=
  ⟨(x,y),List.mem_toFinset.mpr (W.mem_dart_iff.mpr h)⟩

theorem adjacent (d : W.Dart) : d.val.2 ∈ W.neighbors d.val.1 :=
  W.mem_dart_iff.mp (List.mem_toFinset.mp d.property)

def reverse (d : W.Dart) : W.Dart := W.dartOf (W.symmetric _ _ (W.adjacent d))

@[simp] theorem reverse_reverse (d : W.Dart) : W.reverse (W.reverse d) = d := rfl

theorem unequal (d : W.Dart) : d.val.1 ≠ d.val.2 :=
  fun eq => (W.simple _).2 (eq ▸ W.adjacent d)

def orientations : W.Edge ⊕ W.Edge ≃ W.Dart where
  toFun := Sum.elim Subtype.val (fun e => W.reverse e.val)
  invFun d := if h : d.val.1 < d.val.2 then .inl ⟨d,h⟩ else
    .inr ⟨W.reverse d,lt_of_le_of_ne (le_of_not_gt h) (W.unequal d).symm⟩
  left_inv e := by
    cases e with
    | inl e => simp [e.property]
    | inr e =>
      have h : ¬ (W.reverse e.val).val.1 < (W.reverse e.val).val.2 := not_lt_of_gt e.property
      simp [h]
  right_inv d := by dsimp; split <;> rfl

private theorem one_owner {fs : List (List (Fin n))} (nd : (fs.flatMap darts).Nodup)
    {f g} (hf : f ∈ fs) (hg : g ∈ fs) {d} (df : d ∈ darts f) (dg : d ∈ darts g) : f = g := by
  induction fs with
  | nil => simp at hf
  | cons t ts ih =>
    change (darts t ++ ts.flatMap darts).Nodup at nd
    obtain ⟨_,tail,sep⟩ := List.pairwise_append.mp nd
    rcases List.mem_cons.mp hf with rfl|ht <;> rcases List.mem_cons.mp hg with rfl|gt
    · rfl
    · exact False.elim (sep _ df _ (List.mem_flatMap.mpr ⟨_,gt,dg⟩) rfl)
    · exact False.elim (sep _ dg _ (List.mem_flatMap.mpr ⟨_,ht,df⟩) rfl)
    · exact ih tail ht gt

private theorem some_owner (d : W.Dart) : ∃ f : W.Face, d.val ∈ darts f.val := by
  obtain ⟨f,hf,hd⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp d.property)
  exact ⟨⟨f,List.mem_toFinset.mpr hf⟩,hd⟩

noncomputable def faceOf (d : W.Dart) : W.Face := (W.some_owner d).choose

theorem faceOf_eq {d : W.Dart} {f : W.Face} : W.faceOf d = f ↔ d.val ∈ darts f.val := by
  have dm : d.val ∈ darts (W.faceOf d).val := (W.some_owner d).choose_spec
  constructor
  · intro eq; rwa [←eq]
  · intro h
    exact Subtype.ext (one_owner W.darts_nodup (List.mem_toFinset.mp (W.faceOf d).property)
      (List.mem_toFinset.mp f.property) dm h)

def src (e : W.Edge) : Fin n := e.val.val.1
def dst (e : W.Edge) : Fin n := e.val.val.2
noncomputable def left (e : W.Edge) := W.faceOf e.val
noncomputable def right (e : W.Edge) := W.faceOf (W.reverse e.val)

theorem card_euler : n + Fintype.card W.Face = Fintype.card W.Edge + 2 := by
  have hf : Fintype.card W.Face = W.faces.length := by
    exact (Fintype.card_coe _).trans (List.toFinset_card_of_nodup W.faces_nodup)
  have hd : Fintype.card W.Dart = (W.faces.flatMap darts).length := by
    exact (Fintype.card_coe _).trans (List.toFinset_card_of_nodup W.darts_nodup)
  have he := Fintype.card_congr W.orientations
  rw [Fintype.card_sum] at he
  have := W.sphere
  omega

theorem respect_reverse {α : Type} (p : W.Dart → α)
    (he : ∀ e : W.Edge, p e.val = p (W.reverse e.val)) (d : W.Dart) :
    p d = p (W.reverse d) := by
  obtain ⟨e,rfl⟩ := W.orientations.surjective d
  cases e with
  | inl e => exact he e
  | inr e => exact (he e).symm

theorem primal_connected {α : Type} (p : Fin n → α)
    (he : ∀ e : W.Edge, p (W.src e) = p (W.dst e)) (x y : Fin n) : p x = p y := by
  have path := W.connected [] (by simp) x y (by simp) (by simp)
  induction path with
  | start => rfl
  | step _ adj _ ih =>
    exact ih.trans (W.respect_reverse (fun d => p d.val.1) he (W.dartOf adj))

private theorem star_label {α : Type} (x : Fin n) (p : Fin n → α)
    (step : ∀ y ∈ W.neighbors x, ∃ z ∈ W.neighbors x, z ≠ y ∧ p y = p z) :
    ∀ y ∈ W.neighbors x, ∀ z ∈ W.neighbors x, p y = p z := by
  have len := W.cubic x
  obtain ⟨a,b,c,shape⟩ := List.length_eq_three.mp len
  have ab := step a (by simp [shape])
  have bb := step b (by simp [shape])
  have cb := step c (by simp [shape])
  simp only [shape,List.mem_cons,List.not_mem_nil,or_false] at ab bb cb
  have ab' : p a = p b := by
    rcases ab with ⟨_,rfl|rfl|rfl,no,eq⟩
    · exact False.elim (no rfl)
    · exact eq
    · rcases bb with ⟨_,rfl|rfl|rfl,no,be⟩
      · exact be.symm
      · exact False.elim (no rfl)
      · exact eq.trans be.symm
  have ac' : p a = p c := by
    rcases cb with ⟨_,rfl|rfl|rfl,no,eq⟩
    · exact eq.symm
    · exact ab'.trans eq.symm
    · exact False.elim (no rfl)
  have eval (y : Fin n) (hy : y ∈ W.neighbors x) : p y = p a := by
    rcases (show y = a ∨ y = b ∨ y = c by simpa [shape] using hy) with rfl|rfl|rfl
    · rfl
    · exact ab'.symm
    · exact ac'.symm
  intro y hy z hz
  exact (eval y hy).trans (eval z hz).symm

/-- The local turns of a cubic walk presentation already give dual
connectivity, even before distinguishing the two sides of individual
edges. -/
theorem dual_connected {α : Type} (p : W.Face → α)
    (he : ∀ e : W.Edge, p (W.left e) = p (W.right e)) (f g : W.Face) : p f = p g := by
  classical
  have neigh (x : Fin n) : ∃ y, y ∈ W.neighbors x :=
    List.exists_mem_of_length_pos (by rw [W.cubic]; decide)
  let tag (x y : Fin n) : α := if a : y ∈ W.neighbors x then p (W.faceOf (W.dartOf a)) else p f
  have tagged {x y} (a : y ∈ W.neighbors x) : tag x y = p (W.faceOf (W.dartOf a)) := dif_pos a
  have flip {x y} (a : y ∈ W.neighbors x) : tag x y = tag y x := by
    rw [tagged a,tagged (W.symmetric _ _ a)]
    exact W.respect_reverse (p ∘ W.faceOf) he (W.dartOf a)
  have step (x y) (a : y ∈ W.neighbors x) : ∃ z ∈ W.neighbors x, z ≠ y ∧ tag x y = tag x z := by
    obtain ⟨z,zx,ne,l,lf,down,up⟩ := W.turn x y a
    let q : W.Face := ⟨l,List.mem_toFinset.mpr lf⟩
    have owned₁ : W.faceOf (W.dartOf (W.symmetric _ _ a)) = q := W.faceOf_eq.mpr down
    have owned₂ : W.faceOf (W.dartOf zx) = q := W.faceOf_eq.mpr up
    exact ⟨z,zx,ne,by rw [flip a,tagged (W.symmetric _ _ a),tagged zx,owned₁,owned₂]⟩
  let eval (x : Fin n) : α := tag x (neigh x).choose
  have eqTag (x y) (a : y ∈ W.neighbors x) : eval x = tag x y :=
    W.star_label x (tag x) (step x) _ (neigh x).choose_spec y a
  have same : ∀ x y : Fin n, eval x = eval y := W.primal_connected eval (fun e => by
    have a := W.adjacent e.val
    exact (eqTag _ _ a).trans ((flip a).trans (eqTag _ _ (W.symmetric _ _ a)).symm))
  have represents (q : W.Face) : ∃ x, p q = eval x := by
    have len := W.facialLength _ (List.mem_toFinset.mp q.property)
    obtain ⟨⟨x,y⟩,d⟩ := List.exists_mem_of_length_pos
      (show 0 < (darts q.val).length by rw [darts_length]; omega)
    have a := W.mem_dart_iff.mp (List.mem_flatMap.mpr ⟨q.val,List.mem_toFinset.mp q.property,d⟩)
    have owns : W.faceOf (W.dartOf a) = q := W.faceOf_eq.mpr d
    exact ⟨x,by rw [eqTag _ _ a,tagged a,owns]⟩
  obtain ⟨x,fx⟩ := represents f
  obtain ⟨y,gy⟩ := represents g
  exact fx.trans ((same x y).trans gy.symm)

end WalkMap
end HeZhang.FacialMap.Sphere
#print axioms HeZhang.FacialMap.Sphere.WalkMap.dual_connected
