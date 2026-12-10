import HeZhangSphere.CornerLink

namespace HeZhang.FacialMap.Sphere.Seam
variable {n : Nat} {G : Map n} {R : Fin n → Bool}

abbrev Gate (G : Map n) (R : Fin n → Bool) := ↥(crossings (G := G) R)

def x (d : Gate G R) := d.val.val.1
def y (d : Gate G R) := d.val.val.2
def f (d : Gate G R) := faceOf G d.val

theorem x_in (d : Gate G R) : R (x d) = true := (mem_crossings.mp d.property).1
theorem y_out (d : Gate G R) : R (y d) = false := (mem_crossings.mp d.property).2

def ring (d next : Gate G R) (inner : Fin n) : Option (Fin n) → List (Fin n)
  | some outer => [x d,y d,outer,y next,x next,inner]
  | none => [x d,y d,x next,inner]

structure Strip (d : Gate G R) where
  next : Gate G R
  inner : Fin n
  outer : Option (Fin n)
  rim : (ring d next inner outer).Perm (f d).val
  pairs : (darts (ring d next inner outer)).Perm (darts (f d).val)
  inside : R inner = true
  outside : ∀ v, outer = some v → R v = false
  commonTip : outer = none → y next = y d

noncomputable def strip (P : Bipartition G) (three : boundaryLength (G := G) R = 3)
    (big : largeShore R) (other : largeShore (fun x => !R x)) (d : Gate G R) : Strip d := by
  apply Classical.choice
  obtain ⟨a,b,c,z,perm,dp,oa,ob,ic,iz⟩ := crossing_hexagon P R three big other
    (f := f d) ((faceOf_eq G (d := d.val)).mp rfl) (x_in d) (y_out d)
  have face := List.mem_toFinset.mp (f d).property
  have cb : b ∈ G.neighbors c := G.symmetric _ _ (dart_iff.mpr ⟨_,face,
    dp.mem_iff.mp (by simp [darts,List.rotateLeft,List.zip])⟩)
  let nxt : Gate G R := ⟨dartOf G cb,mem_crossings.mpr ⟨ic,ob⟩⟩
  exact ⟨⟨nxt,z,some a,perm,dp,iz,by intro v h; cases h; exact oa,by simp⟩⟩

theorem x_injective (P : Bipartition G) (three : boundaryLength (G := G) R = 3)
    (big : largeShore R) : Function.Injective (x (G := G) (R := R)) := by
  intro d e eq
  have adj : y e ∈ G.neighbors (x d) := eq ▸ adjacent G e.val
  have ey := crossing_neighbor_unique P R three big (adjacent G d.val) adj (x_in d) (y_out d) (y_out e)
  exact Subtype.ext (Subtype.ext (Prod.ext eq ey))

namespace Strip
variable {d : Gate G R} (t : Strip d)

theorem moved : t.next ≠ d := by
  intro eq
  have nd := t.rim.nodup_iff.mpr (G.facial _ (List.mem_toFinset.mp (f d).property)).1
  cases out : t.outer <;> simp [ring,out,eq] at nd

include t in
theorem sole_exit (e : Gate G R) (he : e.val.val ∈ darts (f d).val) : e = d := by
  let cross (u : Fin n × Fin n) := R u.1 && !R u.2
  have q := t.pairs.filter cross
  have h : e.val.val ∈ (darts (f d).val).filter cross := List.mem_filter.mpr
    ⟨he,by change (R (x e) && !R (y e)) = true; simp [x_in,y_out]⟩
  have j := q.mem_iff.mpr h
  have eq : (darts (ring d t.next t.inner t.outer)).filter cross = [(x d,y d)] := by
    cases out : t.outer with
    | none => simp [ring,darts,List.rotateLeft,List.zip,cross,x_in,y_out,t.inside]
    | some v => simp [ring,darts,List.rotateLeft,List.zip,cross,x_in,y_out,t.inside,t.outside v out]
  rw [eq,List.mem_singleton] at j
  exact Subtype.ext (Subtype.ext j)

theorem back : (y t.next,x t.next) ∈ darts (f d).val := by
  apply t.pairs.mem_iff.mp
  cases out : t.outer with
  | none => simp [ring,darts,List.rotateLeft,List.zip,t.commonTip out]
  | some v => simp [ring,darts,List.rotateLeft,List.zip]

private theorem inSide : (x t.next,t.inner) ∈ darts (f d).val ∧ (t.inner,x d) ∈ darts (f d).val := by
  constructor <;> apply t.pairs.mem_iff.mp <;> cases out : t.outer <;> simp [ring,darts,List.rotateLeft,List.zip]

theorem adjacent_inner : t.inner ∈ G.neighbors (x d) ∧ t.inner ∈ G.neighbors (x t.next) := by
  have fm := List.mem_toFinset.mp (f d).property
  exact ⟨G.symmetric _ _ (dart_iff.mpr ⟨_,fm,t.inSide.2⟩),dart_iff.mpr ⟨_,fm,t.inSide.1⟩⟩

theorem bounds_at {e : Gate G R} (on : e = d ∨ e = t.next) :
    Touch (f d).val (x e) (y e) ∧ Touch (f d).val (x e) t.inner := by
  rcases on with rfl|rfl
  · exact ⟨Or.inl ((faceOf_eq G (d := e.val)).mp rfl),Or.inr t.inSide.2⟩
  · exact ⟨Or.inr t.back,Or.inl t.inSide.1⟩
end Strip

/-- The three crossing hexagons have three distinct intermediate vertices
on each side. Two would otherwise use the same angle at a common port. -/
theorem strip_inner_injective (three : boundaryLength (G := G) R = 3) (t : ∀ d : Gate G R, Strip d) :
    Function.Injective (fun d => (t d).inner) := by
  classical
  intro a b eq
  change (t a).inner = (t b).inner at eq
  let A : Finset (Gate G R) := {a,(t a).next}
  let B : Finset (Gate G R) := {b,(t b).next}
  have card : Fintype.card (Gate G R) = 3 := (Fintype.card_coe _).trans three
  have common : ∃ d, d ∈ A ∧ d ∈ B := by
    by_contra! empty
    have dis := Finset.disjoint_left.mpr empty
    have h := Finset.card_le_univ (A ∪ B)
    rw [Finset.card_union_of_disjoint dis,card] at h
    simp [A,B,Ne.symm (t a).moved,Ne.symm (t b).moved] at h
  obtain ⟨d,da,db⟩ := common
  obtain ⟨s,u⟩ := (t a).bounds_at (by simpa [A] using da)
  obtain ⟨s',u'⟩ := (t b).bounds_at (by simpa [B] using db)
  have ne : y d ≠ (t a).inner := by
    intro same
    have c := y_out d
    rw [same,(t a).inside] at c; contradiction
  have fg : f a = f b := shared_angle_unique ne s u s' (eq ▸ u')
  exact (t b).sole_exit a (fg ▸ (faceOf_eq G (d := a.val)).mp rfl)

end HeZhang.FacialMap.Sphere.Seam
#print axioms HeZhang.FacialMap.Sphere.Seam.strip_inner_injective
