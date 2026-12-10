import HeZhangSphere.DiskRim

namespace HeZhang.FacialMap.Sphere.Disk
open Seam
variable {n : ℕ} {G : Map n}

private def exitOwner (R : Fin n → Bool) (d : Gate G R) : ↥(mixedFaces G R) :=
  ⟨faceOf G d.val,mixed_iff_exit.mpr ⟨d.val.val,(faceOf_eq G).mp rfl,mem_crossings.mp d.property⟩⟩

theorem unique_exit {R : Fin n → Bool} (count : (mixedFaces G R).card = boundaryLength (G := G) R)
    {f : Face G} {d e : Fin n × Fin n} (hd : d ∈ darts f.val) (he : e ∈ darts f.val)
    (a : R d.1 = true) (b : R d.2 = false) (c : R e.1 = true) (h : R e.2 = false) : d = e := by
  classical
  have sur : Function.Surjective (exitOwner (G := G) R) := by
    intro g
    obtain ⟨⟨x,y⟩,mem,yes,no⟩ := mixed_iff_exit.mp g.property
    let d := dartOf G (dart_iff.mpr ⟨g.val.val,List.mem_toFinset.mp g.val.property,mem⟩)
    exact ⟨⟨d,mem_crossings.mpr ⟨yes,no⟩⟩,Subtype.ext ((faceOf_eq G).mpr mem)⟩
  have bij : Function.Bijective (exitOwner (G := G) R) :=
    (Fintype.bijective_iff_surjective_and_card _).2 ⟨sur,by simpa only [Fintype.card_coe] using count.symm⟩
  let D : Gate G R := ⟨⟨d,List.mem_toFinset.mpr (List.mem_flatMap.mpr
    ⟨_,List.mem_toFinset.mp f.property,hd⟩)⟩,mem_crossings.mpr ⟨a,b⟩⟩
  let E : Gate G R := ⟨⟨e,List.mem_toFinset.mpr (List.mem_flatMap.mpr
    ⟨_,List.mem_toFinset.mp f.property,he⟩)⟩,mem_crossings.mpr ⟨c,h⟩⟩
  exact congrArg (fun d : Gate G R => d.val.val) (bij.1 (Subtype.ext
    (((faceOf_eq G (d := D.val)).mpr hd).trans ((faceOf_eq G (d := E.val)).mpr he).symm)))

theorem unique_four_exit {R : Fin n → Bool} (four : boundaryLength (G := G) R = 4)
    {f : Face G} {d e : Fin n × Fin n} (hd : d ∈ darts f.val) (he : e ∈ darts f.val)
    (a : R d.1 = true) (b : R d.2 = false) (c : R e.1 = true) (h : R e.2 = false) : d = e :=
  unique_exit ((curvature_of_four R four).1.trans four.symm) hd he a b c h

private theorem endDarts {V : Type} (x : V) (xs : List V) :
    darts (x::xs) = (x::xs).zip (xs++[x]) := by
  have rot : (x::xs).rotateLeft 1 = xs++[x] := by
    cases xs with
    | nil => rfl
    | cons y ys =>
      have big : 1 < (x::y::ys).length := by simp
      simp [List.rotateLeft,not_le.mpr big,Nat.mod_eq_of_lt big]
  simp only [darts,rot]

private theorem zip_tail_mem {V : Type} {x : V} {l t : List V} {d : V × V}
    (h : d ∈ (x::l).zip (l++t)) (a : V) : d ∈ (a::x::l).zip ((x::l)++t) := by
  simpa only [List.cons_append,List.zip_cons_cons,List.mem_cons] using Or.inr h

private theorem tail_stays {V : Type} (R : V → Bool) (x : V) (l t : List V)
    (yes : R x = true)
    (closed : ∀ d ∈ (x::l).zip (l++t), R d.1 = true → R d.2 = false → False) :
    ∀ v ∈ x::l, R v = true := by
  induction l generalizing x with
  | nil => simpa
  | cons y ys ih =>
    intro v mem
    rcases List.mem_cons.mp mem with rfl|hm
    · exact yes
    · have ry : R y = true := by
        cases b : R y
        · exact False.elim (closed (x,y) (by simp [List.zip]) yes b)
        · rfl
      exact ih y ry (fun d h => closed d (zip_tail_mem h x)) v hm

private theorem split_after_exit {V : Type} (R : V → Bool) (x y : V) (ls : List V)
    (out : R y = false)
    (closed : ∀ d ∈ (y::ls).zip (ls++[x]), R d.1 = true → R d.2 = false → False) :
    ∃ os is, y::ls = os ++ is ∧ (∀ v ∈ os, R v = false) ∧ (∀ v ∈ is, R v = true) := by
  induction ls generalizing y with
  | nil => exact ⟨[y],[],rfl,by simpa using out,by simp⟩
  | cons z zs ih =>
    cases h : R z with
    | false =>
      obtain ⟨a,b,eq,lo,hi⟩ := ih z h (fun d hd => closed d (zip_tail_mem hd y))
      exact ⟨y::a,b,by simp [eq],fun v hv => (List.mem_cons.mp hv).elim
        (fun ev => ev ▸ out) (lo v),hi⟩
    | true => exact ⟨[y],z::zs,rfl,by simpa using out,
        tail_stays R z zs [x] h (fun d hd => closed d (zip_tail_mem hd y))⟩

/-- Rotate an actual boundary so the first edge leaves the shore. The rest
contains a single interval outside followed by a single interval inside. -/
theorem arcs_of_exit {R : Fin n → Bool}
    (count : (mixedFaces G R).card = boundaryLength (G := G) R)
    {f : Face G} {x y : Fin n} (d : (x,y) ∈ darts f.val)
    (rx : R x = true) (ry : R y = false) :
    ∃ os is : List (Fin n), ((x::y::os) ++ is).Perm f.val ∧
      (darts ((x::y::os) ++ is)).Perm (darts f.val) ∧
      (∀ v ∈ os, R v = false) ∧ (∀ v ∈ is, R v = true) := by
  have length := (G.facial _ (List.mem_toFinset.mp f.property)).2
  obtain ⟨t,verts,edges⟩ := start_at_dart (by omega) d
  have nodup := verts.nodup_iff.mpr (G.facial _ (List.mem_toFinset.mp f.property)).1
  have notin : x ∉ y::t := (List.nodup_cons.mp nodup).1
  have no {u : Fin n × Fin n} (hu : u ∈ (y::t).zip (t++[x])) : u.1 ≠ x :=
    fun eq => notin (eq ▸ (show u.1 ∈ y::t from by
      have one {a b : List (Fin n)} {p : Fin n × Fin n} (h : p ∈ a.zip b) : p.1 ∈ a := by
        induction a generalizing b with
        | nil => simp at h
        | cons a rest ih =>
          cases b with
          | nil => simp at h
          | cons b bs =>
            rcases List.mem_cons.mp h with rfl|w
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (ih w)
      exact one hu))
  have closed (e : Fin n × Fin n) (mem : e ∈ (y::t).zip (t++[x]))
      (a : R e.1 = true) (b : R e.2 = false) : False := by
    have h : e ∈ darts (x::y::t) := by rw [endDarts]; exact zip_tail_mem mem x
    exact no mem (congrArg Prod.fst (unique_exit count (edges.mem_iff.mp h) d a b rx ry))
  obtain ⟨os,is,eq,lo,hi⟩ := split_after_exit R x y t ry closed
  cases os with
  | nil =>
    have := hi y (by simp only [List.nil_append] at eq; rw [←eq]; simp)
    simp [ry] at this
  | cons v os =>
    obtain ⟨_,tail⟩ := List.cons.inj eq
    change t = os ++ is at tail
    exact ⟨os,is,by rw [show (x::y::os) ++ is = x::y::t by simp [tail]]; exact verts,
      by rw [show (x::y::os) ++ is = x::y::t by simp [tail]]; exact edges,
      fun v hv => lo _ (List.mem_cons_of_mem _ hv),hi⟩

end HeZhang.FacialMap.Sphere.Disk
#print axioms HeZhang.FacialMap.Sphere.Disk.unique_four_exit
#print axioms HeZhang.FacialMap.Sphere.Disk.arcs_of_exit
