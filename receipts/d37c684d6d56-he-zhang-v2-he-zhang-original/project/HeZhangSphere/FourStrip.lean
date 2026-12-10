import HeZhangSphere.FourProfile

namespace HeZhang.FacialMap.Sphere.Disk
open Seam
variable {n : Nat} {G : Map n}

/-- The inside path of four vertices and the outside edge of a broad
hexagonal rim face. The first and last inside vertices are its ports. -/
structure BroadStrip (R : Fin n → Bool) (f : Face G) where
  x : Fin n
  y : Fin n
  z : Fin n
  w : Fin n
  a : Fin n
  b : Fin n
  ring : [x,a,b,w,z,y].Perm f.val
  darts_ring : (darts [x,a,b,w,z,y]).Perm (darts f.val)
  xin : R x = true
  yin : R y = true
  zin : R z = true
  win : R w = true
  aout : R a = false
  bout : R b = false

theorem sectors_of_arcs {R : Fin n → Bool} {f : Face G} {x y : Fin n} {os is : List (Fin n)}
    (verts : ((x::y::os) ++ is).Perm f.val) (rx : R x = true) (ry : R y = false)
    (lo : ∀ v ∈ os, R v = false) (hi : ∀ v ∈ is, R v = true) :
    sectors R f = 1 + is.length := by
  have p := verts.filter (fun v => R v)
  rw [List.filter_append,List.filter_cons,List.filter_cons,rx,ry] at p
  simp only [Bool.false_eq_true,ite_true,ite_false] at p
  have loFilter : os.filter (fun v => R v) = [] := List.filter_eq_nil_iff.mpr (fun v hv => by simp [lo v hv])
  rw [loFilter,List.filter_eq_self.mpr hi] at p
  have len := p.length_eq
  have nd := ((G.facial _ (List.mem_toFinset.mp f.property)).1).filter (fun v => R v)
  have same : (f.val.filter (fun v => R v)).toFinset = f.val.toFinset.filter (fun v => R v) := by
    ext v; simp
  rw [←List.toFinset_card_of_nodup nd,same] at len
  unfold sectors
  simp at len
  omega

theorem broad_strip {R : Fin n → Bool} {f : Face G}
    (four : boundaryLength (G := G) R = 4) (mix : f ∈ mixedFaces G R)
    (hex : f.val.length = 6) (broad : sectors R f = 4) : Nonempty (BroadStrip R f) := by
  obtain ⟨⟨x,a⟩,d,rx,ra⟩ := mixed_iff_exit.mp mix
  obtain ⟨os,is,verts,ds,lo,hi⟩ := arcs_of_exit ((curvature_of_four R four).1.trans four.symm) d rx ra
  have len := verts.length_eq
  have islen := sectors_of_arcs verts rx ra lo hi
  rw [broad] at islen
  have loLen : os.length = 1 := by simp at len; omega
  have hiLen : is.length = 3 := by omega
  obtain ⟨b,ob⟩ := List.length_eq_one_iff.mp loLen
  subst os
  rcases is with _|⟨w,t⟩
  · simp at hiLen
  rcases t with _|⟨z,t⟩
  · simp at hiLen
  rcases t with _|⟨y,t⟩
  · simp at hiLen
  have nil : t = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hiLen; omega)
  subst t
  exact ⟨⟨x,y,z,w,a,b,verts,ds,rx,hi _ (by simp),hi _ (by simp),hi _ (by simp),ra,lo _ (by simp)⟩⟩

namespace BroadStrip

variable {R : Fin n → Bool} {f : Face G} (S : BroadStrip R f)

theorem inside_iff {v : Fin n} : v ∈ f.val ∧ R v = true ↔ v ∈ [S.x,S.y,S.z,S.w] := by
  rw [← S.ring.mem_iff]
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro ⟨h,rv⟩
    rcases h with e|e|e|e|e|e <;> simp_all [S.aout,S.bout]
  · intro h
    rcases h with e|e|e|e <;> simp_all [S.xin,S.yin,S.zin,S.win]

theorem path : Touch f.val S.x S.y ∧ Touch f.val S.y S.z ∧ Touch f.val S.z S.w := by
  exact ⟨Or.inr (S.darts_ring.mem_iff.mp (by simp [darts,List.rotateLeft])),
    Or.inr (S.darts_ring.mem_iff.mp (by simp [darts,List.rotateLeft])),Or.inr (S.darts_ring.mem_iff.mp (by simp [darts,List.rotateLeft]))⟩

theorem gates : Touch f.val S.x S.a ∧ Touch f.val S.w S.b := by
  exact ⟨Or.inl (S.darts_ring.mem_iff.mp (by simp [darts,List.rotateLeft])),Or.inr (S.darts_ring.mem_iff.mp (by simp [darts,List.rotateLeft]))⟩

theorem distinct : [S.x,S.a,S.b,S.w,S.z,S.y].Nodup :=
  S.ring.nodup_iff.mpr (G.facial _ (List.mem_toFinset.mp f.property)).1

end BroadStrip
end HeZhang.FacialMap.Sphere.Disk

#print axioms HeZhang.FacialMap.Sphere.Disk.broad_strip
