import Words
set_option autoImplicit false
namespace MW

/-- Valley coordinates in the plane (steps up so far, steps down so far).
    The origin is a virtual predecessor, the final endpoint is omitted. -/
def valleys (x y : Nat) : Path → List (Nat × Nat)
 | [] => []
 | (a,b)::p => if p=[] then [] else
     (x+a+1,y+b+1)::valleys (x+a+1) (y+b+1) p

def consecutive (x y : Nat) : List (Nat × Nat) → Nat
 | [] => 0
 | (u,v)::s => (if u=x+1 ∧ v=y+1 then 1 else 0)+consecutive u v s

theorem coordinates (p : Path) (x y : Nat) :
    (valleys x y p).length = val p ∧ consecutive x y (valleys x y p)=suc p := by
  induction p generalizing x y with
  | nil => simp [valleys,val,suc,consecutive]
  | cons z p ih =>
    obtain ⟨a,b⟩ := z
    by_cases h : p=[]
    · subst p; simp [valleys,val,suc,consecutive]
    obtain ⟨l,c⟩ := ih (x+a+1) (y+b+1)
    rw [valleys,if_neg h,List.length_cons,l,consecutive,c,suc]
    have := List.length_pos_iff.mpr h
    simp [val,h]
    omega

def WFace (R : Test) (n i j : Nat) (w : Word) :=
  DyckWord n w ∧ ∃ p, word p=w ∧ R (jumps p) ∧ mu p=i ∧ (valleys 0 0 p).length=j

def WFacet (R : Test) (n i k : Nat) (w : Word) :=
  DyckWord n w ∧ avoids w ∧ ∃ p, word p=w ∧ R (jumps p) ∧
    (valleys 0 0 p).length=i ∧ consecutive 0 0 (valleys 0 0 p)=i-k

theorem word_faces (R : Test) (n i j : Nat) : Counts (WFace R n i j) (F R n i j) := by
  apply ((face_count R n i j).image word (fun _ _ _ _ => unique_word)).congr
  intro w
  constructor
  · rintro ⟨p,⟨d,r,u,v⟩,rfl⟩
    exact ⟨(dyck_iff _ _).mpr d,p,rfl,r,u,(coordinates p 0 0).1.trans v⟩
  · rintro ⟨d,p,rfl,r,u,v⟩
    exact ⟨p,⟨(dyck_iff _ _).mp d,r,u,(coordinates p 0 0).1.symm.trans v⟩,rfl⟩

theorem word_facets (R : Test) (n i k : Nat) : Counts (WFacet R n i k) (H R n i k) := by
  apply ((facet_count R n i k).image word (fun _ _ _ _ => unique_word)).congr
  intro w
  constructor
  · rintro ⟨p,⟨d,r,t,v,s⟩,rfl⟩
    exact ⟨(dyck_iff _ _).mpr d,(avoids_iff p).mpr ((maximal_iff p 0).mp t),
      p,rfl,r,(coordinates p 0 0).1.trans v,(coordinates p 0 0).2.trans s⟩
  · rintro ⟨d,a,p,rfl,r,v,s⟩
    exact ⟨p,⟨(dyck_iff _ _).mp d,r,(maximal_iff p 0).mpr ((avoids_iff p).mp a),
      (coordinates p 0 0).1.symm.trans v,(coordinates p 0 0).2.symm.trans s⟩,rfl⟩

theorem profiled (R : Test) (n i j : Nat) (l : j ≤ i) :
    (H R n i j:Int) = ((List.range (j+1)).map fun k =>
      (-1:Int)^(j-k) * bin (i-k) (j-k) * F R n i k).sum ∧
    F R n i j = ((List.range (j+1)).map fun k => bin (i-k) (i-j) * H R n i k).sum := by
  refine ⟨negative R n i j l,?_⟩
  simpa only [Nat.mul_comm] using positive R n i j l

def allPaths : Test := fun _ => True
noncomputable abbrev f (n i j : Nat) := F allPaths n i j
noncomputable abbrev h (n i j : Nat) := H allPaths n i j

/-- Both identities together with cardinality certificates on U/D words. -/
theorem corollary (n i j : Nat) (l : j ≤ i) :
    (∀ k, k ≤ i → Counts (WFace allPaths n i k) (f n i k)) ∧
    (∀ k, k ≤ i → Counts (WFacet allPaths n i k) (h n i k)) ∧
    (h n i j:Int) = ((List.range (j+1)).map fun k =>
      (-1:Int)^(j-k) * bin (i-k) (j-k) * f n i k).sum ∧
    f n i j = ((List.range (j+1)).map fun k => bin (i-k) (i-j) * h n i k).sum :=
  ⟨fun k _ => word_faces allPaths n i k,fun k _ => word_facets allPaths n i k,profiled allPaths n i j l⟩
end MW

#print axioms MW.corollary
#print axioms MW.profiled
#print axioms MW.word_faces
#print axioms MW.word_facets
#print axioms MW.bijection
#print axioms MW.forward
#print axioms MW.backward
#print axioms MW.Match.profile
#print axioms MW.Match.stats
#print axioms MW.encode
#print axioms MW.unique_word
#print axioms MW.avoids_iff
#print axioms MW.maximal_iff
#print axioms MW.partition
#print axioms MW.masks
#print axioms MW.inverse
