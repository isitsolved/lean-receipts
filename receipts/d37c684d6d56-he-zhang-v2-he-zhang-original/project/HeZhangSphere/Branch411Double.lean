import HeZhangSphere.Branch411Terminal
import HeZhangSphere.Branch411Index
import HeZhangSphere.Branch600Pairing
import HeZhangSphere.Branch222Vacancies
import HeZhangSphere.Branch330EndBands
import HeZhangSphere.DualSimple

namespace HeZhang.FacialMap.Sphere.Branch411
open Site Fold Branch600
variable {n : ℕ} {G : Map n} {A B C : List (List (Fin n))}
variable (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
variable (qa : squares A = 4) (qb : squares B = 1) (qc : squares C = 1)
variable (P : Bipartition G) (r : Face G) (ra : r.val ∈ A) (sq : r.val.length = 4)
include part ac bc cc qa qb qc ra sq

/-- After the downward transfer at the unique integer saddle, the actual face loads
are exactly one everywhere except for the unique remaining peak. -/
theorem single_profile {t k f p} (double : 2 ≤ arity P r t)
    (unique : ∀ u, 2 ≤ arity P r u → u = t)
    (rep : Repaired P r k t f) (pa : p.val ∈ A) (pr : p ≠ r) (pz : arity P r p = 0)
    (g : Face G) : occupancyQ P f g = if g = p then 0 else 1 := by
  classical
  have nd := (List.pairwise_append.mp (List.pairwise_append.mp (part.nodup_iff.mpr (faces_nodup G))).1).1
  have rz : arity P r r = 0 := by simp [arity,lows,below,root_height]
  have uniq {u : Face G} (h : 2 ≤ arity P r u) := unique u h
  have memA (u) (h : u ∈ A) := part.mem_iff.mp (show u ∈ A ++ B ++ C by simp [h])
  have filter {X : List (List (Fin n))} {g : Face G} (gx : g.val ∈ X) {a : ℕ} (ag : arity P r g = a) :
      g.val ∈ X.filter (fun f => faceArity P r f == a) := by
    simp [gx,faceArity,List.mem_toFinset.mp g.property,ag]
  have one : slots P r 2 A ≤ 1 := by
    let T := A.filter (fun f => faceArity P r f == 2)
    have sub (u) (hu : u ∈ T) : u ∈ [t.val] := by
      obtain ⟨a,b⟩ := List.mem_filter.mp hu
      let v : Face G := ⟨u,List.mem_toFinset.mpr (memA _ a)⟩
      have h : arity P r v = 2 := by simpa [faceArity,memA _ a,v] using b
      simpa using congrArg Subtype.val (uniq h.ge)
    simpa [slots,List.countP_eq_length_filter,T] using packing_length T [t.val] (nd.filter _) sub
  have jq := joint_peak_quota P r part ac bc cc qa qb qc ra sq
  have sp : 0 < (saddles P r).card := Finset.card_pos.mpr
    ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,double⟩⟩
  have ⟨aslot,bcslot,_⟩ := zero_slot_quota P r part ac bc cc qa qb qc ra sq
  have zero_of {X} (slotsZero : slots P r 0 X = 0) {u : Face G} (ux : u.val ∈ X) (zu : arity P r u = 0) : False := by
    have hit := filter ux zu
    have small : (X.filter (fun f => faceArity P r f == 0)).length = 0 := by
      simpa [slots,List.countP_eq_length_filter] using slotsZero
    simp [List.length_eq_zero_iff.mp small] at hit
  have outside (nr : g ≠ r) (np : g ≠ p) : arity P r g ≠ 0 := by
    intro gg
    by_cases ga : g.val ∈ A
    · let T := A.filter (fun f => faceArity P r f == 0)
      have list : [r.val,p.val,g.val].Nodup := by
        simp only [List.nodup_cons,List.mem_cons,List.mem_singleton,List.not_mem_nil,not_false_eq_true,
          List.nodup_nil,and_true,not_or]
        exact ⟨⟨fun h => pr (Subtype.ext h.symm),fun h => nr (Subtype.ext h.symm)⟩,fun h => np (Subtype.ext h.symm)⟩
      have first : r.val ∈ T := filter ra rz
      have second : p.val ∈ T := filter pa pz
      have third : g.val ∈ T := filter ga gg
      have cap := packing_length _ T list (by simp [first,second,third])
      change 3 ≤ T.length at cap
      have count : T.length = slots P r 0 A := by simp [slots,List.countP_eq_length_filter,T]
      omega
    · rcases List.mem_append.mp (part.mem_iff.mpr (List.mem_toFinset.mp g.property)) with ab|gc
      · exact zero_of (X := B) (by omega) ((List.mem_append.mp ab).resolve_left ga) gg
      · exact zero_of (X := C) (by omega) gc gg
  rw [Branch222.repaired_occupancy P r rep]
  have tr : t ≠ r := by rintro rfl; omega
  have tp : t ≠ p := by rintro rfl; omega
  have lim := arity_le_two P r sq t
  have two : arity P r t = 2 := by omega
  by_cases et : g = t
  · norm_num [et,pr,tr,tp,two]
  by_cases er : g = r
  · simp [er,Ne.symm pr,Ne.symm tr,rz]
  by_cases ep : g = p
  · simp [ep,pr,Ne.symm tp,pz]
  have nz := outside er ep
  have ns : ¬ 2 ≤ arity P r g := fun h => et (uniq h)
  simp [et,er,ep,show arity P r g = 1 by omega]

/-- After the downward transfer at a double saddle, the actual face loads
are exactly one everywhere except for the unique remaining peak. -/
theorem double_profile {t z w k f p} (double : 2 ≤ arity P r t)
    (l : LowWedge P r t z) (l' : LowWedge P r t w) (ne : z ≠ w)
    (rep : Repaired P r k t f) (pa : p.val ∈ A) (pr : p ≠ r) (pz : arity P r p = 0)
    (g : Face G) : occupancyQ P f g = if g = p then 0 else 1 := by
  exact single_profile part ac bc cc qa qb qc P r ra sq double
    (fun _ h => Site.corner.inj (double_wedge_exhausts P r sq double l l' ne h)) rep pa pr pz g

end HeZhang.FacialMap.Sphere.Branch411
#print axioms HeZhang.FacialMap.Sphere.Branch411.single_profile
#print axioms HeZhang.FacialMap.Sphere.Branch411.double_profile
