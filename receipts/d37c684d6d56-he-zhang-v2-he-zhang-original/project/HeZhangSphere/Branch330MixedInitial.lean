import HeZhangSphere.Branch330Mixed
import HeZhangSphere.Branch330MainPathRise

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
open private mixed_slots from HeZhangSphere.Branch330Mixed
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

theorem mixed_unique_integer_saddle (sq : r.val.length = 4)
    {t : Face G} {x : Fin n} (integer : 2 ≤ arity P r t)
    (fractional : Critical P r (center x)) :
    ∀ q : Face G, 2 ≤ arity P r q → q = t := by
  classical
  let S := Finset.univ.filter (fun q : Face G => 2 ≤ arity P r q)
  let U := Finset.univ.filter (fun x : Fin n => Critical P r (center x))
  have total := saddle_counts P r sq
  change S.card + U.card ≤ 2 at total
  have up : 0 < U.card := Finset.card_pos.mpr ⟨x,Finset.mem_filter.mpr ⟨by simp,fractional⟩⟩
  intro q hq
  have qt : {q,t} ⊆ S := by
    intro g hg
    rcases Finset.mem_insert.mp hg with rfl|mem
    · exact Finset.mem_filter.mpr ⟨by simp,hq⟩
    · obtain rfl := Finset.mem_singleton.mp mem
      exact Finset.mem_filter.mpr ⟨by simp,integer⟩
  by_contra ne
  have size := Finset.card_le_card qt
  rw [Finset.card_pair ne] at size
  omega

/-- For a unique integer saddle, the original A saddle and A peak are
joined by a strictly rising strand, and the sole B vacancy is a flat peak. -/
theorem initial_profile_of_unique_integer_saddle {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) {t : Face G}
    (integer : 2 ≤ arity P r t) (unique : ∀ q : Face G, 2 ≤ arity P r q → q = t) :
    ∃ (p a : Face G), p.val ∈ B ∧ p ≠ r ∧ arity P r p = 0 ∧
      t.val ∈ A ∧ a.val ∈ A ∧ Strand P r t (corner a) ∧
      ∀ g, occupancyQ P (Branch411.initial P r) g =
        1 - (if g = r then 1 else 0) - (if g = p then 1 else 0) +
          (if g = t then 1 else 0) - (if g = a then 1 else 0) := by
  classical
  have prof := exact_profile P r part ac bc cc qa qb qc ra sq
  have hit : 0 ∈ B.map (valence P r) := List.count_pos_iff.mp (by rw [prof.2.1]; decide)
  obtain ⟨l,lB,l0⟩ := List.mem_map.mp hit
  have mem : l ∈ G.faces := part.mem_iff.mp (by simp [lB])
  let p : Face G := ⟨l,List.mem_toFinset.mpr mem⟩
  have p0 : arity P r p = 0 := by simpa [valence,p,mem] using l0
  have pr : p ≠ r := fun eq => main_A_not_B part ra (eq ▸ lB)
  obtain ⟨b,a,w,land⟩ := integer_port P r part ac bc cc qa qb qc ra sq integer
  let c := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  have tCol := saddle_root_color P r c proper integer
  have tA : t.val ∈ A := main_class_A_iff.mp (tCol.trans (main_class_A_iff.mpr ra))
  have strand := land.integer_strand P r
  have endpoint := strand.endpoint P r c proper
  have aA : a.val ∈ A := main_class_A_iff.mp
    (endpoint.1.trans (tCol.trans (main_class_A_iff.mpr ra)))
  have ar := (land.integer_data P r c proper).1
  have pa : p ≠ a := fun eq => main_A_not_B part aA (eq ▸ lB)
  have slots := mixed_slots P r part ac bc cc qa qb qc ra sq
    unique pr ar pa p0 endpoint.2
  refine ⟨p,a,lB,pr,p0,tA,aA,strand,fun g => ?_⟩
  change occupancyQ P (Branch600.initial P r) g = _
  rw [initial_occ P r g]
  linarith [slots g]

theorem mixed_initial_profile {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) {t : Face G} {x : Fin n}
    (integer : 2 ≤ arity P r t) (fractional : Critical P r (center x)) :
    ∃ (p a : Face G), p.val ∈ B ∧ p ≠ r ∧ arity P r p = 0 ∧
      t.val ∈ A ∧ a.val ∈ A ∧ Strand P r t (corner a) ∧
      ∀ g, occupancyQ P (Branch411.initial P r) g =
        1 - (if g = r then 1 else 0) - (if g = p then 1 else 0) +
          (if g = t then 1 else 0) - (if g = a then 1 else 0) :=
  initial_profile_of_unique_integer_saddle P r part ac bc cc qa qb qc ra sq integer
    (mixed_unique_integer_saddle P r sq integer fractional)

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.mixed_unique_integer_saddle
#print axioms HeZhang.FacialMap.Sphere.Branch330.mixed_initial_profile
#print axioms HeZhang.FacialMap.Sphere.Branch330.initial_profile_of_unique_integer_saddle
