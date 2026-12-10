import HeZhangSphere.Parallel330MixedRepairs
import HeZhangSphere.Branch330MatchedBond

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

def MixedLevelCut (F : Fin n → ℚ) (d : Face G → Bool) (k : ℚ) :=
  ∀ e : Edge G, d (left G e) ≠ d (right G e) → F (src G e) = k ∧ F (dst G e) = k

variable {P r}

theorem MixedRepairs.integer_values {s u : Face G} {f h z : Fin n → ℚ}
    (rep : MixedRepairs P r s u f h z) (x v : Fin n) :
    ∃ k : ℤ, anchorPotential P (Branch222.combine (initial P r) f
      (Branch222.combine (initial P r) h z)) x v = k := by
  obtain ⟨j,ray⟩ := rep.source
  let m : ℤ := level P r v
  have fm : ∃ a : ℤ, f v = a := by
    rcases ray.range P r v with a|a
    · exact ⟨m,a⟩
    · exact ⟨m+1,by simpa [m,Branch411.initial] using a⟩
  have down {g : Fin n → ℚ} (shift : InwardBands P r g) : ∃ a : ℤ, g v = a := by
    rcases shift.range P r v with a|a
    · exact ⟨m,a⟩
    · exact ⟨m-1,by simpa [m,initial] using a⟩
  have signedInt : ∃ a : ℤ, (if v = x then signed (K := ℚ) P v else 0) = (a : ℚ) := by
    by_cases hit : v = x
    · subst x
      cases part : P.part v
      · exact ⟨1,by simp [signed,part]⟩
      · exact ⟨-1,by simp [signed,part]⟩
    · exact ⟨0,by simp [hit]⟩
  obtain ⟨a,ha⟩ := fm
  obtain ⟨b,hb⟩ := down rep.aBands
  obtain ⟨c,hc⟩ := down rep.bBands
  obtain ⟨delta,hd⟩ := signedInt
  refine ⟨a+b+c-2*m+delta,?_⟩
  simp only [anchorPotential,Branch222.combine,initial,ha,hb,hc,hd,m,
    Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast]
  ring

/-- At any crossing endpoint the complete repair is an exact local
combination. There are only three original bands to check, even at the
fractional splice and at the integer saddle itself. -/
theorem MixedRepairs.endpoint_bands {s u : Face G} {f h z : Fin n → ℚ}
    (rep : MixedRepairs P r s u f h z) {x v : Fin n} (off : v ≠ x) :
    let F := anchorPotential P (Branch222.combine (initial P r) f
      (Branch222.combine (initial P r) h z)) x
    F v = (level P r v : ℚ) - 1 ∨ F v = level P r v ∨ F v = (level P r v : ℚ) + 1 := by
  dsimp only
  obtain ⟨j,ray⟩ := rep.source
  have a := rep.aBands.range P r v
  have b := rep.bBands.range P r v
  rcases rep.inwardDisjoint v with c|c
  · rcases ray.range P r v with y|y <;> rcases b with z|z <;>
      simp only [anchorPotential,Branch222.combine,if_neg off,c,y,z,initial,Branch411.initial,add_zero] <;>
      first | (left; ring1) | (right; left; ring1) | (right; right; ring1)
  · rcases ray.range P r v with y|y <;> rcases a with z|z <;>
      simp only [anchorPotential,Branch222.combine,if_neg off,c,y,z,initial,Branch411.initial,add_zero] <;>
      first | (left; ring1) | (right; left; ring1) | (right; right; ring1)

/-- Below the fractional splice the cut rolls back only the B arm; the
source and the integer repair stay combined even when the integer saddle
comes first. Above the splice the cut rolls back the source ray. Below
both repairs, or between the splice and the integer repair, a second
rollback is possible. The strict one-band guard comes from lowering by one. -/
theorem MixedRepairs.boundary_reductions {s u : Face G} {f h z : Fin n → ℚ}
    (rep : MixedRepairs P r s u f h z) {x : Fin n} {d : Face G → Bool} {k : ℚ}
    (full : ∀ e, atVertex x e → load P (anchorPotential P
      (Branch222.combine (initial P r) f (Branch222.combine (initial P r) h z)) x) e = 1)
    (bd : MixedLevelCut (anchorPotential P
      (Branch222.combine (initial P r) f (Branch222.combine (initial P r) h z)) x) d k) :
    (k < (height P r (corner u)/6 : ℕ) →
      MixedLevelCut (Branch222.combine (initial P r) f h) d k) ∧
    (((height P r (corner u)/6 : ℕ) : ℚ) < k →
      MixedLevelCut (Branch222.combine (initial P r) h z) d k) ∧
    (k+1 < (height P r (corner s)/6 : ℕ) → k < (height P r (corner u)/6 : ℕ) → MixedLevelCut f d k) ∧
    (k+1 < (height P r (corner s)/6 : ℕ) → ((height P r (corner u)/6 : ℕ) : ℚ) < k → MixedLevelCut z d k) := by
  let F := anchorPotential P (Branch222.combine (initial P r) f (Branch222.combine (initial P r) h z)) x
  have off {e : Edge G} (cross : d (left G e) ≠ d (right G e)) : ¬atVertex x e := by
    intro xe
    obtain ⟨src,dst⟩ := bd e cross
    have one := full e xe
    simp [load,src,dst] at one
  obtain ⟨j,ray⟩ := rep.source
  have value {v : Fin n} (vx : v ≠ x) (eq : F v = k) :
      f v + h v + z v - 2 * (level P r v : ℚ) = k := by
    change anchorPotential P _ x v = k at eq
    simp only [anchorPotential,if_neg vx,add_zero,Branch222.combine,initial] at eq
    linarith
  have noB {v : Fin n} (vx : v ≠ x) (eq : F v = k)
      (low : k < (height P r (corner u)/6 : ℕ)) : z v = initial P r v := by
    by_contra ne
    have hi : height P r (corner u)/6 + 1 ≤ level P r v := by
      exact Nat.succ_le_of_lt (lt_of_not_ge (fun hv => ne (rep.bLow v hv)))
    have hiQ : ((height P r (corner u)/6 : ℕ) : ℚ)+1 ≤ (level P r v : ℚ) := by exact_mod_cast hi
    have hz := (rep.inwardDisjoint v).resolve_right ne
    have z := (rep.bBands.range P r v).resolve_left ne
    have f := (ray.invariants P r).2.1 v (by omega)
    have eq := value vx eq
    simp only [hz,z,f,initial,Branch411.initial] at eq
    linarith
  have noRay {v : Fin n} (vx : v ≠ x) (eq : F v = k)
      (high : ((height P r (corner u)/6 : ℕ) : ℚ) < k) : f v = initial P r v := by
    by_contra ne
    have lo : level P r v + 1 ≤ height P r (corner u)/6 :=
      Nat.succ_le_of_lt (lt_of_not_ge (fun hv => ne ((ray.invariants P r).2.1 v hv)))
    have loQ : (level P r v : ℚ)+1 ≤ ((height P r (corner u)/6 : ℕ) : ℚ) := by exact_mod_cast lo
    have b := rep.bLow v (by omega)
    have f := (ray.range P r v).resolve_left ne
    have eq := value vx eq
    rcases rep.aBands.range P r v with h|h <;>
      simp only [b,f,h,initial,Branch411.initial] at eq <;> linarith
  have noA {v : Fin n} (vx : v ≠ x) (eq : F v = k)
      (low : k+1 < (height P r (corner s)/6 : ℕ)) : h v = initial P r v := by
    by_contra ne
    have hi : height P r (corner s)/6 ≤ level P r v :=
      le_of_not_gt (fun hv => ne (rep.aLow v hv))
    have hiQ : ((height P r (corner s)/6 : ℕ) : ℚ) ≤ (level P r v : ℚ) := by exact_mod_cast hi
    have z := (rep.inwardDisjoint v).resolve_left ne
    have h := (rep.aBands.range P r v).resolve_left ne
    have eq := value vx eq
    rcases ray.range P r v with f|f <;>
      simp only [f,h,z,initial,Branch411.initial] at eq <;> linarith
  have pairs {g : Fin n → ℚ}
      (each : ∀ v, v ≠ x → F v = k → g v = k) : MixedLevelCut g d k := by
    intro e cross
    obtain ⟨src,dst⟩ := bd e cross
    exact ⟨each _ (fun edge => off cross (.inl edge)) src,
      each _ (fun edge => off cross (.inr edge)) dst⟩
  refine ⟨fun low => pairs (fun v vx eq => ?_),fun high => pairs (fun v vx eq => ?_),
    fun alo blo => pairs (fun v vx eq => ?_),fun alo high => pairs (fun v vx eq => ?_)⟩
  · have same := value vx eq
    simp only [noB vx eq low,initial] at same
    unfold Branch222.combine initial
    linarith
  · have same := value vx eq
    simp only [noRay vx eq high,initial] at same
    unfold Branch222.combine initial
    linarith
  · have same := value vx eq
    simp only [noA vx eq alo,noB vx eq blo,initial] at same
    linarith
  · have same := value vx eq
    simp only [noA vx eq alo,noRay vx eq high,initial] at same
    linarith

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.MixedRepairs.integer_values
#print axioms HeZhang.FacialMap.Sphere.Branch330.MixedRepairs.endpoint_bands
#print axioms HeZhang.FacialMap.Sphere.Branch330.MixedRepairs.boundary_reductions
