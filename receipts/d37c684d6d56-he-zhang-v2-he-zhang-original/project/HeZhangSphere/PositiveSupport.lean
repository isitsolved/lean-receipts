import HeZhangSphere.SquareAnchor

namespace HeZhang.FacialMap.Sphere
open scoped BigOperators Matrix
open Matrix
variable {n : Nat} {G : Map n}

def load (P : Bipartition G) (q : Fin n → ℚ) (e : Edge G) :=
  if P.part (src G e) then q (dst G e) - q (src G e) else q (src G e) - q (dst G e)

theorem gradient_conserves (P : Bipartition G) (q : Fin n → ℚ) (f : Face G) :
    (∑ e : Edge G, if tail P e = f then load P q e else 0) =
    ∑ e : Edge G, if head P e = f then load P q e else 0 := by
  have h := congrFun (LinearMap.mem_ker.mp (chain_zero (K := ℚ) G
    (LinearMap.mem_range_self (incidence (src G) (dst G)).mulVecLin q))) f
  apply sub_eq_zero.mp
  rw [← Finset.sum_sub_distrib]
  refine Eq.trans ?_ h
  simp only [mulVecLin_apply,mulVec,dotProduct,transpose_apply]
  apply Finset.sum_congr rfl
  intro e _
  change _ = incidence (left G) (right G) e f * ((incidence (src G) (dst G)).mulVecLin q e)
  rw [incidence_apply]
  cases c : P.part (src G e) <;> by_cases hl : left G e = f <;> by_cases hr : right G e = f <;>
    simp [tail,head,incidence,load,c,hl,hr]

theorem constant_on_support (P : Bipartition G) (q : Fin n → ℚ)
    (nonneg : ∀ e, 0 ≤ load P q e) (s : Face G → Bool)
    (closed : ∀ e, 0 < load P q e → s (tail P e) = true → s (head P e) = true) :
    ∀ e, 0 < load P q e → s (tail P e) = s (head P e) := by
  classical
  have total (endpoint : Edge G → Face G) :
      (∑ f : Face G, if s f then ∑ e : Edge G, if endpoint e = f then load P q e else 0 else 0) =
      ∑ e : Edge G, if s (endpoint e) then load P q e else 0 := by
    trans ∑ f : Face G, ∑ e : Edge G, if endpoint e = f then (if s f then load P q e else 0) else 0
    · apply Finset.sum_congr rfl
      intro f _; cases sf : s f <;> simp [sf]
    · rw [Finset.sum_comm]
      simp
  have bal := congrArg (fun w : Face G → ℚ => ∑ f, if s f then w f else 0)
    (funext (gradient_conserves P q))
  dsimp only at bal
  rw [total,total] at bal
  let delta (e : Edge G) : ℚ := (if s (head P e) then load P q e else 0) -
    (if s (tail P e) then load P q e else 0)
  have sign (e) : 0 ≤ delta e := by
    cases a : s (head P e) <;> cases b : s (tail P e) <;> simp [delta,a,b,nonneg]
    · exact le_of_not_gt (fun h => Bool.noConfusion ((closed e h b).symm.trans a))
  have zero : ∑ e, delta e = 0 := by simpa [delta,Finset.sum_sub_distrib] using sub_eq_zero.mpr bal.symm
  intro e pos
  have z := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => sign a)).mp zero e (Finset.mem_univ _)
  cases ht : s (tail P e) <;> cases hh : s (head P e) <;> try rfl
  all_goals simp [delta,ht,hh] at z; linarith

theorem height_load (P : Bipartition G) (r : Face G) (e : Edge G) :
    load P (fun x => (level P r x : ℚ)) e = if selected P r e then 1 else 0 := by
  have h := adjacent G e.val
  change dst G e ∈ G.neighbors (src G e) at h
  cases hb : P.part (src G e) with
  | false => rcases level_step r h hb with eq|eq <;> simp [load,hb,selected,eq]
  | true =>
    have hw : P.part (dst G e) = false := by simp [P.cross _ _ h,hb]
    rcases level_step r (G.symmetric _ _ h) hw with eq|eq <;> simp [load,hb,selected,eq]

/-- Adding one facial triangle is a potential update at a single primal
vertex. Its shared base acquires a second unit of load. -/
def anchorPotential (P : Bipartition G) (q : Fin n → ℚ) (x v : Fin n) : ℚ :=
  q v + if v = x then signed P v else 0

instance (x : Fin n) (e : Edge G) : Decidable (atVertex x e) := inferInstanceAs (Decidable (_ ∨ _))
theorem anchor_load (P : Bipartition G) (q : Fin n → ℚ) (x : Fin n) (e : Edge G) :
    load P (anchorPotential P q x) e = load P q e + if atVertex x e then 1 else 0 := by
  classical
  have cross := P.cross _ _ (adjacent G e.val)
  change P.part (dst G e) = !P.part (src G e) at cross
  have ne : src G e ≠ dst G e := unequal G e.val
  by_cases a : src G e = x <;> by_cases b : dst G e = x <;>
    cases c : P.part (src G e) <;> simp_all [load,anchorPotential,atVertex,signed] <;> ring

end HeZhang.FacialMap.Sphere
#print axioms HeZhang.FacialMap.Sphere.constant_on_support
#print axioms HeZhang.FacialMap.Sphere.anchor_load
