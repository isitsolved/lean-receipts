import HeZhangSphere.Branch600Rim

namespace HeZhang.FacialMap.Sphere.Branch600
open Site Fold
variable {n : Nat} {G : Map n} (P : Bipartition G) (r : Face G)
variable {p : Face G} {f : Fin n → ℚ} {x y : Fin n} {s : Face G → Bool} {k : Nat}

def faceMass (R : Fin n → Bool) (g : List (Fin n)) : ℤ :=
  (g.map (fun v => if R v then spin P v else 0)).sum

theorem mass_cast (R : Fin n → Bool) (g : Face G) :
    (faceMass P R g.val : ℚ) = occupancyQ P (indicator R) g := by
  have aux (xs : List (Fin n)) : (faceMass P R xs : ℚ) = (xs.map (signedValue P (indicator R))).sum := by
    induction xs with
    | nil => simp [faceMass]
    | cons v xs ih =>
      simp only [faceMass,List.map_cons,List.sum_cons,Int.cast_add] at ih ⊢
      rw [ih]
      cases a : R v <;> cases b : P.part v <;> simp [signedValue,indicator,spin,a,b]
  exact aux _

theorem BalancedLevel.rim_profile (h : BalancedLevel P r s f x y k) (a : Anchored P r p f x y)
    (g : Face G) :
    let R := highPart (corrected P r f) s (!s r) k
    (rimSize R g = 0 ∧ faceMass P R g.val = 0) ∨
    (rimSize R g = 2 ∧ faceMass P R g.val = 1 ∧ g ≠ r ∧ g ≠ p) := by
  let R := highPart (corrected P r f) s (!s r) k
  obtain ⟨eq,le⟩ := h.rim_count P r a g
  change (rimSize R g : ℚ) = 2*occupancyQ P (indicator R) g at eq
  rw [←mass_cast] at eq
  have e : (rimSize R g : ℤ) = 2*faceMass P R g.val := by exact_mod_cast eq
  rw [a.layers.regular] at le
  change (rimSize R g = 0 ∧ faceMass P R g.val = 0) ∨ (rimSize R g = 2 ∧ faceMass P R g.val = 1 ∧ _)
  by_cases empty : g = r ∨ g = p
  · rw [if_pos empty] at le
    have z : rimSize R g = 0 := by exact_mod_cast (show (rimSize R g : ℚ) = 0 by linarith)
    exact Or.inl ⟨z,by omega⟩
  · rw [if_neg empty] at le
    have cap : rimSize R g ≤ 2 := by exact_mod_cast (show (rimSize R g : ℚ) ≤ 2 by linarith)
    rcases (show rimSize R g = 0 ∨ rimSize R g = 2 by omega) with z|t
    · exact Or.inl ⟨z,by omega⟩
    · exact Or.inr ⟨t,by omega,(not_or.mp empty).1,(not_or.mp empty).2⟩

theorem BalancedLevel.class_corners (h : BalancedLevel P r s f x y k)
    (a : Anchored P r p f x y) {X : List (List (Fin n))}
    (actual : ∀ l ∈ X, l ∈ G.faces) (cov : CoversOnce X)
    (six : boundaryLength (G := G) (highPart (corrected P r f) s (!s r) k) = 6) :
    let R := highPart (corrected P r f) s (!s r) k
    (X.filter (fun l => faceMass P R l == 1)).length = 2 := by
  classical
  let R := highPart (corrected P r f) s (!s r) k
  let val (v : Fin n) := if R v then spin P v else (0 : ℤ)
  have mass := three_times_mass P R
  conv_rhs at mass => rw [←Finset.sum_filter]
  have same : (∑ d ∈ crossings (G := G) R, spin P d.val.1) = (boundaryLength (G := G) R : ℤ) := by
    trans ∑ _d ∈ crossings (G := G) R, (1 : ℤ)
    · apply Finset.sum_congr rfl
      intro d hd
      have inc := mem_crossings.mp hd
      have co := (h.gate_order P r a (adjacent G d) inc.1 inc.2).1
      simp [spin,co]
    · simp; rfl
  change 3*(∑ v, val v) = ∑ d ∈ crossings (G := G) R, spin P d.val.1 at mass
  change boundaryLength (G := G) R = 6 at six
  rw [same,six] at mass
  norm_num at mass
  have global : ((List.finRange n).map val).sum = 2 := by
    rw [←List.sum_toFinset _ (List.nodup_finRange n)]
    rw [show (List.finRange n).toFinset = Finset.univ from by ext; simp]
    exact (show (∑ v, val v) = 2 by linarith [mass])
  have add (xs : List (List (Fin n))) : (xs.map (faceMass P R)).sum = (xs.flatten.map val).sum := by
    induction xs with
    | nil => simp
    | cons l ls ih => simp [faceMass,List.flatten_cons,List.map_append,List.sum_append,val] at ih ⊢; exact ih
  have total := (add X).trans ((cov.map val).sum_eq.trans global)
  have counts (ls : List (List (Fin n))) (hs : ∀ l ∈ ls, l ∈ G.faces) :
      ((ls.filter (fun l => faceMass P R l == 1)).length : ℤ) = (ls.map (faceMass P R)).sum := by
    induction ls with
    | nil => simp
    | cons l ls ih =>
      have hl := hs l (by simp)
      have rec := ih (fun t m => hs t (by simp [m]))
      have profile := h.rim_profile P r a ⟨l,List.mem_toFinset.mpr hl⟩
      rcases profile with ⟨_,zero⟩|⟨_,one,_,_⟩
      · change faceMass P R l = 0 at zero
        simp [List.filter_cons,zero,rec]
      · change faceMass P R l = 1 at one
        simp [List.filter_cons,one,rec,add_comm]
  exact_mod_cast (counts X actual).trans total

end HeZhang.FacialMap.Sphere.Branch600
#print axioms HeZhang.FacialMap.Sphere.Branch600.BalancedLevel.class_corners
