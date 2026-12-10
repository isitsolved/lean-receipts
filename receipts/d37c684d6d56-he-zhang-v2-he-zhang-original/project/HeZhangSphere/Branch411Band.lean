import HeZhangSphere.Branch411Descent
import HeZhangSphere.LowShore

namespace HeZhang.FacialMap.Sphere.Branch411
open Site Fold
variable {n : Nat} {G : Map n} (P : Bipartition G) (r : Face G)

theorem Repaired.band {k t f} (rep : Repaired P r k t f) (j : Nat) :
    (∀ x, level P r x = j → f x = initial P r x) ∨
    ∃ p q u z, Fan P r p u ∧ Arrival P r p u q z ∧
      level P r u = j ∧ level P r z = j ∧
      ∀ x, level P r x = j → f x = initial P r x + (if x = u ∨ x = z then 1 else 0) := by
  induction rep with
  | root => exact Or.inl (fun _ _ => rfl)
  | @extend k p u q z f rep fan hit ih =>
    obtain ⟨hu,hz,_⟩ := arrival_levels P r fan hit
    by_cases eq : height P r (corner p)/6 = j
    · refine Or.inr ⟨p,q,u,z,fan,hit,hu.trans eq,hz.trans eq,?_⟩
      intro x hx
      have att := (rep.invariants P r).2.1 x (by omega)
      have uz : u ≠ z := unequal G (dartOf G hit.across)
      by_cases xu : x = u <;> by_cases xz : x = z <;> simp_all [rhombusPotential]
    have fixed {x} (hx : level P r x = j) : rhombusPotential f u z x = f x := by
      have xu : x ≠ u := by rintro rfl; omega
      have xz : x ≠ z := by rintro rfl; omega
      simp [rhombusPotential,xu,xz]
    rcases ih with flat|⟨a,b,i,w,fa,ar,hi,hw,atBand⟩
    · exact Or.inl (fun _ hx => (fixed hx).trans (flat _ hx))
    · exact Or.inr ⟨a,b,i,w,fa,ar,hi,hw,fun _ hx => (fixed hx).trans (atBand _ hx)⟩

theorem Repaired.range {k t f} (rep : Repaired P r k t f) (x) :
    f x = initial P r x ∨ f x = initial P r x + 1 := by
  rcases rep.band P r (level P r x) with h|⟨_,_,u,z,_,_,_,_,h⟩
  · exact Or.inl (h x rfl)
  · by_cases eq : x = u ∨ x = z <;> simp [h x rfl,eq]

/-- On a boundary of the repaired potential at level j+1, an edge which
was selected before the repairs can cross only through a single white
center in band j. All lower and higher rhombi are irrelevant to this
test. -/
theorem Repaired.old_crossings {k t f} (rep : Repaired P r k t f) (j : Nat) (s : Face G → Bool)
    (cross : ∀ e : Edge G, s (left G e) ≠ s (right G e) →
      f (src G e) = (j : ℚ)+1 ∧ f (dst G e) = (j : ℚ)+1) :
    (∀ e : Edge G, selected P r e → s (left G e) = s (right G e)) ∨
    ∃ p q u z, Fan P r p u ∧ Arrival P r p u q z ∧ level P r z = j ∧
      ∀ e : Edge G, selected P r e → s (left G e) ≠ s (right G e) →
        atVertex z e ∧ ¬atVertex u e := by
  have levels {b w} (bw : w ∈ G.neighbors b) (black : P.part b = false)
      (neq : level P r b ≠ level P r w) (hb : f b = (j : ℚ)+1) (hw : f w = (j : ℚ)+1) :
      level P r b = j+1 ∧ level P r w = j ∧ f w ≠ initial P r w := by
    have up := (level_step r bw black).resolve_left neq
    have rb := rep.range P r b
    have rw' := rep.range P r w
    unfold initial at *
    have delta : (level P r b : ℚ) = (level P r w : ℚ)+1 := by exact_mod_cast up
    have weq : (level P r w : ℚ) = j := by rcases rb with h|h <;> rcases rw' with l|l <;> linarith
    have wn : level P r w = j := by exact_mod_cast weq
    exact ⟨by omega,wn,by linarith⟩
  have witness (e : Edge G) (sel : selected P r e) (dif : s (left G e) ≠ s (right G e)) :
      ∃ b w, (src G e = b ∧ dst G e = w ∨ src G e = w ∧ dst G e = b) ∧
        P.part w = true ∧ level P r b = j+1 ∧ level P r w = j ∧ f w ≠ initial P r w := by
    obtain ⟨hs,hd⟩ := cross e dif
    have a := adjacent G e.val
    change dst G e ∈ G.neighbors (src G e) at a
    cases c : P.part (src G e) with
    | false => exact ⟨_,_,Or.inl ⟨rfl,rfl⟩,by simp [P.cross _ _ a,c],levels a c sel hs hd⟩
    | true =>
      have bl : P.part (dst G e) = false := by simp [P.cross _ _ a,c]
      exact ⟨_,_,Or.inr ⟨rfl,rfl⟩,c,levels (G.symmetric _ _ a) bl (Ne.symm sel) hd hs⟩
  rcases rep.band P r j with flat|⟨p,q,u,z,fan,hit,hu,hz,ch⟩
  · left; intro e he; by_contra d
    obtain ⟨_,w,_,_,_,hw,no⟩ := witness e he d
    exact no (flat _ hw)
  · right
    refine ⟨p,q,u,z,fan,hit,hz,?_⟩
    intro e he diff
    obtain ⟨b,w,ends,ww,hb,hw,no⟩ := witness e he diff
    have wu : w ≠ u := by intro eq; simp [eq,fan.1] at ww
    have wz : w = z := by by_contra nw; exact no (by simpa [wu,nw] using ch w hw)
    have bu : b ≠ u := by rintro rfl; omega
    subst w
    rcases ends with ⟨a,b'⟩|⟨a,b'⟩ <;> simp [atVertex,a,b',wu,bu]

end HeZhang.FacialMap.Sphere.Branch411
#print axioms HeZhang.FacialMap.Sphere.Branch411.Repaired.old_crossings
