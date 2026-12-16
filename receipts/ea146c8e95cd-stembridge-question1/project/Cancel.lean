import Circuit
namespace Orbit
noncomputable section
open Cho Classical Sum
set_option linter.unusedVariables false
variable {s t : Board} {b k : Bool} {z : Int} {r : Spin s t} {i j : Nat}
variable {scope : Board → Int → Prop} (d : Solution scope)
    (h : Ready scope s z) (u : Ready scope t z)

def readP (i j : Nat) (x : PI s z) : Int :=
  Sum.elim (fun p => p.val.val.dex false i j) (fun p => p.val.dex true i j) x
def readC (i j : Nat) (x : CO s z) : Int :=
  Sum.elim (fun p => p.val.val.des i j) (fun p => p.val.dex true i j) x
theorem circuit_des (x : PI s (z+1)) (ed : Edge s i j) :
    readC i j ((circuit d h).f x)=readP i j x := by
  have a : ∀ y, readC i j y = (cin ((bridge d h).f y)).des i j := by
    rintro (p|p)
    · rfl
    · exact (bundle_des d h.high p ed).symm
  rw [a,hit,tick_des _ _ ed]
  change ((bundle d h.low).f _).val.des i j=_
  rw [bundle_des d h.low _ ed]
  change (inc (pin x)).dex false i j=_
  rw [← dec_dex _ ed.1 ed.2.1,show dec (inc (pin x))=pin x from (shift _).fg _]
  cases x with
  | inl p => exact cleanDex p.val.property _ ed
  | inr => rfl

def solveStep (d : Solution scope) (h : Ready scope s z) : Iso (DP s (z+1)) (DC s (z+1)) :=
  cut (circuit d h) (ppPool _ _ _ _)
theorem step_des (x : DP s (z+1)) (ed : Edge s i j) :
    ((solveStep d h).f x).val.val.des i j=x.val.val.dex false i j :=
  cut_law (e:=circuit d h) (ppPool _ _ _ _)
    (fun p => p.val.val.dex false i j) (fun p => p.val.val.des i j)
    (fun p => p.val.dex true i j) (fun _ => True) (fun w _ => circuit_des d h w ed) x trivial

theorem circuit_echo {x : PI s (z+1)} {y : PI t (z+1)} (a : Links r (pin x) (pin y)) :
    Echo r (cin ((bridge d h).f ((circuit d h).f x)))
      (cin ((bridge d u).f ((circuit d u).f y))) := by
  rw [hit,hit]
  apply tick_echo
  exact bundle_nat d h.low u.low (p:=(arrow h.ne z).f ((splitP s _).f x))
    (q:=(arrow u.ne z).f ((splitP t _).f y)) a.incMap

theorem circuit_pair {x : PI s (z+1)} {y : PI t (z+1)} (a : Links r (pin x) (pin y)) :
    match (circuit d h).f x, (circuit d u).f y with
    | inl p, inl q => Echo r p.val.val q.val.val
    | inr p, inr q => Links r p.val q.val
    | _,_ => False := by
  have c := circuit_echo d h u a
  generalize (circuit d h).f x = w at c ⊢
  generalize (circuit d u).f y = v at c ⊢
  have g := (colored_align c).gaps
  cases w with
  | inl p =>
    cases v with
    | inl q => exact c
    | inr q =>
      change (colored ((bundle d u.high).f q).val).gaps=(colored p.val.val).gaps at g
      rw [bundle_gaps,colored_dense.mpr p.val.property] at g
      have := q.property.2 rfl; change False; omega
  | inr p =>
    cases v with
    | inl q =>
      change (colored q.val.val).gaps=(colored ((bundle d h.high).f p).val).gaps at g
      rw [bundle_gaps,colored_dense.mpr q.val.property] at g
      have := p.property.2 rfl; change False; omega
    | inr q =>
      have v := bundle_back d h.high u.high (p:=(bundle d h.high).f p) (q:=(bundle d u.high).f q) c
      rw [Iso.gf,Iso.gf] at v; exact v

theorem step_nat {p : DP s (z+1)} {q : DP t (z+1)} (a : Links r p.val.val q.val.val) :
    Echo r ((solveStep d h).f p).val.val ((solveStep d u).f q).val.val := by
  suffices aux : ∀ x y v w, Run (circuit d h) x v → Run (circuit d u) y w →
      Links r (pin x) (pin y) → Echo r v.val.val w.val.val from
    aux _ _ _ _ (out_run (circuit d h) (ppPool _ _ _ _) p)
      (out_run (circuit d u) (ppPool _ _ _ _) q) a
  intro x y v w l
  induction l generalizing y with
  | stop left =>
    intro t a
    have e := circuit_pair d h u a
    cases t with
    | stop right => rw [left,right] at e; exact e
    | more right _ => rw [left,right] at e; exact False.elim e
  | more left _ ih =>
    intro t a
    have e := circuit_pair d h u a
    cases t with
    | stop right => rw [left,right] at e; exact False.elim e
    | more right tail => rw [left,right] at e; exact ih _ tail e
end
end Orbit
