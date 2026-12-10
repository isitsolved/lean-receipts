import HeZhangSphere.Branch222IntegerBudget
import HeZhangSphere.Branch330NoFraction

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600 Branch330
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)
variable {A B C : List (List (Fin n))}
variable (part : (A ++ B ++ C).Perm G.faces)
variable (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
variable (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
include part ac bc cc qa qb qc

/-- Two actual integer saddles each have an inward track to the same
nonroot integer peak. No ordering of their heights is required. -/
theorem common_integer_landing (ra : r.val ∈ A) (sq : r.val.length = 4) {q t : Face G}
    (qs : 2 ≤ arity P r q) (ts : 2 ≤ arity P r t) (qt : q ≠ t) :
    ∃ p b u w v, Lands P r q b (.integer p w) ∧ Lands P r t u (.integer p v) := by
  classical
  have member {i : Face G} (s : 2 ≤ arity P r i) : i ∈ saddles P r := Finset.mem_filter.mpr ⟨by simp,s⟩
  have sub : ({q,t} : Finset _) ⊆ saddles P r := by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl <;> apply member <;> assumption
  have two := Finset.card_le_card sub
  rw [Finset.card_pair qt] at two
  have maxS := saddle_counts P r sq
  change (saddles P r).card + _ ≤ 2 at maxS
  have prof := point_profile part ac bc cc qa qb qc P r ra sq
  have zero := (integer_budget P r part ac bc cc qa qb qc ra sq qs).1
  have many := double_slots_bound P r part
  have cap := balanced_peak_inequality P r part ac bc cc qa qb qc ra sq
  have same {q' t' u v p g w z} (a : Lands P r q' u (.integer p w)) (d : Lands P r t' v (.integer g z)) :
      p = g := by
    apply Classical.byContradiction
    intro diff
    have enoughHoles := three_holes_of_landings P r part ac bc cc ra a d diff
    omega
  have wedges {i j : Face G} (s : 2 ≤ arity P r i) (h : 2 ≤ arity P r j) (ne : i ≠ j) :
      ∃ b u, b ≠ u ∧ HighWedge P r i b ∧ HighWedge P r i u := by
    rcases saddle_wedges P r s with ok|⟨b,u,bu,wb,wu⟩
    · exact ok
    exact False.elim (ne (Site.corner.inj (double_wedge_exhausts P r sq s wb wu bu (t := corner j) h)).symm)
  have someFrac {i j} (s : 2 ≤ arity P r i) (h : 2 ≤ arity P r j) (ne : i ≠ j) :
      ∃ b w, Lands P r i b (.fractional w) := by
    obtain ⟨b,u,bu,wb,wu⟩ := wedges s h ne
    obtain ⟨e,a⟩ := Track.lands P r (Track.start s wb)
    obtain ⟨f,d⟩ := Track.lands P r (Track.start s wu)
    cases e with
    | fractional w => exact ⟨b,w,a⟩
    | integer p w =>
      cases f with
      | fractional v => exact ⟨u,v,d⟩
      | integer g v => exact False.elim (distinct_landings P r wb wu bu a d (congrArg Site.corner (same a d)))
  have someInt {i j} (s : 2 ≤ arity P r i) (h : 2 ≤ arity P r j) (ne : i ≠ j) :
      ∃ b p w, Lands P r i b (.integer p w) := by
    obtain ⟨o,z,third⟩ := someFrac h s ne.symm
    obtain ⟨b,u,bu,wb,wu⟩ := wedges s h ne
    obtain ⟨e,a⟩ := Track.lands P r (Track.start s wb)
    obtain ⟨f,d⟩ := Track.lands P r (Track.start s wu)
    cases e with
    | integer p w => exact ⟨b,p,w,a⟩
    | fractional w =>
      cases f with
      | integer g v => exact ⟨u,g,v,d⟩
      | fractional v =>
        have wv : w ≠ v := by rintro rfl; exact bu (a.unique_origin P r d).2
        have wz : w ≠ z := by rintro rfl; exact ne (a.unique_origin P r third).1
        have vz : v ≠ z := by rintro rfl; exact ne (d.unique_origin P r third).1
        have mem {i b w} (h : Lands P r i b (.fractional w)) : w ∈ fractionalPeaks P r :=
          Finset.mem_filter.mpr ⟨by simp,h.peak P r⟩
        have sub' : ({w,v,z} : Finset _) ⊆ fractionalPeaks P r := by
          intro y hy
          simp only [Finset.mem_insert,Finset.mem_singleton] at hy
          rcases hy with rfl|rfl|rfl
          · exact mem a
          · exact mem d
          · exact mem third
        have le := Finset.card_le_card sub'
        simp [wv,wz,vz] at le
        omega
  obtain ⟨b,p,w,a⟩ := someInt qs ts qt
  obtain ⟨u,g,v,d⟩ := someInt ts qs qt.symm
  exact ⟨p,b,u,w,v,a,same a d ▸ d⟩

#print axioms common_integer_landing
end HeZhang.FacialMap.Sphere.Branch222
