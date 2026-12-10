import HeZhangSphere.Branch222RestoredCharge
import HeZhangSphere.Branch222TerminalGap

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600 Branch411

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

theorem restored_high_same {s : Face G → Bool} {q : Face G} {j : ℕ}
    (qh : height P r (corner q) = 6*(j+1)) :
    let S (g : Face G) := if g = q then s r else s g
    highShore P r S (j+1) = highShore P r s (j+1) := by
  classical
  let S (g : Face G) := if g = q then s r else s g
  have qr : q ≠ r := fun eq => by
    rw [eq,root_height] at qh
    omega
  have rootSide : S r = s r := by simp [S,qr.symm]
  funext v
  have outside (hv : j+1 < level P r v) : v ∉ q.val := by
    intro vq
    have rad := height_of_radius P r vq
    unfold level at hv
    cases c : P.part v <;> simp [phase,c,qh] at rad <;> omega
  have same (hv : j+1 < level P r v) : Strict S (!s r) v ↔ Strict s (!s r) v := by
    constructor <;> intro p g vg <;>
      simpa [S,show g ≠ q from fun e => outside hv (e ▸ vg)] using p g vg
  change highShore P r S (j+1) v = highShore P r s (j+1) v
  by_cases hi : j + 1 < level P r v
  · simp [highShore,highPart,rootSide,hi,same hi]
  · simp [highShore,highPart,hi]

theorem positive_initial_high_faces {s : Face G → Bool} {k : ℕ}
    (cut : BoundaryAt s (level P r) k)
    (positive : ∀ g : Face G, g ≠ r → 0 < arity P r g) (g : Face G) :
    s g = !s r ↔ ∃ x ∈ g.val, highShore P r s k x = true := by
  classical
  constructor
  · intro sg
    have nr : g ≠ r := by rintro rfl; cases b : s g <;> simp [b] at sg
    apply Classical.byContradiction
    intro none
    have constant (x : Fin n) (xg : x ∈ g.val) : Branch411.initial P r x = (k : ℚ) := by
      have notLow (lt : level P r x < k) : False := by
        have eq := (low_strict_root P r cut lt g xg).symm.trans sg
        cases b : s r <;> simp [b] at eq
      have notHigh (gt : k < level P r x) : False := none
        ⟨x,xg,decide_eq_true ⟨gt,sg ▸ strict_off_level cut gt.ne' xg⟩⟩
      unfold Branch411.initial
      exact_mod_cast le_antisymm (le_of_not_gt notHigh) (le_of_not_gt notLow)
    have flat := flat_occupancy P g (Branch411.initial P r) k constant
    have occ := initial_occ P r g
    change occupancyQ P (Branch411.initial P r) g = _ at occ
    rw [flat] at occ
    have z : arity P r g = 0 := by exact_mod_cast occ.symm
    exact (Nat.ne_of_gt (positive g nr)) z
  · rintro ⟨v,vg,yes⟩
    exact (of_decide_eq_true yes).2 g vg

theorem repaired_unit_initial_positive {k t f} (rep : Repaired P r k t f)
    (unit : ∀ g, occupancyQ P f g = 1) : ∀ g : Face G, g ≠ r → 0 < arity P r g := by
  intro g nr
  have occ := repaired_occupancy P r rep g
  rw [unit,if_neg nr,add_zero] at occ
  by_contra! no
  have z := Nat.eq_zero_of_le_zero no
  rw [z,Nat.cast_zero] at occ
  split at occ <;> norm_num at occ

theorem restored_negative_or_balanced_six {k t f} (rep : Repaired P r k t f) {s j}
    (cut : MissedLevel (G := G) f j s) {q : Face G}
    (qh : height P r (corner q) = 6*(j+1)) (opp : s q = !s r) (balanced : charge P s (!s r) = 0)
    (sq : r.val.length = 4) (width : 6 ≤ boundaryLength (G := G) (highShore P r s (j+1))) :
    let S (g : Face G) := if g = q then s r else s g
    (charge P S (!S r) = -1) ∨
      (charge P S (!S r) = 0 ∧ boundaryLength (G := G) (highShore P r S (j+1)) = 6) := by
  classical
  let S (g : Face G) := if g = q then s r else s g
  have qr : q ≠ r := fun eq => by
    rw [eq,root_height] at qh
    omega
  have hroot : S r = s r := by simp [S,qr.symm]
  have hcut : BoundaryAt S (level P r) (j+1) := restore_band P r rep cut qh opp
  have hi := opposite_charge_bound P r hcut
  have cap := lowWhites_card P r sq hcut
  have ⟨lo,_⟩ := restored_charge_bound P r rep cut qh opp balanced
  have hsame : highShore P r S (j+1) = highShore P r s (j+1) := restored_high_same P r qh
  rw [hroot] at hi
  rw [←hsame] at width
  change charge P S (!S r) = -1 ∨
    (charge P S (!S r) = 0 ∧ boundaryLength (G := G) (highShore P r S (j+1)) = 6)
  rw [hroot]
  by_cases neg : charge P S (!s r) = -1
  · exact Or.inl neg
  · right
    change (-1 : ℤ) ≤ charge P S (!s r) at lo
    omega

/-- A balanced restored six-cut can only be the cap of the actual
terminal saddle, and this saddle is a square exactly one band above
the restored level. -/
theorem restored_balanced_terminal_cap
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (separated : ¬Disk.AdjacentSquares G)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun v => !R v))
    {k t f} (rep : Repaired P r k t f) (sd : 2 ≤ arity P r t)
    (unit : ∀ g, occupancyQ P f g = 1) {s j}
    (cut : MissedLevel (G := G) f j s) {p q : Face G} {u z : Fin n}
    (fan : Fan P r p u) (arr : Arrival P r p u q z)
    (qh : height P r (corner q) = 6*(j+1)) (opp : s q = !s r)
    (zero : charge P (fun g => if g = q then s r else s g) (!s r) = 0)
    (six : boundaryLength (G := G) (highShore P r s (j+1)) = 6) :
    t.val.length = 4 ∧ height P r (corner t) = 6*(j+2) ∧
      ∀ v, highShore P r s (j+1) v = true → v ∈ t.val := by
  classical
  let S (g : Face G) := if g = q then s r else s g
  have qr : q ≠ r := fun eq => by
    rw [eq,root_height] at qh
    omega
  have hroot : S r = s r := by simp [S,qr.symm]
  have hcut : BoundaryAt S (level P r) (j+1) := restore_band P r rep cut qh opp
  have hsame : highShore P r S (j+1) = highShore P r s (j+1) := restored_high_same P r qh
  have hzero : charge P S (!S r) = 0 := by
    rw [hroot]
    exact zero
  have cap := Disk.cap_of_balanced_six P r sq hcut hzero (by omega) (hsame ▸ six) separated noThree
  obtain ⟨b,bLen,bHeight,bAll,bColor⟩ := cap
  have ts : S t = !S r := by
    rw [hroot]
    exact restored_shore_contains_terminal P r part ac bc cc ra rep unit cut fan arr qh opp
  obtain ⟨v,vt,vh⟩ := (positive_initial_high_faces P r hcut
    (repaired_unit_initial_positive P r rep unit) t).mp ts
  let c := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  have tc := saddle_root_color P r c proper sd
  have bt := around_distinct G c proper (bAll v vh) vt ((bColor c proper).trans tc.symm)
  subst b
  exact ⟨bLen,bHeight,fun v hv => bAll v (hsame.symm ▸ hv)⟩

/-- A one-saddle repair can fail only at a negative restored width
six/nine cut, or at the balanced cap of the terminal square in the
immediately succeeding band. The latter alternative disappears when
the terminal face is a hexagon. -/
theorem isolated_integer_terminal_profile
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (separated : ¬Disk.AdjacentSquares G)
    {t : Face G} (sd : 2 ≤ arity P r t) (unique : ∀ g, 2 ≤ arity P r g → g = t) :
    cfSize G (2*A.length+B.length) ∨
      ∃ (j k : ℕ) (f : Fin n → ℚ) (s : Face G → Bool) (p q : Face G) (u z : Fin n),
        Repaired P r k t f ∧ MissedLevel (G := G) f j s ∧
        6*(j+1) < height P r (corner t) ∧ height P r (corner q) = 6*(j+1) ∧
        Fan P r p u ∧ Arrival P r p u q z ∧ s q = !s r ∧
        (∀ g, occupancyQ P f g = 1) ∧ 2 ≤ Branch330.shoreCount s (!s r) A ∧
        (∀ b, charge P s b = 0) ∧
        let S (g : Face G) := if g = q then s r else s g
        ((charge P S (!s r) = -1 ∧
          (boundaryLength (G := G) (highShore P r S (j+1)) = 6 ∨
            boundaryLength (G := G) (highShore P r S (j+1)) = 9)) ∨
         (charge P S (!s r) = 0 ∧ t.val.length = 4 ∧ height P r (corner t) = 6*(j+2) ∧
           ∀ v, highShore P r S (j+1) v = true → v ∈ t.val)) := by
  classical
  by_cases three : ∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun v => !R v)
  · obtain ⟨R,w,inR,outR⟩ := three
    exact Or.inl (nontrivial_three_cut part ac bc cc qa qb qc R w inR outR)
  rcases isolated_late_obstruction P r part ac bc cc qa qb qc ra sq separated sd unique with
    exactBound|⟨j,k,f,s,p,q,u,z,rep,cut,late,qh,fan,arr,opp,unit,many,_,zero,width⟩
  · exact Or.inl exactBound
  refine Or.inr ⟨j,k,f,s,p,q,u,z,rep,cut,late,qh,fan,arr,opp,unit,many,zero,?_⟩
  let S (g : Face G) := if g = q then s r else s g
  have qr : q ≠ r := fun eq => by
    rw [eq,root_height] at qh
    omega
  have hroot : S r = s r := by simp [S,qr.symm]
  have hsame : highShore P r S (j+1) = highShore P r s (j+1) := restored_high_same P r qh
  have low : 6 ≤ boundaryLength (G := G) (highShore P r s (j+1)) := by omega
  have cases' := restored_negative_or_balanced_six P r rep cut qh opp (zero _) sq low
  change charge P S (!S r) = -1 ∨
    (charge P S (!S r) = 0 ∧ boundaryLength (G := G) (highShore P r S (j+1)) = 6) at cases'
  rw [hroot] at cases'
  rcases cases' with neg|⟨even,six⟩
  · exact Or.inl ⟨neg,hsame ▸ width⟩
  obtain ⟨tlen,th,cap⟩ := restored_balanced_terminal_cap P r part ac bc cc ra sq separated three
    rep sd unit cut fan arr qh opp even (hsame.symm ▸ six)
  exact Or.inr ⟨even,tlen,th,fun v hv => cap v (hsame ▸ hv)⟩

#print axioms restored_balanced_terminal_cap
#print axioms isolated_integer_terminal_profile
#print axioms restored_high_same
#print axioms positive_initial_high_faces
#print axioms repaired_unit_initial_positive
#print axioms restored_negative_or_balanced_six

end HeZhang.FacialMap.Sphere.Branch222
