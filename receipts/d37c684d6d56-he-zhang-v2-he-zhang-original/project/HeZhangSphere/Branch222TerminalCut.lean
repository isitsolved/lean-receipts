import HeZhangSphere.Branch222Stopped

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600 Branch411
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- At the terminal saddle's own height at most one low white centroid
is raised. A second low white centroid keeps the terminal face on the
root shore. The same cut then has no exceptional low corner. -/
theorem regular_at_terminal {k t f} (rep : Repaired P r k t f)
    (saddle : 2 ≤ arity P r t) {s j} (cut : MissedLevel (G := G) f j s)
    (atTerminal : height P r (corner t) = 6*(j+1)) :
    ∀ g : Face G, height P r (corner g) ≤ 6*(j+1) → s g = s r := by
  cases rep with
  | root => simp [arity,lows,below,root_height] at saddle
  | @extend k p u q z f prev fan arr =>
    have rise := arr.unitRise
    have h : height P r (corner p) / 6 = j := by omega
    obtain ⟨ul,zl,oldLeg,_⟩ := arrival_levels P r fan arr
    let F := rhombusPotential f u z
    have after : Repaired P r (k+1) t F := prev.extend fan arr
    have unraised {x} (l : level P r x = j) (xu : x ≠ u) (xz : x ≠ z) : Strict s (s r) x := by
      have eq := (prev.invariants P r).2.1 x (by omega)
      apply after.low_shore P r j s cut x
      change rhombusPotential f u z x < (j : ℚ)+1
      simp [rhombusPotential,eq,xu,xz,Branch411.initial,l]
    have old {x} (l : level P r x < j) : Strict s (s r) x := by
      apply after.low_shore P r j s cut x
      have hl : (level P r x : ℚ) < j := by exact_mod_cast l
      rcases after.range P r x with v|v <;> unfold Branch411.initial at v <;> linarith
    have rootU : Strict s (s r) u := by
      intro g ug
      obtain ⟨x,tx,tg⟩ := common_edge_at_vertex (List.mem_toFinset.mp p.property)
        (List.mem_toFinset.mp g.property) fan.2.1 ug
      have adj := touch_adj (List.mem_toFinset.mp p.property) tx
      have xu : x ≠ u := (unequal G (dartOf G adj)).symm
      have xz : x ≠ z := fun eq => arr.leftOld (eq ▸ (touch_ends tx).2)
      exact unraised ((oldLeg x adj xz).trans h) xu xz g (touch_ends tg).2
    have many : 2 ≤ (lows P r t true).length := by unfold arity at saddle; omega
    have nd : (lows P r t true).Nodup := ((G.facial _ (List.mem_toFinset.mp t.property)).1.filter
      (fun x => (P.part x == true) && below P r t x))
    have card : 1 < (lows P r t true).toFinset.card := by
      rw [List.toFinset_card_of_nodup nd]; omega
    obtain ⟨d,dm,e,em,de⟩ := Finset.one_lt_card.mp card
    have ofLow {x} (m : x ∈ (lows P r t true).toFinset) :
        x ∈ t.val ∧ P.part x = true ∧ height P r (center x) < height P r (corner t) := by
      simpa [lows,below,and_assoc] using List.mem_toFinset.mp m
    have xExists : ∃ x, x ≠ z ∧ x ∈ t.val ∧ P.part x = true ∧
        height P r (center x) < height P r (corner t) := by
      by_cases dz : d = z
      · exact ⟨e,fun ez => de (dz.trans ez.symm),ofLow em⟩
      · exact ⟨d,dz,ofLow dm⟩
    obtain ⟨x,xz,xq,xw,low⟩ := xExists
    have xu : x ≠ u := fun eq => by simp [eq,fan.1] at xw
    have lx : level P r x = j := by
      have rad := height_of_radius P r xq
      simp [phase,xw] at rad
      unfold level
      omega
    have rootQ : s t = s r := unraised lx xu xz t xq
    have rootZ : Strict s (s r) z := by
      intro g zg
      by_cases gq : g = t
      · exact gq ▸ rootQ
      exact rootU g (other_corners_shared (G.symmetric _ _ arr.across) arr.wedge.1 arr.leftNew zg gq)
    intro g gh
    by_cases gr : g = r
    · exact gr ▸ rfl
    obtain ⟨y,yg,yl⟩ := lower_incident_center P r gr
    have ly : level P r y ≤ j := by unfold level; omega
    rcases lt_or_eq_of_le ly with lo|eq
    · exact old lo g yg
    by_cases yu : y = u
    · exact rootU g (yu ▸ yg)
    by_cases yz : y = z
    · exact rootZ g (yz ▸ yg)
    exact unraised eq yu yz g yg

variable {A B C : List (List (Fin n))}
variable (part : (A ++ B ++ C).Perm G.faces)
variable (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
variable (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
include part ac bc cc qa qb qc

theorem isolated_late_obstruction (ra : r.val ∈ A) (sq : r.val.length = 4)
    (separated : ¬Disk.AdjacentSquares G) {t : Face G} (sd : 2 ≤ arity P r t)
    (unique : ∀ g, 2 ≤ arity P r g → g = t) :
    cfSize G (2*A.length+B.length) ∨
      ∃ (j k : ℕ) (f : Fin n → ℚ) (s : Face G → Bool) (p q : Face G) (u z : Fin n),
        Repaired P r k t f ∧ MissedLevel (G := G) f j s ∧
        6*(j+1) < height P r (corner t) ∧ height P r (corner q) = 6*(j+1) ∧
        Fan P r p u ∧ Arrival P r p u q z ∧ s q = !s r ∧
        (∀ g, occupancyQ P f g = 1) ∧ 2 ≤ Branch330.shoreCount s (!s r) A ∧
        (∀ g : Face G, height P r (corner g) ≤ 6*(j+1) → g ≠ q → s g = s r) ∧
        (∀ b, charge P s b = 0) ∧
        (boundaryLength (G := G) (highShore P r s (j+1)) = 6 ∨
          boundaryLength (G := G) (highShore P r s (j+1)) = 9) := by
  rcases isolated_integer_obstruction P r part ac bc cc qa qb qc ra sq separated sd unique with
    done|⟨j,k,f,s,p,q,u,z,rep,cut,le,qh,fan,arr,side,unit,many,rest,zero,width⟩
  · exact Or.inl done
  have lt : 6*(j+1) < height P r (corner t) := by
    apply lt_of_le_of_ne le
    intro eq
    have same := (regular_at_terminal P r rep sd cut eq.symm q qh.le).symm.trans side
    cases e : s r <;> simp [e] at same
  exact Or.inr ⟨j,k,f,s,p,q,u,z,rep,cut,lt,qh,fan,arr,side,unit,many,rest,zero,width⟩

/-- An isolated map with just one integer saddle in the first band
has the exact completely forcing upper bound, for either wedge type. -/
theorem isolated_first_integer (ra : r.val ∈ A) (sq : r.val.length = 4) (separated : ¬Disk.AdjacentSquares G)
    {t : Face G} (sd : 2 ≤ arity P r t) (unique : ∀ g, 2 ≤ arity P r g → g = t)
    (first : height P r (corner t) ≤ 6) : cfSize G (2*A.length+B.length) := by
  rcases isolated_late_obstruction P r part ac bc cc qa qb qc ra sq separated sd unique with done|⟨j,_,_,_,_,_,_,_,_,_,lt,_⟩
  · exact done
  · omega

#print axioms isolated_first_integer
#print axioms isolated_late_obstruction
end HeZhang.FacialMap.Sphere.Branch222
