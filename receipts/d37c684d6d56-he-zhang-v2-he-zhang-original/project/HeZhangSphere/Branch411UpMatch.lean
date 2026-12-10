import HeZhangSphere.Branch411Integer

namespace HeZhang.FacialMap.Sphere.Branch411
open Site Fold Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)
variable {A B C : List (List (Fin n))}
variable (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
variable (qa : squares A = 4) (qb : squares B = 1) (qc : squares C = 1)
variable (ra : r.val ∈ A) (sq : r.val.length = 4)
include part ac bc cc qa qb qc ra sq

/-- With two integer saddles, at least one of them has two upper
integer termini. This gives distinct real peaks to the two saddles. -/
theorem distinct_integer_exits {q t : Face G} (qs : 2 ≤ arity P r q) (ts : 2 ≤ arity P r t) (qt : q ≠ t) :
    ∃ p u, p ≠ u ∧ (∃ b w, Lands P r q b (.integer p w)) ∧ (∃ b w, Lands P r t b (.integer u w)) := by
  classical
  have mem {i : Face G} (s : 2 ≤ arity P r i) : i ∈ saddles P r := Finset.mem_filter.mpr ⟨by simp,s⟩
  have two : 2 ≤ (saddles P r).card := by
    have sub : ({q,t} : Finset _) ⊆ saddles P r := by
      intro z hz
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl|rfl <;> apply mem <;> assumption
    simpa [Finset.card_pair qt] using Finset.card_le_card sub
  have cap := joint_peak_quota P r part ac bc cc qa qb qc ra sq
  have wedges {i j : Face G} (si : 2 ≤ arity P r i) (sj : 2 ≤ arity P r j) (ij : i ≠ j) :
      ∃ x y, x ≠ y ∧ HighWedge P r i x ∧ HighWedge P r i y := by
    rcases saddle_wedges P r si with yes|⟨x,y,xy,hx,hy⟩
    · exact yes
    · exact False.elim (ij (Site.corner.inj (double_wedge_exhausts P r sq si hx hy xy (t := corner j) sj)).symm)
  have distinct {i j b d v w} (ij : i ≠ j) (a : Lands P r i b (.fractional v))
      (z : Lands P r j d (.fractional w)) : False := by
    have vw : v ≠ w := by rintro rfl; exact ij (a.unique_origin P r z).1
    have sub : ({v,w} : Finset _) ⊆ fractionalPeaks P r := by
      intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl
      · exact Finset.mem_filter.mpr ⟨by simp,a.peak P r⟩
      · exact Finset.mem_filter.mpr ⟨by simp,z.peak P r⟩
    have bound := Finset.card_le_card sub
    rw [Finset.card_pair vw] at bound
    omega
  have options {i j : Face G} (si : 2 ≤ arity P r i) (sj : 2 ≤ arity P r j) (ij : i ≠ j) :
      (∃ p u, p ≠ u ∧ (∃ b w, Lands P r i b (.integer p w)) ∧ ∃ b w, Lands P r i b (.integer u w)) ∨
      (∃ b w, Lands P r i b (.fractional w)) := by
    obtain ⟨a,b,ab,ha,hb⟩ := wedges si sj ij
    obtain ⟨e,ea⟩ := Track.lands P r (Track.start si ha)
    obtain ⟨g,gb⟩ := Track.lands P r (Track.start si hb)
    cases e with
    | fractional v => exact Or.inr ⟨a,v,ea⟩
    | integer p v =>
      cases g with
      | fractional w => exact Or.inr ⟨b,w,gb⟩
      | integer u w =>
        have pu : p ≠ u := fun eq => Branch222.distinct_landings P r ha hb ab ea gb (congrArg Site.corner eq)
        exact Or.inl ⟨p,u,pu,⟨a,v,ea⟩,b,w,gb⟩
  rcases options qs ts qt with ⟨p,u,pu,ep,eu⟩|⟨b,v,fr⟩
  · obtain ⟨d,g,w,eg⟩ := integer_exit P r part ac bc cc qa qb qc ra sq ts qs qt.symm
    by_cases eq : p = g
    · exact ⟨u,g,fun h => pu (eq.trans h.symm),eu,d,w,eg⟩
    · exact ⟨p,g,eq,ep,d,w,eg⟩
  · rcases options ts qs qt.symm with ⟨p,u,pu,ep,eu⟩|⟨d,w,gr⟩
    · obtain ⟨a,g,z,eg⟩ := integer_exit P r part ac bc cc qa qb qc ra sq qs ts qt
      by_cases eq : p = g
      · exact ⟨g,u,fun h => pu (eq.trans h),⟨a,z,eg⟩,eu⟩
      · exact ⟨g,p,Ne.symm eq,⟨a,z,eg⟩,ep⟩
    · exact False.elim (distinct qt fr gr)

/-- If every saddle has an upper integer terminus, the termini can be
chosen injectively for all actual integer saddles. -/
theorem upward_matching (exits : ∀ q, 2 ≤ arity P r q → ∃ b p w, Lands P r q b (.integer p w)) :
    ∃ peak : ↥(saddles P r) → Face G, Function.Injective peak ∧
      ∀ s, ∃ b w, Lands P r s.val b (.integer (peak s) w) := by
  classical
  let S := ↥(saddles P r)
  have sd (s : S) : 2 ≤ arity P r s.val := (Finset.mem_filter.mp s.property).2
  by_cases two : ∃ a b : S, a ≠ b
  · obtain ⟨a,b,ab⟩ := two
    have av : a.val ≠ b.val := fun h => ab (Subtype.ext h)
    obtain ⟨p,u,pu,ap,bu⟩ := distinct_integer_exits P r part ac bc cc qa qb qc ra sq (sd a) (sd b) av
    have pair (s : S) : s = a ∨ s = b := by
      by_contra! no
      have inc : ({s.val,a.val,b.val} : Finset _) ⊆ saddles P r := by
        intro z hz
        simp only [Finset.mem_insert,Finset.mem_singleton] at hz
        rcases hz with rfl|rfl|rfl <;> exact Subtype.property _
      have bound := Finset.card_le_card inc
      have sa : s.val ≠ a.val := fun eq => no.1 (Subtype.ext eq)
      have sb : s.val ≠ b.val := fun eq => no.2 (Subtype.ext eq)
      simp [sa,sb,av] at bound
      have := saddle_faces_budget P r sq
      change (saddles P r).card ≤ 2 at this
      omega
    let peak (s : S) := if s = a then p else u
    refine ⟨peak,?_,?_⟩
    · intro x y eq
      rcases pair x with rfl|rfl <;> rcases pair y with rfl|rfl
      · rfl
      · exact False.elim (pu (by simpa only [peak,if_pos rfl,if_neg (Ne.symm ab)] using eq))
      · exact False.elim (pu (by simpa only [peak,if_pos rfl,if_neg (Ne.symm ab)] using eq.symm))
      · rfl
    · intro s
      rcases pair s with rfl|rfl
      · simpa only [peak,if_pos rfl] using ap
      · simpa only [peak,if_neg ab.symm] using bu
  · push_neg at two
    choose b p w land using fun s : S => exits s.val (sd s)
    exact ⟨p,fun _ _ _ => two _ _,fun s => ⟨b s,w s,land s⟩⟩

end HeZhang.FacialMap.Sphere.Branch411
#print axioms HeZhang.FacialMap.Sphere.Branch411.distinct_integer_exits
#print axioms HeZhang.FacialMap.Sphere.Branch411.upward_matching
