import HeZhangSphere.Branch222IntegerTerminalNine
import HeZhangSphere.Branch411DoubleCutRays

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600 Branch411
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem first_arm_step {a k p u} (arm : Arm P r a k p u) (pos : 0 < k) :
    ∃ (q : Face G) (b z : Fin n), Fan P r q b ∧ Arrival P r r a q z := by
  induction arm with
  | start => omega
  | @step k p u q b pre step fan ih =>
    cases k with
    | zero =>
      cases pre with
      | start =>
        obtain ⟨z,zq,za,zr,aq,wz,low,_⟩ := step.witness
        refine ⟨q,b,z,fan,⟨⟨zq,wz,low,?_⟩,za,zr,aq,step.unitRise⟩⟩
        intro v touch
        have black : P.part v = false := by
          simp [P.cross _ _ (touch_adj (List.mem_toFinset.mp q.property) touch),wz]
        exact fan_black_high P r fan v (touch_ends touch).2 black
    | succ k =>
      exact ih (by omega)

/-- Two actual old low ears in a positive band certify two different
first-step tips of the source rays. The color and exact height refer
to the actual face tips. -/
theorem two_ears_first_tips {s h} (cut : BoundaryAt s (level P r) h) (pos : 0 < h)
    (two : 2 ≤ (lowWhites P r s h).card)
    (c : Face G → ZMod 3) (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e)) :
    ∃ q₁ q₂ : Face G, q₁ ≠ q₂ ∧ height P r (corner q₁) = 6 ∧ height P r (corner q₂) = 6 ∧
      c q₁ = c r ∧ c q₂ = c r := by
  classical
  obtain ⟨x,xm,y,ym,xy⟩ := Finset.one_lt_card.mp (show 1 < (lowWhites P r s h).card by omega)
  obtain ⟨xw,xh,xp⟩ := (Finset.mem_filter.mp xm).2
  obtain ⟨yw,yh,yp⟩ := (Finset.mem_filter.mp ym).2
  obtain ⟨p,u,fx,ph,ux,xp'⟩ := strict_white_has_fan P r cut xw xh xp
  obtain ⟨q,v,fy,qh,vy,yp'⟩ := strict_white_has_fan P r cut yw yh yp
  obtain ⟨a,i,arm,ai⟩ := every_fan_on_arm P r fx
  obtain ⟨b,j,bro,bj⟩ := every_fan_on_arm P r fy
  have ih : i = h := by omega
  subst i
  have jh : j = h := by omega
  subst j
  have ab : a ≠ b := by
    rintro rfl
    obtain ⟨pq,uv⟩ := arm.deterministic P r bro
    subst q
    subst v
    exact xy (next_white_unique fx.2.1 ux vy xp' yp')
  obtain ⟨q₁,b₁,z₁,f₁,a₁⟩ := first_arm_step P r arm pos
  obtain ⟨q₂,b₂,z₂,f₂,a₂⟩ := first_arm_step P r bro pos
  have firstA := arm.base_fan P r
  have firstB := bro.base_fan P r
  have diff : q₁ ≠ q₂ := by
    rintro rfl
    exact ab (doubleCut_previous_fan_unique P r f₁ firstA firstB a₁ a₂).2
  exact ⟨q₁,q₂,diff,by simpa [root_height] using a₁.unitRise,
    by simpa [root_height] using a₂.unitRise,
    Branch411.arrival_color P r c proper firstA a₁,
    Branch411.arrival_color P r c proper firstB a₂⟩

/-- Once a nine-edge obstruction lies above the first repaired band,
both first-step A tips remain on the root shore along with the source. -/
theorem negative_nine_root_shore_three
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (ra : r.val ∈ A)
    {k t f} (rep : Repaired P r k t f) {s j}
    (cut : MissedLevel (G := G) f j s) {q : Face G} (qh : height P r (corner q) = 6*(j+1))
    (opp : s q = !s r) (positive : 0 < j)
    (ears : (lowWhites P r (fun g => if g = q then s r else s g) (j+1)).card = 2) :
    3 ≤ Branch330.shoreCount s (s r) A := by
  classical
  let S (g : Face G) := if g = q then s r else s g
  have root : S r = s r := by simp [S]
  have old : BoundaryAt S (level P r) (j+1) := restore_band P r rep cut qh opp
  let c := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  obtain ⟨u,v,uv,uh,vh,ua,va⟩ := two_ears_first_tips P r old (by omega) ears.ge c proper
  have gMem {g : Face G} (eq : c g = c r) : g.val ∈ A := by
    by_contra nh
    by_cases gb : g.val ∈ B
    · simp [c,classColor,ra,nh,gb] at eq
    · have tz : (2 : ZMod 3) = 0 := by simpa [c,classColor,ra,nh,gb] using eq
      exact (by decide : (2 : ZMod 3) ≠ 0) tz
  have on {g : Face G} (gh : height P r (corner g) = 6) : s g = s r := by
    have gn : g ≠ q := fun eq => by rw [eq] at gh; omega
    have ge := low_corner_root P r old (show height P r (corner g) ≤ 6*(j+1) by omega)
    simpa [S,gn,root] using ge
  have ru : r ≠ u := fun eq => by rw [←eq,root_height] at uh; omega
  have rv : r ≠ v := fun eq => by rw [←eq,root_height] at vh; omega
  let T := Finset.univ.filter (fun g : Face G => g.val ∈ A ∧ s g = s r)
  have sub : ({r,u,v} : Finset (Face G)) ⊆ T := by
    intro g gm
    simp only [Finset.mem_insert,Finset.mem_singleton] at gm
    rcases gm with rfl|rfl|rfl
    · simp [T,ra]
    · simp [T,gMem ua,on uh]
    · simp [T,gMem va,on vh]
  have ct : ({r,u,v} : Finset (Face G)).card = 3 := by simp [Finset.card_insert_of_not_mem,ru,rv,uv]
  exact ct ▸ Finset.card_le_card sub

#print axioms two_ears_first_tips
#print axioms negative_nine_root_shore_three

end HeZhang.FacialMap.Sphere.Branch222
