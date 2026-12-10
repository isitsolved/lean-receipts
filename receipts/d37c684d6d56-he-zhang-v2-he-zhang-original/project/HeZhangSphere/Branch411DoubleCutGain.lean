import HeZhangSphere.Branch411DoubleCutCharge
import HeZhangSphere.Branch222IntegerTerminalGates
import HeZhangSphere.Branch222IntegerTerminalLocal

namespace HeZhang.FacialMap.Sphere.Branch411

open Site Fold Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

variable {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
variable (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
include part ac bc cc

/-- At a surviving nine-edge band, the exceptional face is necessarily
a hexagon. Its raised black fan center and the two white centers on its
old fan flanks are pure, while the incoming white center stays mixed. -/
theorem doubleCut_nine_negative_increment (ra : r.val ∈ A) (sq : r.val.length = 4)
    (separate : ¬Disk.AdjacentSquares G) {k t f z w} (rep : Repaired P r k t f)
    (saddle : 2 ≤ arity P r t) (a : LowWedge P r t z) (b : LowWedge P r t w) (diff : z ≠ w)
    (unit : ∀ g, occupancyQ P f g ≤ 1) {s j} (cut : MissedLevel (G := G) f j s)
    (lower : 6*(j+1) < height P r (corner t)) (zero : charge P s (!s r) = 0)
    (nine : boundaryLength (G := G) (highShore P r s (j+1)) = 9) :
    ∃ p q u y v x x', Fan P r p u ∧ Arrival P r p u q y ∧ Fan P r q v ∧
      height P r (corner q) = 6*(j+1) ∧ q.val.length = 6 ∧
      s q = !s r ∧ Strict s (!s r) v ∧
      x ≠ x' ∧ Touch q.val v x ∧ Touch q.val v x' ∧ Strict s (!s r) x ∧ Strict s (!s r) x' := by
  classical
  obtain ⟨q,qh,qs,_,_,_,_,_,tally⟩ :=
    doubleCut_nine_restores_charge P r part ac bc cc ra sq separate rep saddle a b diff unit cut lower zero nine
  obtain ⟨p,u,y,old,arr,qExact,_,_,rootY⟩ := rep.exception_band P r cut qh qs
  obtain ⟨_,v,_,fan,_,pureV,_,_⟩ := Branch222.exceptional_tip_next P r rep cut qExact qs lower
  have rV : v ∈ doubleCut_removed P r s q false := by
    simp [doubleCut_removed,fan.2.1,fan.1,pureV]
  have positive := Finset.card_pos.mpr ⟨v,rV⟩
  obtain ⟨x,xm,x',xm',ne⟩ := Finset.one_lt_card.mp
    (show 1 < (doubleCut_removed P r s q true).card by omega)
  have read {x} (m : x ∈ doubleCut_removed P r s q true) :
      x ∈ q.val ∧ P.part x = true ∧ Strict s (!s r) x := by
    simpa [doubleCut_removed,and_assoc] using m
  obtain ⟨xq,wx,px⟩ := read xm
  obtain ⟨x'q,wx',px'⟩ := read xm'
  have impure : ¬Strict s (!s r) y := by
    intro pure
    obtain ⟨g,g',gg',ug,yg,ug',yg'⟩ := edge_faces arr.across
    have ne : g ≠ q := fun e => arr.leftNew (e ▸ ug)
    have conflict := (rootY g yg ne).symm.trans (pure g yg)
    cases h : s r <;> simp [h] at conflict
  have xy : x ≠ y := fun e => impure (e ▸ px)
  have x'y : x' ≠ y := fun e => impure (e ▸ px')
  have all := face_whites P q
  have three : 3 ≤ (q.val.filter P.part).length := packing_length [x,x',y] _ (by simp [ne,xy,x'y])
    (by simp [xq,x'q,arr.wedge.1,wx,wx',arr.wedge.2.1])
  have len := (G.facial _ (List.mem_toFinset.mp q.property)).2
  have hex : q.val.length = 6 := by omega
  have full {w} (wq : w ∈ q.val) (wW : P.part w = true) (wy : w ≠ y) : w = x ∨ w = x' := by
    by_contra! no
    have cap : 4 ≤ (q.val.filter P.part).length := packing_length [w,x,x',y] _
      (by simp [no.1,no.2,wy,ne,xy,x'y])
      (by simp [wq,wW,xq,x'q,arr.wedge.1,wx,wx',arr.wedge.2.1])
    omega
  obtain ⟨d,e,de,td,te⟩ := two_neighbors (List.mem_toFinset.mp q.property) fan.2.1
  have readTouch {w} (tv : Touch q.val v w) : w = x ∨ w = x' := by
    have adj := touch_adj (List.mem_toFinset.mp q.property) tv
    have wh : P.part w = true := by simp [P.cross _ _ adj,fan.1]
    have ne : w ≠ y := by
      intro e
      have hi := fan_neighbor_high P r fan (touch_ends tv).2 adj
      rw [e] at hi
      exact (not_lt_of_ge hi.le) arr.wedge.2.2.1
    exact full (touch_ends tv).2 wh ne
  have both : Touch q.val v x ∧ Touch q.val v x' := by
    rcases readTouch td with rfl|rfl <;> rcases readTouch te with rfl|rfl
    · exact False.elim (de rfl)
    · exact ⟨td,te⟩
    · exact ⟨te,td⟩
    · exact False.elim (de rfl)
  exact ⟨p,q,u,y,v,x,x',old,arr,fan,qExact,hex,qs,pureV,ne,both.1,both.2,px,px'⟩

end HeZhang.FacialMap.Sphere.Branch411
#print axioms HeZhang.FacialMap.Sphere.Branch411.doubleCut_nine_negative_increment
