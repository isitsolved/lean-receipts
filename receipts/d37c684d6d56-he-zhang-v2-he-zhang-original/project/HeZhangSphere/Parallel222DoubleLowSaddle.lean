import HeZhangSphere.Branch222IntegerTerminalStart
import HeZhangSphere.Branch222IntegerTerminalGatePairs

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600 Branch411
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- Any surviving nine-edge missed band would force an actual square
next to the source. The middle face of the short rim arc has a different color than
the source and therefore cannot be an integer saddle. -/
theorem no_negative_restored_nine
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C) (ra : r.val ∈ A)
    (sq : r.val.length = 4) (separated : ¬Disk.AdjacentSquares G)
    {k t f} (rep : Repaired P r k t f)
    {s j} (cut : MissedLevel (G := G) f j s) {q : Face G}
    (qh : height P r (corner q) = 6*(j+1)) (opp : s q = !s r)
    (late : 6*(j+1) < height P r (corner t))
    (zero : charge P s (!s r) = 0)
    (neg : charge P (fun g => if g = q then s r else s g) (!s r) = -1)
    (nine : boundaryLength (G := G) (highShore P r (fun g => if g = q then s r else s g) (j+1)) = 9) :
    False := by
  classical
  let S (g : Face G) := if g = q then s r else s g
  have sr : S r = s r := by simp [S]
  have old : BoundaryAt S (level P r) (j+1) := restore_band P r rep cut qh opp
  obtain ⟨_,q',b,w,x,y,a,c,fan,arr,bp,wE,xy,xq,yq,xw,yw,xs,ys,xb,yb,xa,yc,_,_,_,aH,cH,_⟩ :=
    negative_nine_tip_layout P r sq separated rep cut qh opp late zero neg nine
  have key : (lowWhites P r S (j+1)).card = 2 := by
    have mass := original_ear_mass P r old
    change (boundaryLength (G := G) (highShore P r S (j+1)) : ℤ) = _ at mass
    change boundaryLength (G := G) (highShore P r S (j+1)) = 9 at nine
    have ch : charge P S (!S r) = -1 := by simpa [sr] using neg
    rw [nine,ch] at mass
    omega
  obtain ⟨i,im,k,km,ik⟩ := Finset.one_lt_card.mp (show 1 < (lowWhites P r S (j+1)).card by omega)
  obtain ⟨z,zE,wz⟩ : ∃ z, z ∈ lowWhites P r S (j+1) ∧ w ≠ z := by
    by_cases wi : w = i
    · exact ⟨k,km,wi ▸ ik⟩
    · exact ⟨i,im,wi⟩
  obtain ⟨p,v,d,fv,av,vh,bD,vS⟩ := old_ear_arrival P r sq old zE wE wz.symm
  have pH : height P r (corner p) = 6*(j+1) := by have rise := av.unitRise; omega
  have wS : Strict S (!S r) w := (Finset.mem_filter.mp wE).2.2.2
  have qs : S q' = !S r := wS q' arr.wedge.1
  obtain ⟨a₀,h₀,af₀,ht₀⟩ := every_fan_on_arm P r fan
  obtain ⟨a₁,h₁,af₁,ht₁⟩ := every_fan_on_arm P r fv
  have h₀' : h₀ = j+1 := by omega
  have h₁' : h₁ = j+1 := by omega
  subst h₀ h₁
  have origins : a₀ ≠ a₁ := by
    rintro rfl
    obtain ⟨qp,bd⟩ := af₀.deterministic P r af₁
    subst p
    subst d
    exact wz (next_white_unique fan.2.1 arr.across av.across arr.leftOld av.leftOld)
  have qp : q ≠ p := by
    rintro rfl
    exact origins (terminal_arms_same_positive_tip P r af₀ af₁)
  have tx := Disk.facial_induced (G.symmetric _ _ xb) fan.2.1 xq
  have ty := Disk.facial_induced (G.symmetric _ _ yb) fan.2.1 yq
  have xLev := exceptional_white_level P r rep cut qh opp xq xw xs
  have yLev := exceptional_white_level P r rep cut qh opp yq yw ys
  let cColor := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  obtain ⟨g,h,qg,gh,hv,wg,bg,zh,dh⟩ :=
    terminal_nine_gate_short_arc P r old nine fan fv arr av qh pH qs vS wz cColor proper
  have reg : arity P r g ≤ 1 := by
    by_contra! bad
    have earColor := Branch411.arrival_color P r cColor proper fan arr
    have saddleColor := saddle_root_color P r cColor proper (show 2 ≤ arity P r g by omega)
    exact terminal_rim_adj_colors P cColor proper qg (earColor.trans saddleColor.symm)
  obtain ⟨u,v,link,nearU,nearV⟩ := terminal_nine_ribbon_from_arc P r part ac bc cc ra
    qh pH qp fan fv arr av tx ty xy xLev yLev xa yc aH cH qg gh hv wg bg zh dh
    (old_rim_regular_one P r old reg)
  exact separated (terminal_ribbon_forces_adjacent_square P r part ac bc cc ra sq origins af₀ af₁ arr av link nearU nearV)

#print axioms no_negative_restored_nine

end HeZhang.FacialMap.Sphere.Branch222
