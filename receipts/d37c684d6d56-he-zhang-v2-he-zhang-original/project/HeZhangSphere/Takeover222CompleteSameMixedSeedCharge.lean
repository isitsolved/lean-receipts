import HeZhangSphere.Takeover222CompleteSameMixedFlip
import HeZhangSphere.Takeover222CompleteLateWhiteCharge

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330
open private white_late_high_face_flanks from HeZhangSphere.Takeover222CompleteLateWhiteRim
open private same_black_endpoint from HeZhangSphere.Branch330MainPathSingleton
open private radial_corner_at_other_side from HeZhangSphere.RelayNight222MiddlePortRim
open private color_cap from HeZhangSphere.Branch222FractionalCutRays
open private lostStrictColor charge_change_by_lost_strict from HeZhangSphere.Takeover222CompleteLateWhiteCharge

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- After removing the first ring, neither black flank of the white
saddle can be a strict vertex on its successor seed. -/
private theorem same_mixed_seed_black_above_ring
    {k : ℕ} {v b x : Fin n} {q a g h : Face G} (vk : level P r v = k)
    (two : TwoThirds P r q b v a) (vg : v ∈ g.val) (vh : v ∈ h.val)
    (bg : b ∈ g.val) (bh : b ∈ h.val) (gh : g ≠ h)
    (gHeight : height P r (corner g) = 6*(k+1))
    (hHeight : height P r (corner h) = 6*(k+1)) (wedge : HighWedge P r h x) :
    ∀ y ∈ h.val, P.part y = false →
      (∀ f : Face G, y ∈ f.val → 6*k < height P r (corner f)) → y = x := by
  have white : P.part v = true := by simp [P.cross _ _ two.across,two.fan.1]
  obtain ⟨_,i,_,qH,vH⟩ := two_thirds_trace P r two
  have ik : i = k := by unfold level at vk; omega
  rw [ik] at qH vH
  have aHeight := two.low.trans qH
  obtain ⟨b₁,b₂,neq,vb₁,vb₂⟩ := two_neighbors (List.mem_toFinset.mp h.property) vh
  have flank : ∃ z, z ≠ b ∧ Touch h.val v z := by
    by_cases e : b₁ = b
    · exact ⟨b₂,fun eq => neq (e.trans eq.symm),vb₂⟩
    · exact ⟨b₁,e,vb₁⟩
  obtain ⟨z,zb,vz⟩ := flank
  have zh := (touch_ends vz).2
  have adj := touch_adj (List.mem_toFinset.mp h.property) vz
  have zBlack : P.part z = false := by simp [P.cross _ _ adj,white]
  have zOff : z ∉ g.val := by
    intro zg
    obtain ⟨d,db,ds⟩ := incident_dual_edge bg bh gh
    obtain ⟨e,eb,es⟩ := incident_dual_edge zg zh gh
    have same := sides_injective (es.trans ds.symm)
    exact zb (same_black_endpoint (same ▸ eb) db zBlack two.fan.1)
  have ag : a ≠ g := fun eq => by rw [eq,gHeight] at aHeight; omega
  have za := radial_corner_at_other_side adj vg zOff a two.opposite ag
  have bx : b ≠ x := by
    intro eq
    have rb := height_of_radius P r two.fan.2.1
    have high := wedge.high
    rw [←eq] at high
    simp [phase,two.fan.1,qH] at rb
    omega
  have zx : z ≠ x := by
    have low := white_late_high_face_flanks P r two vk vh hHeight z vz
    exact fun eq => Nat.lt_asymm (eq ▸ low) wedge.high
  intro y yh black high
  have yb : y ≠ b := fun eq => Nat.not_lt_of_ge qH.le (high q (eq.symm ▸ two.fan.2.1))
  have yz : y ≠ z := fun eq => Nat.not_lt_of_ge aHeight.le (high a (eq.symm ▸ za))
  apply Classical.byContradiction
  intro yx
  have card := packing_length [y,x,b,z] (h.val.filter (fun w => P.part w == false))
    (by simp [yx,yb,yz,bx.symm,zx.symm,zb.symm])
    (by simp [yh,black,wedge.onFace,wedge.black,bh,two.fan.1,zh,zBlack])
  have cap := color_cap P h false
  simp only [List.length_cons,List.length_nil] at card
  omega

private theorem same_mixed_no_rolled_white_on_seed
    {k : ℕ} {h : Face G} {x y : Fin n} (reg : arity P r h = 1) (wedge : HighWedge P r h x)
    (hHeight : height P r (corner h) = 6*(k+1)) (noEar : fullEars P r (k+1) = ∅)
    (yh : y ∈ h.val) (white : P.part y = true)
    (high : ∀ f : Face G, y ∈ f.val → 6*k < height P r (corner f)) : False := by
  have yx : y ≠ x := fun eq => Bool.noConfusion (white.symm.trans (eq.symm ▸ wedge.black))
  have low := regular_wedge_only_high P r wedge reg y yh yx
  have rad := height_of_radius P r yh
  have rem := height_mod P r (center y)
  simp [phase,white] at rad rem
  have yH : height P r (center y)+2 = 6*(k+1) := by omega
  have full : y ∈ fullEars P r (k+1) := (mem_fullEars P r).mpr ⟨white,yH,fun f yf => by
    have yfRadius := height_of_radius P r yf
    have fr := height_mod P r (corner f)
    have fHi := high f yf
    simp [phase,white] at yfRadius fr
    omega⟩
  simpa [noEar] using full

/-- No white charge is changed by flipping an exterior successor
seed and discarding the first ring. If the seed is added, the only
possible additional black charge comes from its actual high wedge. -/
theorem same_mixed_seed_rollback_charge
    (s : Face G → Bool) {k : ℕ} {v b x : Fin n} {q a g h : Face G} (vk : level P r v = k)
    (two : TwoThirds P r q b v a) (vg : v ∈ g.val) (vh : v ∈ h.val)
    (bg : b ∈ g.val) (bh : b ∈ h.val) (gh : g ≠ h)
    (gHeight : height P r (corner g) = 6*(k+1)) (hHeight : height P r (corner h) = 6*(k+1))
    (reg : arity P r h = 1) (wedge : HighWedge P r h x)
    (noEar : fullEars P r (k+1) = ∅)
    (zero : let T₀ (g : Face G) := if 6*k < height P r (corner g) then s g else s r
      0 ≤ charge P T₀ (!T₀ r)) :
    let S (g : Face G) := if g = h then !s h else s g
    let T (g : Face G) := if 6*k < height P r (corner g) then S g else S r
    (-1 : ℤ) ≤ charge P T (!T r) ∧ (s h = !s r → 0 ≤ charge P T (!T r)) := by
  classical
  let S (g : Face G) := if g = h then !s h else s g
  let T₀ (g : Face G) := if 6*k < height P r (corner g) then s g else s r
  let T (g : Face G) := if 6*k < height P r (corner g) then S g else S r
  have hr : h ≠ r := fun eq => by rw [eq,root_height] at hHeight; omega
  have sr : S r = s r := by simp [S,hr.symm]
  have tr : T r = s r := by simp [T,root_height,sr]
  have t0r : T₀ r = s r := by simp [T₀,root_height]
  have clash : s r ≠ !s r := by cases s r <;> decide
  have atH : 6*k < height P r (corner h) := by omega
  have outside {f : Face G} (ne : f ≠ h) : T f = T₀ f := by simp [T,T₀,S,ne,sr]
  have highT {y : Fin n} (pure : Strict T (!T r) y) (f : Face G) (yf : y ∈ f.val) :
      6*k < height P r (corner f) := by
    by_contra bad
    exact clash (by simpa [T,bad,sr,tr] using pure f yf)
  have highT₀ {y : Fin n} (pure : Strict T₀ (!T₀ r) y) (f : Face G) (yf : y ∈ f.val) :
      6*k < height P r (corner f) := by
    by_contra bad
    exact clash (by simpa [T₀,bad,t0r] using pure f yf)
  have sameWhite {y : Fin n} (white : P.part y = true) :
      Strict T (!T r) y ↔ Strict T₀ (!T₀ r) y := by
    by_cases yh : y ∈ h.val
    · refine ⟨fun pure => ?_,fun pure => ?_⟩
      · exact (same_mixed_no_rolled_white_on_seed P r reg wedge hHeight noEar yh white (highT pure)).elim
      · exact (same_mixed_no_rolled_white_on_seed P r reg wedge hHeight noEar yh white (highT₀ pure)).elim
    · constructor
      · intro pure f yf
        simpa [←outside (fun eq => yh (eq ▸ yf)),t0r,tr] using pure f yf
      · intro pure f yf
        simpa [outside (fun eq => yh (eq ▸ yf)),tr,t0r] using pure f yf
  have noLost : lostStrictColor P r T₀ T true = ∅ := by
    apply Finset.eq_empty_of_forall_not_mem
    intro y mem
    obtain ⟨_,white,was,missing⟩ := Finset.mem_filter.mp mem
    exact missing ((sameWhite white).mpr was)
  have noNew : lostStrictColor P r T T₀ true = ∅ := by
    apply Finset.eq_empty_of_forall_not_mem
    intro y mem
    obtain ⟨_,white,was,missing⟩ := Finset.mem_filter.mp mem
    exact missing ((sameWhite white).mp was)
  change 0 ≤ charge P T₀ (!T₀ r) at zero
  change -1 ≤ charge P T (!T r) ∧ (s h = !s r → 0 ≤ charge P T (!T r))
  by_cases mark : s h = !s r
  · have shrinks (y : Fin n) (pure : Strict T (!T r) y) : Strict T₀ (!T₀ r) y := by
      intro f yf
      by_cases fh : f = h
      · have bad : s r = !s r := by simpa [T,S,atH,fh,mark,tr] using pure f yf
        exact (clash bad).elim
      · simpa [outside fh,tr,t0r] using pure f yf
    have changeCharge := charge_change_by_lost_strict P r shrinks
    rw [noLost,Finset.card_empty] at changeCharge
    have nonnegative : 0 ≤ charge P T (!T r) := by omega
    exact ⟨by omega,fun _ => nonnegative⟩
  · have root : s h = s r := (by decide : ∀ a b : Bool, a ≠ !b → a = b) _ _ mark
    have grows (y : Fin n) (pure : Strict T₀ (!T₀ r) y) : Strict T (!T r) y := by
      intro f yf
      by_cases fh : f = h
      · simp [T,S,atH,fh,root,tr,hr.symm]
      · simpa [outside fh,tr,t0r] using pure f yf
    have blackAdd : (lostStrictColor P r T T₀ false).card ≤ 1 := by
      apply (Finset.card_le_card (t := {x}) ?_).trans (by simp)
      intro y mem
      obtain ⟨_,black,was,missing⟩ := Finset.mem_filter.mp mem
      have yh : y ∈ h.val := by
        apply Classical.byContradiction
        intro off
        apply missing
        intro f yf
        simpa [outside (fun eq => off (eq ▸ yf)),t0r,tr] using was f yf
      exact Finset.mem_singleton.mpr
        (same_mixed_seed_black_above_ring P r vk two vg vh bg bh gh gHeight hHeight wedge y yh black (highT was))
    have changeCharge := charge_change_by_lost_strict P r grows
    rw [noNew,Finset.card_empty] at changeCharge
    exact ⟨by omega,fun eq => (mark eq).elim⟩

#print axioms same_mixed_seed_rollback_charge

end HeZhang.FacialMap.Sphere.Branch222
