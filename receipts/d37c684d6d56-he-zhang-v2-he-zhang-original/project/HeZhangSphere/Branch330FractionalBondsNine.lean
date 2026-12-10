import HeZhangSphere.Branch330FractionalBondsSix
import HeZhangSphere.Branch222IntegerTerminalNine

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600 Seam Branch411
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

variable {A B C : List (List (Fin n))}
variable (part : (A ++ B ++ C).Perm G.faces)
variable (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
include part ac bc cc

/-- Below an actual fractional splice, only the negative nine-edge
band survives. The restored B peak lies strictly in the old high
shore and both ordinary low ears survive in that old band. -/
theorem fractional_below_only_nine {x : Fin n} {F : Fin n → ℚ}
    (data : FractionalBands P r x F) (full : ∀ e, atVertex x e → load P F e = 1)
    (occ : ∀ g, 0 < occupancyQ P F g) (ra : r.val ∈ A) (sq : r.val.length = 4)
    (separate : ¬Disk.AdjacentSquares G)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun v => !R v))
    {s : Face G → Bool} {j : ℕ} (below : j+1 < level P r x)
    (cut : MissedLevel (G := G) F j s) (yes : ∃ g, s g = true) (no : ∃ g, s g = false)
    (zero : charge P s (!s r) = 0) (many : 2 ≤ shoreCount s (!s r) A)
    (tally : shoreCount s (!s r) A = shoreCount s (!s r) B)
    {p : Face G} (pb : p.val ∈ B) (pr : p ≠ r)
    (slots : ∀ g : Face G, arity P r g = if g = r ∨ g = p then 0 else 1) :
    ∃ (u q : Face G) (m : ℕ) (f : Fin n → ℚ),
      Repaired P r m u f ∧ MissedLevel (G := G) f j s ∧
      6*(j+1) < height P r (corner u) ∧ height P r (corner q) = 6*(j+1) ∧ s q = !s r ∧
      let S := restoreRoot r s q
      BoundaryAt S (level P r) (j+1) ∧ charge P S (!S r) = -1 ∧ S p = !S r ∧
      highShore P r S (j+1) = highShore P r s (j+1) ∧
      boundaryLength (G := G) (highShore P r S (j+1)) = 9 ∧
      (lowWhites P r S (j+1)).card = 2 ∧
      (∀ z ∈ p.val, highShore P r S (j+1) z = true) := by
  classical
  obtain ⟨u,m,f,rep,bd,faces,a,q,b,w,fan,arr,qh,qs,rest⟩ :=
    fractional_below_active_corner P r part ac bc cc data full occ ra sq separate below cut zero many
  let S := restoreRoot r s q
  let h := j+1
  let R := repairedHigh r f s h
  have flat (e : Edge G) (cross : s (left G e) ≠ s (right G e)) :
      f (src G e) = (h : ℚ) ∧ f (dst G e) = (h : ℚ) := by
    simpa only [h,Nat.cast_add,Nat.cast_one] using bd e cross
  obtain ⟨samePer,div⟩ := rep.perimeter P r s h flat
  obtain ⟨big,other,atLeast⟩ := Branch222.high_shores P r sq yes no zero faces
  change largeShore R at big
  change largeShore (fun v => !R v) at other
  change 3 ≤ boundaryLength (G := G) R at atLeast
  have gt : 3 < boundaryLength (G := G) R :=
    lt_of_le_of_ne atLeast (fun e => noThree ⟨R,e.symm,big,other⟩)
  have upper := (fractional_width_below P r data full sq below cut zero).2
  have width : boundaryLength (G := G) (highShore P r s h) = 6 ∨
      boundaryLength (G := G) (highShore P r s h) = 9 := by
    change 3 < boundaryLength (G := G) (repairedHigh r f s h) at gt
    rw [samePer] at gt div
    dsimp [h] at gt div ⊢
    omega
  have lo : 6 ≤ boundaryLength (G := G) (highShore P r s (j+1)) := by
    change 6 ≤ boundaryLength (G := G) (highShore P r s h)
    omega
  obtain ⟨oldCut,peak,same,negative,gain⟩ :=
    fractional_below_restored_negative P r part ac bc cc ra sq separate noThree
      rep bd faces zero tally fan arr qh qs lo pb pr slots
  have sr : S r = s r := by simp [S,restoreRoot]
  have peakOld : S p = !s r := by rw [←sr]; exact peak
  have pq : p ≠ q := by
    intro eq
    rw [eq] at peakOld
    simp [S,restoreRoot] at peakOld
  have pst : s p = !s r := by simpa [S,restoreRoot,pq] using peakOld
  have nine : boundaryLength (G := G) (highShore P r s h) = 9 :=
    width.resolve_left (no_negative_six_fractional_below P r sq separate noThree
      rep bd faces qh qs pr pq peak slots gain)
  have mass := Branch222.original_ear_mass P r oldCut
  have ears : (lowWhites P r S h).card = 2 := by
    rw [negative,same] at mass
    change (boundaryLength (G := G) (highShore P r s h) : ℤ) =
      3*((lowWhites P r S h).card - (-1 : ℤ)) at mass
    rw [nine] at mass
    omega
  have above := repaired_peak_above P r rep pr (by simp [slots] : arity P r p = 0) ((faces p).mp pst)
  have pFull (z : Fin n) (zp : z ∈ p.val) : highShore P r S h z = true := by
    have zd := above z zp
    exact decide_eq_true ⟨zd,peak ▸ strict_off_level oldCut zd.ne' zp⟩
  have late : 6*h < height P r (corner u) := by
    apply lt_of_not_ge
    intro endBefore
    have inv := (rep.invariants P r).2.1
    obtain ⟨z,zq,zh⟩ := (faces q).mp qs
    have br := exceptional_high_is_outgoing_fan P r rep qh zq zh
    have lr := height_of_radius P r br.2.1
    have hi := fan_black_high P r br z zq br.1
    simp [phase,br.1,qh] at lr
    have levelZ : level P r z = h := by unfold level; omega
    have val := inv z (by omega)
    have gt := (of_decide_eq_true zh).1
    rw [val,Branch411.initial,levelZ] at gt
    exact (lt_irrefl _ gt)
  exact ⟨u,q,m,f,rep,bd,late,qh,qs,oldCut,negative,peak,same,same.symm ▸ nine,ears,pFull⟩

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.fractional_below_only_nine
