import HeZhangSphere.Branch330IntegerWindow
import HeZhangSphere.Takeover330IntegerLowLayer

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600 Seam
open private corner_zero from HeZhangSphere.Branch330Fraction
variable {n : ℕ} {G : Map n} {P : Bipartition G} {r t : Face G}
variable {A B C : List (List (Fin n))}

/-- Every balanced crossing strictly below the saddle retains a B face
of the cutoff layer. The last incoming band uses the actual B-cap
baseline when the A peak is outside. -/
theorem PureIntegerCapped.lower_keeps_B {d : PureIntegerRoute P r t A B}
    (p : PureIntegerCapped d)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (sep : ¬Disk.AdjacentSquares G)
    (saddle : 2 ≤ arity P r t) (none : ∀ v, ¬Critical P r (center v))
    {s : Face G → Bool} (closed : p.path.Closed s)
    (ct : ConnectedSide (fun g => s g = true)) (cf : ConnectedSide (fun g => s g = false))
    (zero : charge P s true = 0)
    {i : Fin (d.top+1)} (lower : 6*(i.val+1) < height P r (corner t))
    (outT : s (tail d.orientation (p.path.removed i)) = true)
    (outH : s (head d.orientation (p.path.removed i)) = false) :
    ∃ b : Face G, height P r (corner b) = 6*(i.val+1) ∧ b.val ∈ B ∧ s b = true := by
  classical
  by_contra missed
  push_neg at missed
  have shape := p.lower_short_of_no_retained_B part ac bc cc qa qb qc ra sq saddle none
    closed lower outT (fun g gh gB => Bool.eq_false_iff.mpr (missed g gh gB))
  have mod := height_mod P r (corner t)
  simp [phase] at mod
  by_cases last : 6*(i.val+2) = height P r (corner t)
  · have neg := p.last_lower_short_suffix_negative part ac bc cc qa qb qc ra sq sep saddle none
      closed ct cf last outT outH shape
    omega
  · have gap : 6*(i.val+2) < height P r (corner t) := by omega
    obtain ⟨_,_,lo,hi⟩ := p.lower_missed_shores part ac bc cc qa qb qc ra sq none
      closed ct cf gap outT outH
    have neg := pure_integer_short_lower_suffix_negative P r part ac bc cc qa qb qc ra sq
      sep saddle none (by omega : 0 < i.val+1) gap.le lo hi shape
    omega

/-- The root cap omits a C face in the first original layer together
with the B head of the first removed port. -/
theorem PureIntegerCapped.first_cut_omits_C {d : PureIntegerRoute P r t A B}
    (p : PureIntegerCapped d) (part : (A ++ B ++ C).Perm G.faces) (ra : r.val ∈ A)
    {s : Face G → Bool} (closed : p.path.Closed s) (root : s r = false) :
    height P r (corner p.startC) = 6 ∧ p.startC.val ∈ C ∧ s p.startC = false := by
  obtain ⟨e,_,et,eh⟩ := p.start_close
  have step := d.cyclic e
  rw [et,eh,main_class_A_iff.mpr ra] at step
  have cC := (main_class_C_iff part).mp
    ((by decide : ∀ x : ZMod 3, 0 = x+1 → x = 2) _ step)
  have ne : p.startC ≠ r := fun e => (main_C_not_AB part cC).1 (e.symm ▸ ra)
  obtain ⟨w,wr,_,wc,_⟩ := p.startWhite
  have h₁ := height_le_step (P := P) r (MeshStep.radius wr)
  have h₂ := height_le_step (P := P) r (MeshStep.radiusRev wc)
  rw [root_height] at h₁
  have upper : height P r (corner p.startC) ≤ 6 := by
    have hphase : phase P (center w) ≤ 6 := by simp [phase]; split <;> decide
    omega
  have mod := height_mod P r (corner p.startC)
  simp [phase] at mod
  have nz : height P r (corner p.startC) ≠ 0 := fun hz => ne (corner_zero P r hz)
  exact ⟨by omega,cC,(p.root_tied s closed).2.symm.trans root⟩

/-- The first original layer has at most six corners. Its regular
corners inject into the actual boundary edges of the level-one primal
shore, whose length is three times the number of full ears. -/
theorem pure_integer_first_layer_card_le_six
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (sep : ¬Disk.AdjacentSquares G)
    (saddle : 2 ≤ arity P r t) (none : ∀ v, ¬Critical P r (center v)) :
    ((Finset.univ : Finset (Face G)).filter (fun g => height P r (corner g) = 6)).card ≤ 6 := by
  classical
  let F := (Finset.univ : Finset (Face G)).filter (fun g => height P r (corner g) = 6)
  let R (x : Fin n) := decide (1 ≤ level P r x)
  obtain ⟨peaks⟩ := pure_integer_peak_components P r part ac bc cc qa qb qc ra sq saddle none
  obtain ⟨_,_,_,_,_,unique⟩ := no_fractional_integer_kind P r part ac bc cc qa qb qc ra sq none saddle
  have after := pure_integer_saddle_after_first P r part ac bc cc qa qb qc ra sq sep none saddle
  have port (g : ↥F) : ∃ e : Edge G, 0 < load P (layerPotential P r 1) e ∧ tail P e = g.val := by
    have gh := (Finset.mem_filter.mp g.property).2
    have nz : arity P r g.val ≠ 0 := by
      intro zero
      rcases (peaks.vacancies g.val).mp zero with eq|eq|eq
      · rw [eq,root_height] at gh; omega
      · rw [eq] at gh; have := peaks.aAbove; omega
      · rw [eq] at gh; have := peaks.bAbove; omega
    have lt : ¬2 ≤ arity P r g.val := by
      intro h
      rw [unique g.val h] at gh
      omega
    exact (regular_layer_ports P r (by omega) (by simpa using gh)).1.exists
  let f (g : ↥F) : ↥(gateEdges G R) := ⟨(port g).choose, by
    apply (gateEdges_iff _).mpr
    have h := (port g).choose_spec.1
    rw [layer_load] at h
    by_cases a : 1 ≤ level P r (src G (port g).choose) <;>
      by_cases b : 1 ≤ level P r (dst G (port g).choose) <;> simp [R,a,b] at h ⊢⟩
  have inj : Function.Injective f := by
    intro g q eq
    have edgeEq := congrArg Subtype.val eq
    exact Subtype.ext ((port g).choose_spec.2.symm.trans
      ((congrArg (tail P) edgeEq).trans (port q).choose_spec.2))
  have count := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_coe,gateEdges_card_eq] at count
  have mass := full_level_mass P r 1
  change 3 * (-charge P (fun q => decide (6 ≤ height P r (corner q))) true +
    ((fullEars P r 1).card : ℤ)) = (boundaryLength (G := G) R : ℤ) at mass
  rw [full_level_first_charge_zero] at mass
  have ears := fullEars_card_le_two P r sq (h := 1) (by decide)
  change F.card ≤ 6
  omega

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.PureIntegerCapped.lower_keeps_B
#print axioms HeZhang.FacialMap.Sphere.Branch330.PureIntegerCapped.first_cut_omits_C
#print axioms HeZhang.FacialMap.Sphere.Branch330.pure_integer_first_layer_card_le_six
