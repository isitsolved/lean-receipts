import HeZhangSphere.Split330IntegerHighCap

namespace HeZhang.FacialMap.Sphere.Branch330

open Site Fold Branch600
open private BoundaryFree shore_of_clear_path clear_path from HeZhangSphere.Split330IntegerHighShore
open private repaired_natural from HeZhangSphere.Split330IntegerHighComponent

variable {n : ℕ} {G : Map n} {P : Bipartition G} {r t : Face G}
variable {A B C : List (List (Fin n))}

theorem PureIntegerCapped.saddle_missed_values {d : PureIntegerRoute P r t A B}
    (p : PureIntegerCapped d) {s : Face G → Bool} (closed : p.path.Closed s)
    (ct : ConnectedSide (fun g => s g = true)) (cf : ConnectedSide (fun g => s g = false))
    {i : Fin (d.top+1)} (atSaddle : 6*(i.val+1) = height P r (corner t))
    (outT : s (tail d.orientation (p.path.removed i)) = true)
    (outH : s (head d.orientation (p.path.removed i)) = false) :
    ∀ (e : Edge G), BondEdge s e → ∀ v, atVertex v e →
      d.f v = i.val ∨ d.f v = (i.val+1 : ℕ) := by
  have sections (j : Fin (d.top+1)) :
      0 < load P (integerSection d.f (j.val+1)) (p.path.removed j) := by
    rw [p.sameRemoved]
    exact (d.route.port j).2.2
  have levels := p.path.missed_port_levels d.compatible d.binary (repaired_natural d (by omega))
    sections closed ct cf outT outH
  intro e hit v incident
  exact incident.elim (fun eq => eq.symm ▸ (levels e hit).1)
    (fun eq => eq.symm ▸ (levels e hit).2)

/-- At the saddle section, all lower faces are on the root shore.
Every B-component face strictly above the section is on the peak shore. -/
theorem PureIntegerCapped.saddle_missed_shores {d : PureIntegerRoute P r t A B}
    (p : PureIntegerCapped d)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (saddle : 2 ≤ arity P r t)
    (none : ∀ v, ¬Critical P r (center v))
    {s : Face G → Bool} (closed : p.path.Closed s)
    (ct : ConnectedSide (fun g => s g = true)) (cf : ConnectedSide (fun g => s g = false))
    {i : Fin (d.top+1)} (atSaddle : 6*(i.val+1) = height P r (corner t))
    (outT : s (tail d.orientation (p.path.removed i)) = true)
    (outH : s (head d.orientation (p.path.removed i)) = false) :
    (∀ g, height P r (corner g) < height P r (corner t) → s g = false) ∧
    (∀ g, Via (fun z => height P r (corner t) < height P r z) (corner g) (corner d.peaks.bPeak) →
      s g = true) := by
  obtain ⟨_,_,_,_,_,_,_,_,ranks⟩ :=
    d.saddle_missed_ports p.path p.sameRemoved closed ct cf atSaddle outT outH
  have rootF : s r = false := by
    cases sr : s r
    · rfl
    · exact (Bool.false_ne_true (outH.symm.trans (p.path.follow s closed (p.path.from_root i) sr))).elim
  have peakT := p.path.follow s closed (p.path.to_peak i) outT
  constructor
  · intro g gh
    have gm := height_mod P r (corner g)
    simp [phase] at gm
    have gLow : height P r (corner g) < 6*i.val+2 := by omega
    have rLow : height P r (corner r) < 6*i.val+2 := by rw [root_height]; omega
    have safe (z : Site G) (low : height P r z < 6*i.val+2) : BoundaryFree s z := by
      cases z with
      | corner _ => trivial
      | center v =>
        intro e ve hit
        have rank := (ranks e hit v ve).1
        have mod := height_mod P r (center v)
        unfold level at rank
        cases co : P.part v <;> simp [phase,co] at mod <;> omega
    exact (shore_of_clear_path (clear_path (spoke_low_connected P r gLow rLow) safe)).trans rootF
  · intro g path
    let D (z : Site G) := height P r (corner t) < height P r z
    have safe (z : Site G) (toB : Via D z (corner d.peaks.bPeak))
        (high : 6*(i.val+1)+4 < height P r z) : BoundaryFree s z := by
      cases z with
      | corner _ => trivial
      | center v =>
        intro e ve hit
        have fixed := d.peaks.inward_fixed_on_B_component P r part ac bc cc qa qb qc ra sq
          saddle none d.uses d.fixed toB
        have band := p.saddle_missed_values closed ct cf atSaddle outT outH e hit v ve
        rw [fixed,initial] at band
        have upper : level P r v ≤ i.val+1 := by
          rcases band with eq|eq
          · have h : level P r v = i.val := by exact_mod_cast eq
            omega
          · have h : level P r v = i.val+1 := by exact_mod_cast eq
            omega
        have mod := height_mod P r (center v)
        unfold level at upper
        cases co : P.part v <;> simp [phase,co] at mod <;> omega
    let K := 6*(i.val+1)+4
    have gm := height_mod P r (corner g)
    simp [phase] at gm
    have gh : D (corner g) := path.1
    have gHi : K < height P r (corner g) := by unfold D at gh; unfold K; omega
    obtain ⟨q,qr,qPeak,_,up⟩ := via_up_to_positive_integer_peak P r
      (no_fractional_center_peak P r part ac bc cc qa qb qc ra sq none) gHi
    have weaken {z : Site G} (hi : K < height P r z) : D z := by
      unfold K at hi
      unfold D
      omega
    have upD : Via D (corner g) (corner q) :=
      ⟨weaken up.1,up.2.mono (fun _ _ e => ⟨e.1,weaken e.2.1,weaken e.2.2⟩)⟩
    let E (z : Site G) := K < height P r z ∧ Via D z (corner d.peaks.bPeak)
    have lift {z : Site G} (walk : Relation.ReflTransGen
        (fun u v => Spoke u v ∧ K < height P r u ∧ K < height P r v) (corner g) z) :
        Relation.ReflTransGen (fun u v => Spoke u v ∧ E u ∧ E v) (corner g) z := by
      induction walk with
      | refl => exact .refl
      | @tail b c _ arc ih =>
        have back : Via D b (corner g) := via_symm ⟨path.1,ih.mono
          (fun _ _ e => ⟨e.1,e.2.1.2.1,e.2.2.2.1⟩)⟩
        have prev : Via D b (corner d.peaks.bPeak) := ⟨back.1,back.2.trans path.2⟩
        have step : Via D c b :=
          via_symm ⟨weaken arc.2.1,.single ⟨arc.1,weaken arc.2.1,weaken arc.2.2⟩⟩
        exact ih.tail ⟨arc.1,⟨arc.2.1,prev⟩,⟨arc.2.2,⟨step.1,step.2.trans prev.2⟩⟩⟩
    have pathBoth : Via E (corner g) (corner q) := ⟨⟨gHi,path⟩,lift up.2⟩
    have eq : q = d.peaks.bPeak := by
      rcases ((d.peaks.vacancies q).mp qPeak).resolve_left qr with eq|eq
      · have backwards := via_symm upD
        exact (d.peaks.separate (eq ▸ (show Via D (corner q) (corner d.peaks.bPeak) from
          ⟨backwards.1,backwards.2.trans path.2⟩))).elim
      · exact eq
    exact (shore_of_clear_path (clear_path pathBoth (fun z hz => safe z hz.2 hz.1))).trans
      (congrArg s eq |>.trans peakT)

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.PureIntegerCapped.saddle_missed_values
#print axioms HeZhang.FacialMap.Sphere.Branch330.PureIntegerCapped.saddle_missed_shores
