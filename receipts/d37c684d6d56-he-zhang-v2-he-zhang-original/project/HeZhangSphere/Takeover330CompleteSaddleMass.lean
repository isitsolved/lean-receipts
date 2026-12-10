import HeZhangSphere.Takeover330CompleteSaddleUpper

namespace HeZhang.FacialMap.Sphere.Branch330

open Site Fold Branch600
open scoped Classical BigOperators

variable {n : ℕ} {G : Map n} {P : Bipartition G} {r t : Face G}
variable {A B C : List (List (Fin n))}

/-- A matched equal-height cutoff has one retained old ear, matched into B.
It has zero A spin, one unit of B spin, and B core charge exactly `-1`. -/
theorem PureIntegerCapped.saddle_exact_matched_mass
    {d : PureIntegerRoute P r t A B} (p : PureIntegerCapped d)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (saddle : 2 ≤ arity P r t)
    (none : ∀ v, ¬Critical P r (center v))
    {s : Face G → Bool} (closed : p.path.Closed s)
    (ct : ConnectedSide (fun g => s g = true)) (cf : ConnectedSide (fun g => s g = false))
    {i : Fin (d.top+1)} (atSaddle : 6*(i.val+1) = height P r (corner t))
    (tailSaddle : tail d.orientation (p.path.removed i) = t)
    (outT : s (tail d.orientation (p.path.removed i)) = true)
    (outH : s (head d.orientation (p.path.removed i)) = false)
    (M : Perfect G) (paired : ∀ v, Strict s true v → Strict s true (M.mate v))
    (zero : charge P s true = 0) :
    let h := i.val+1
    let RA := saddleStrictComponent P r s h d.peaks.aPeak
    let RB := saddleStrictComponent P r s h d.peaks.bPeak
    (∃ v, (∀ w, FullEar P r h w ∧ Strict s true w ↔ w = v) ∧ RB (M.mate v) = true) ∧
      (∑ w : Fin n, if RA w then spin P w else 0) = 0 ∧
      (∑ w : Fin n, if RB w then spin P w else 0) = 1 ∧
      (C.map (faceSaddleBCharge P r t d.peaks.bPeak s)).sum = -1 := by
  classical
  dsimp only
  let h := i.val+1
  let RB := saddleStrictComponent P r s h d.peaks.bPeak
  let E := Finset.univ.filter (fun w : Fin n => FullEar P r h w ∧ Strict s true w)
  obtain ⟨v,ear,pure,mateB⟩ := p.saddle_cut_has_B_matched_ear part ac bc cc qa qb qc ra sq
    saddle none closed ct cf atSaddle outT outH M paired
  obtain ⟨x,y,xy,wx,wy,_⟩ :=
    no_fractional_integer_kind P r part ac bc cc qa qb qc ra sq none saddle
  obtain ⟨u,uEar,uOff⟩ := p.saddle_port_exposes_ear sq xy wx wy atSaddle tailSaddle outH
  have subset : E ⊆ (fullEars P r h).erase u := by
    intro w hw
    obtain ⟨_,we,ws⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_erase.mpr ⟨fun eq => uOff (eq ▸ ws),(mem_fullEars P r).mpr we⟩
  have few := Finset.card_le_card subset
  have uMem : u ∈ fullEars P r h := (mem_fullEars P r).mpr uEar
  rw [Finset.card_erase_of_mem uMem] at few
  have two := fullEars_card_le_two P r sq (h := h) (by unfold h; omega)
  have vMem : v ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ear,pure⟩
  have unique (w : Fin n) : FullEar P r h w ∧ Strict s true w ↔ w = v := by
    refine ⟨fun yes => Finset.card_le_one.mp (show E.card ≤ 1 by omega)
      w (Finset.mem_filter.mpr ⟨Finset.mem_univ _,yes⟩) v vMem,?_⟩
    rintro rfl
    exact ⟨ear,pure⟩
  have hit : RB (M.mate v) = true := by
    have path : Via (fun z => 6*h < height P r z) (center (M.mate v))
        (corner d.peaks.bPeak) := by simpa only [h,atSaddle] using mateB
    exact decide_eq_true ⟨paired v pure,path⟩
  have single : E = {v} := by
    ext w
    simp [E,unique w]
  have pairs : Finset.univ.filter (fun w : Fin n =>
      FullEar P r h w ∧ Strict s true w ∧ RB (M.mate w) = true) = {v} := by
    ext w
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    rw [←and_assoc,unique]
    exact ⟨And.left,fun eq => ⟨eq,eq.symm ▸ hit⟩⟩
  have below (q : Face G) (low : height P r (corner q) < 6*h) : s q = false :=
    (p.saddle_missed_shores part ac bc cc qa qb qc ra sq saddle none closed ct cf
      atSaddle outT outH).1 q (atSaddle ▸ low)
  have bMass := saddle_strict_component_mass d.peaks.bPeak below M paired
  dsimp only at bMass
  change (∑ w : Fin n, if RB w then spin P w else 0) = _ at bMass
  change _ = ((Finset.univ.filter (fun w : Fin n =>
      FullEar P r h w ∧ Strict s true w ∧ RB (M.mate w) = true)).card : ℤ) at bMass
  rw [pairs] at bMass
  norm_num at bMass
  have split := d.peaks.saddle_charge_split atSaddle below
  dsimp only at split
  change charge P s true = (E.card : ℤ) -
    (∑ w : Fin n, if saddleStrictComponent P r s h d.peaks.aPeak w then spin P w else 0) -
    (∑ w : Fin n, if RB w then spin P w else 0) at split
  rw [zero,single,bMass] at split
  norm_num at split
  have sumB := saddle_B_charge_sum P r t d.peaks.bPeak s h cc atSaddle
  change _ = -(∑ w : Fin n, if RB w then spin P w else 0) at sumB
  rw [bMass] at sumB
  refine ⟨⟨v,unique,hit⟩,?_,bMass,sumB⟩
  change (∑ w : Fin n, if saddleStrictComponent P r s h d.peaks.aPeak w then spin P w else 0) = 0
  omega

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.PureIntegerCapped.saddle_exact_matched_mass
