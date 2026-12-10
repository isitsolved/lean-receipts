import HeZhangSphere.Takeover330IntegerSaddleBPorts
import HeZhangSphere.Takeover330IntegerSaddleInterface
import HeZhangSphere.Takeover330IntegerSaddleComponentCharge
import HeZhangSphere.Takeover330IntegerSaddleTerminal

namespace HeZhang.FacialMap.Sphere.Branch330

open Site Fold Branch600
open scoped Classical BigOperators

variable {n : ℕ} {G : Map n} {P : Bipartition G} {r t : Face G}
variable {A B C : List (List (Fin n))}

/-- Necessary charge and matching constraints on the actual witness
of a balanced cut through the integer saddle section. -/
theorem PureIntegerCapped.saddle_matched_charge_constraints
    {d : PureIntegerRoute P r t A B} (p : PureIntegerCapped d)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (saddle : 2 ≤ arity P r t)
    (none : ∀ v, ¬Critical P r (center v))
    {s : Face G → Bool} (closed : p.path.Closed s)
    (ct : ConnectedSide (fun g => s g = true)) (cf : ConnectedSide (fun g => s g = false))
    {i : Fin (d.top+1)} (atSaddle : 6*(i.val+1) = height P r (corner t))
    (outT : s (tail d.orientation (p.path.removed i)) = true)
    (outH : s (head d.orientation (p.path.removed i)) = false)
    (zero : charge P s true = 0)
    (M : Perfect G) (paired : ∀ v, Strict s true v → Strict s true (M.mate v)) :
    let h := i.val+1
    let RA := saddleStrictComponent P r s h d.peaks.aPeak
    let RB := saddleStrictComponent P r s h d.peaks.bPeak
    let massA := ∑ v : Fin n, if RA v then spin P v else 0
    let massB := ∑ v : Fin n, if RB v then spin P v else 0
    0 ≤ massA ∧ 0 ≤ massB ∧ massA+massB ≤ 2 ∧
      ((i.val < d.top ∧
        2 ≤ (Finset.univ.filter (fun v : Fin n =>
          Strict s true v ∧ P.part v = true ∧ level P r v = h ∧
          Via (fun z => height P r (corner t) < height P r z)
            (center v) (corner d.peaks.bPeak))).card) ∨
       (i = Fin.last d.top ∧ d.exit = t ∧ t ≠ p.endC ∧ s t = true ∧
         s p.endC = true ∧ massA+massB ≤ 1)) := by
  classical
  dsimp only
  have below := (p.saddle_missed_shores part ac bc cc qa qb qc ra sq saddle none
    closed ct cf atSaddle outT outH).1
  have low (g : Face G) (hg : height P r (corner g) < 6*(i.val+1)) : s g = false :=
    below g (atSaddle ▸ hg)
  have aMass := saddle_strict_component_mass d.peaks.aPeak low M paired
  have bMass := saddle_strict_component_mass d.peaks.bPeak low M paired
  have split := d.peaks.saddle_charge_split atSaddle low
  dsimp only at aMass bMass split
  rw [zero] at split
  have ears : (Finset.univ.filter (fun v : Fin n => FullEar P r (i.val+1) v ∧
      Strict s true v)).card ≤ 2 :=
    (Finset.card_le_card (show Finset.univ.filter _ ⊆ fullEars P r (i.val+1) from
      fun _ hv => (mem_fullEars P r).mpr (Finset.mem_filter.mp hv).2.1)).trans
      (fullEars_card_le_two P r sq (by omega))
  refine ⟨by rw [aMass]; positivity,by rw [bMass]; positivity,by omega,?_⟩
  by_cases earlier : i.val < d.top
  · exact .inl ⟨earlier,p.saddle_nonterminal_B_white_mates part ac bc cc qa qb qc ra sq saddle none
      closed ct cf atSaddle earlier outT outH M paired⟩
  · right
    have last : i = Fin.last d.top := Fin.ext (by have := i.isLt; simp; omega)
    subst i
    have endHeight : 6*(d.top+1) = height P r (corner t) := by simpa using atSaddle
    obtain ⟨exit,ne,tKeep,cKeep,wide⟩ :=
      p.saddle_terminal_keeps_cap_and_bounds_ears part ac bc cc qa qb qc ra sq saddle none
        closed endHeight outT outH
    simp only [Fin.val_last] at split ⊢
    exact ⟨True.intro,exit,ne,tKeep,cKeep,by omega⟩

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.PureIntegerCapped.saddle_matched_charge_constraints
