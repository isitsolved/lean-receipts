import HeZhangSphere.Takeover222CompleteLateWhiteDefectRim
import HeZhangSphere.RelayNight222MiddleBounded

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330
open private ringLost ringWhite ringBlack from HeZhangSphere.RelayNight222MiddleBounded
open private corner_upper_level from HeZhangSphere.Split222RelayBelowCoarea
open private late_white_seed_white_old_crossing from HeZhangSphere.Takeover222CompleteLateWhiteDefectRim

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

open Classical in
private noncomputable def lostStrictColor (s S : Face G → Bool) (col : Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun x => P.part x = col ∧ Strict s (!s r) x ∧ ¬Strict S (!S r) x)

private theorem charge_change_by_lost_strict {s S : Face G → Bool}
    (shrinks : ∀ x, Strict S (!S r) x → Strict s (!s r) x) :
    charge P S (!S r) = charge P s (!s r) -
      ((lostStrictColor P r s S true).card : ℤ) + ((lostStrictColor P r s S false).card : ℤ) := by
  classical
  have expand (x : Fin n) :
      (if Strict s (!s r) x then if P.part x then (1 : ℤ) else -1 else 0) =
      (if Strict S (!S r) x then if P.part x then (1 : ℤ) else -1 else 0) +
      (if x ∈ lostStrictColor P r s S true then (1 : ℤ) else 0) -
      (if x ∈ lostStrictColor P r s S false then (1 : ℤ) else 0) := by
    by_cases new : Strict S (!S r) x
    · simp [lostStrictColor,new,shrinks x new]
    · by_cases old : Strict s (!s r) x <;> cases col : P.part x <;>
        simp [lostStrictColor,new,old,col]
  have eq := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin n)) = Finset.univ)
    (fun x _ => expand x)
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_boole,
    Finset.filter_mem_eq_inter,Finset.univ_inter] at eq
  change charge P s (!s r) = charge P S (!S r) + _ - _ at eq
  omega

private theorem exterior_seed_clear_charge
    {A B C : List (List (Fin n))} {u v w b x : Fin n} {p t q a h : Face G}
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (two : TwoThirds P r q b v a) (hb : b ∈ h.val) (vh : v ∈ h.val)
    (fanAbove : cut.bond.band < cut.F b)
    (hHeight : height P r (corner h) = 6*(level P r v+1)) (reg : arity P r h = 1)
    (wedge : HighWedge P r h x) (hSide : cut.bond.shore h = !cut.bond.shore r)
    {d f : Edge G} (df : d ≠ f) (hd : h ∈ sides d) (hf : h ∈ sides f)
    (both : ∀ z ∈ ({d,f} : Finset (Edge G)), selected P r z ∧ oldEdgeLayer P r z = level P r v+1 ∧
      cut.bond.shore (left G z) ≠ cut.bond.shore (right G z)) :
    let S (g : Face G) := if g = h then cut.bond.shore r else cut.bond.shore g
    0 ≤ charge P S (!S r) := by
  classical
  let s := cut.bond.shore
  let S (g : Face G) := if g = h then s r else s g
  have sr : S r = s r := by simp [S]
  have clash : s r ≠ !s r := by cases s r <;> decide
  have shrink (y : Fin n) (pure : Strict S (!S r) y) : Strict s (!s r) y := by
    intro g yg
    have mark := pure g yg
    by_cases gh : g = h
    · exact (clash (by simpa [S,gh,sr] using mark)).elim
    · simpa [S,gh,sr] using mark
  have onlyWhite : (lostStrictColor P r s S true).card ≤ 1 := by
    have subset : lostStrictColor P r s S true ⊆ {v} := by
      intro y hy
      obtain ⟨_,white,old,notNew⟩ := Finset.mem_filter.mp hy
      have yh : y ∈ h.val := by
        apply Classical.byContradiction
        intro notOn
        apply notNew
        intro g yg
        have gh : g ≠ h := fun eq => notOn (eq ▸ yg)
        have mark : s g = !s r := old g yg
        simpa [S,gh,sr] using mark
      by_contra! ne
      have yv : y ≠ v := by simpa using ne
      obtain ⟨e,ye,eCross,_,_⟩ := late_white_seed_white_old_crossing P r two hHeight vh yh white yv
        reg wedge df hd hf both
      have a := old (left G e) (endpoints_on_face ye (by simp [sides]))
      have b := old (right G e) (endpoints_on_face ye (by simp [sides]))
      exact eCross (a.trans b.symm)
    exact (Finset.card_le_card subset).trans (by simp)
  have oneBlack : 1 ≤ (lostStrictColor P r s S false).card := by
    have notNew : ¬Strict S (!S r) b := by
      intro pure
      exact clash (by simpa [S,sr] using pure h hb)
    have old : Strict s (!s r) b := hSide ▸ cut.bond.strict_of_off_band P r hb (ne_of_gt fanAbove)
    have mem : b ∈ lostStrictColor P r s S false := Finset.mem_filter.mpr ⟨Finset.mem_univ _,two.fan.1,old,notNew⟩
    exact Finset.card_pos.mpr ⟨b,mem⟩
  have eq := charge_change_by_lost_strict P r shrink
  have balanced : charge P s (!s r) = 0 := cut.bond.balanced _
  change 0 ≤ charge P S (!S r)
  omega

private theorem rollback_nonnegative_of_ring_balance {s : Face G → Bool} {k : ℕ}
    (balanced : 0 ≤ charge P s (!s r))
    (pureAt : ∀ x, Strict s (!s r) x → k ≤ level P r x)
    (below : ∀ g : Face G, height P r (corner g) < 6*k → s g = s r)
    (loss : (ringWhite P r s k).card ≤ (ringBlack P r s k).card) :
    let S (g : Face G) := if 6*k < height P r (corner g) then s g else s r
    0 ≤ charge P S (!S r) := by
  classical
  let S (g : Face G) := if 6*k < height P r (corner g) then s g else s r
  have sr : S r = s r := by simp [S,root_height]
  have clash : s r ≠ !s r := by cases s r <;> decide
  let ring (x : Fin n) := ∃ g : Face G, x ∈ g.val ∧ height P r (corner g) = 6*k
  have strictS (x : Fin n) : Strict S (!S r) x ↔ Strict s (!s r) x ∧ ¬ring x := by
    constructor
    · intro mark
      have high (g : Face G) (xg : x ∈ g.val) : 6*k < height P r (corner g) := by
        by_contra h
        exact clash (by simpa [S,h,sr] using mark g xg)
      refine ⟨fun g xg => by simpa [S,high g xg,sr] using mark g xg,?_⟩
      rintro ⟨g,xg,gh⟩
      exact (Nat.ne_of_gt (high g xg)) gh
    · rintro ⟨mark,notRing⟩ g xg
      have high : 6*k < height P r (corner g) := by
        by_contra! le
        rcases le.eq_or_lt with eq | lt
        · exact notRing ⟨g,xg,eq⟩
        · exact clash ((below g lt).symm.trans (mark g xg))
      simp [S,high,sr,mark g xg]
  have lostFor (b : Bool) : lostStrictColor P r s S b =
      Finset.univ.filter (fun x => P.part x = b ∧ level P r x = k ∧ ringLost P r s k x) := by
    ext x
    simp only [lostStrictColor,Finset.mem_filter,Finset.mem_univ,true_and,strictS,ringLost]
    constructor
    · rintro ⟨col,pure,lost⟩
      have on : ring x := Classical.byContradiction fun no => lost ⟨pure,no⟩
      obtain ⟨g,xg,gH⟩ := on
      exact ⟨col,le_antisymm (corner_upper_level P r xg gH.le) (pureAt x pure),pure,g,xg,gH⟩
    · rintro ⟨col,_,pure,g,xg,gH⟩
      exact ⟨col,pure,fun h => h.2 ⟨g,xg,gH⟩⟩
  have eq := charge_change_by_lost_strict P r (fun x pure => ((strictS x).mp pure).1)
  rw [lostFor true,lostFor false] at eq
  change charge P S (!S r) = charge P s (!s r) - ((ringWhite P r s k).card : ℤ) +
    ((ringBlack P r s k).card : ℤ) at eq
  change 0 ≤ charge P S (!S r)
  omega

end HeZhang.FacialMap.Sphere.Branch222
