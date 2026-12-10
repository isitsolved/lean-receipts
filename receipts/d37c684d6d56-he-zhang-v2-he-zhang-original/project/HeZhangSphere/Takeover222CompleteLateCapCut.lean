import HeZhangSphere.Takeover222CompleteLateShortWidth

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330
open private white_neighbor_value from HeZhangSphere.Branch222FractionalCutTipValue
open private fourth_impossible from HeZhangSphere.FoldTrace
open private RelayBond.no_one_white_cap from HeZhangSphere.Takeover222CompleteOuterTerminal

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- A cap whose strict white vertices all lie on its rim except
possibly its short white peak still gives a forbidden cut. If that
peak is strict, delete it and the adjacent strict black saddle. -/
theorem RelayBond.no_one_white_cap_with_short_peak
    {A B C : List (List (Fin n))}
    {F : Fin n → ℚ} {ab bt ca : List (Edge G)} {floor : ℕ}
    (bond : RelayBond P r A B C F ab bt ca floor)
    (bin : Binary P F) (unit : ∀ g, occupancyQ P F g = 1)
    {t : Face G} {x v w : Fin n}
    (tSide : bond.shore t = !bond.shore r) (xt : x ∈ t.val)
    (others : ∀ y ∈ t.val, y ≠ x → F y = bond.band+1)
    (whiteV : P.part v = false) (whiteW : P.part w = true)
    (vBand : F v = bond.band) (vt : v ∉ t.val) (wt : w ∉ t.val)
    (ifPure : Strict bond.shore (!bond.shore r) w → Strict bond.shore (!bond.shore r) v)
    (whites : ∀ y, P.part y = true → Strict bond.shore (!bond.shore r) y → y = w ∨ y ∈ t.val) : False := by
  classical
  let s := bond.shore
  by_cases wp : Strict s (!s r) w
  · have vp := ifPure wp
    let S (y : Fin n) := decide (Strict s (!s r) y ∧ y ≠ v ∧ y ≠ w)
    let edges := crossings (G := G) S
    let out := edges.filter (fun d => P.part d.val.1)
    have whiteExit (d : Dart G) (on : d ∈ out) : d.val.1 = x := by
      obtain ⟨hit,color⟩ := Finset.mem_filter.mp on
      obtain ⟨yes,no⟩ := mem_crossings.mp hit
      obtain ⟨nd,_,nw⟩ : Strict s (!s r) d.val.1 ∧ d.val.1 ≠ v ∧ d.val.1 ≠ w := of_decide_eq_true yes
      have rim := (whites _ color nd).resolve_left nw
      have value : F d.val.2 = bond.band := by
        by_cases eq : d.val.2 = v
        · exact eq ▸ vBand
        have other : d.val.2 ≠ w := by
          have black : P.part d.val.2 = false := by simp [P.cross _ _ (adjacent G d),color]
          intro eqW
          simp [eqW,whiteW] at black
        have unmarked : ¬ Strict s (!s r) d.val.2 := fun pu =>
          Bool.noConfusion ((decide_eq_true ⟨pu,eq,other⟩ : S d.val.2 = true).symm.trans no)
        obtain ⟨g,_,_,a,b,_,_⟩ := edge_faces (adjacent G d)
        by_contra off
        exact unmarked (nd g a ▸ bond.strict_of_off_band P r b off)
      have le := (white_neighbor_value P bin color (adjacent G d)).1
      by_contra ne
      linarith [others _ rim ne]
    obtain ⟨a,b,ab',xa,xb⟩ := two_neighbors (List.mem_toFinset.mp t.property) xt
    have marked (y : Fin n) (yt : y ∈ t.val) (yx : y ≠ x) : S y = true := by
      have h := others y yt yx
      have py := tSide ▸ bond.strict_of_off_band P r yt (by linarith)
      exact decide_eq_true ⟨py,fun eq => vt (eq ▸ yt),fun eq => wt (eq ▸ yt)⟩
    have xane : a ≠ x := (unequal G (dartOf G (touch_adj (List.mem_toFinset.mp t.property) xa))).symm
    have xbne : b ≠ x := (unequal G (dartOf G (touch_adj (List.mem_toFinset.mp t.property) xb))).symm
    have aPure := marked a (touch_ends xa).2 xane
    have bPure := marked b (touch_ends xb).2 xbne
    have few : out.card ≤ 1 := Finset.card_le_one.mpr (fun d hd e he => by
      have dx := whiteExit d hd
      have ex := whiteExit e he
      have dNo := (mem_crossings.mp (Finset.mem_filter.mp hd).1).2
      have eNo := (mem_crossings.mp (Finset.mem_filter.mp he).1).2
      have dAdj := dx ▸ adjacent G d
      have eAdj := ex ▸ adjacent G e
      have da : d.val.2 ≠ a := fun h => Bool.noConfusion (aPure.symm.trans (h ▸ dNo))
      have db : d.val.2 ≠ b := fun h => Bool.noConfusion (bPure.symm.trans (h ▸ dNo))
      have ea : e.val.2 ≠ a := fun h => Bool.noConfusion (aPure.symm.trans (h ▸ eNo))
      have eb : e.val.2 ≠ b := fun h => Bool.noConfusion (bPure.symm.trans (h ▸ eNo))
      have same := fourth_impossible (Nat.le_of_eq (G.cubic x))
        (touch_adj (List.mem_toFinset.mp t.property) xa)
        (touch_adj (List.mem_toFinset.mp t.property) xb)
        dAdj eAdj ab' da.symm ea.symm db.symm eb.symm
      exact Subtype.ext (Prod.ext (dx.trans ex.symm) same))
    have vw : v ≠ w := fun eq => by simp [eq,whiteW] at whiteV
    have pointwise (y : Fin n) :
        (if S y then spin P y else 0) =
          (if Strict s (!s r) y then spin P y else 0) -
            (if y = v then 1 else 0) + (if y = w then 1 else 0) := by
      by_cases yv : y = v
      · subst y
        simp [S,spin,whiteV,vw]
        rw [if_pos vp]
        norm_num
      · by_cases yw : y = w
        · subst y
          simp [S,spin,whiteW,wp,Ne.symm vw]
        · by_cases pu : Strict s (!s r) y <;> simp [S,pu,yv,yw]
    have previous : (∑ y : Fin n, if Strict s (!s r) y then spin P y else 0) = -charge P s (!s r) := by
      unfold charge
      rw [←Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro y _
      by_cases h : Strict s (!s r) y <;> cases color : P.part y <;> simp [spin,h,color]
    have zero : (∑ y : Fin n, if S y then spin P y else 0) = 0 := by
      simp only [pointwise,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_ite_eq',
        Finset.mem_univ,if_true,previous,bond.balanced,neg_zero]
      have h : charge P s (!s r) = 0 := bond.balanced (!s r)
      rw [h]
      norm_num
    have mass := three_times_mass P S
    rw [zero,mul_zero,←Finset.sum_filter] at mass
    change 0 = ∑ d ∈ edges, spin P d.val.1 at mass
    have val (d : Dart G) : spin P d.val.1 = 1 - 2*(if P.part d.val.1 then 1 else 0) := by
      cases color : P.part d.val.1 <;> simp [spin,color]
    simp_rw [val] at mass
    rw [Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_boole] at mass
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at mass
    change 0 = (edges.card : ℤ) - 2*(out.card : ℤ) at mass
    obtain ⟨g,gr,_,_⟩ := occupied_strict P bond.flat r (by rw [unit]; norm_num)
    have gOutside : S g = false := by
      apply decide_eq_false
      intro h
      exact (by decide : ∀ a : Bool, a ≠ !a) _ (h.1 r gr)
    have width : 3 ≤ edges.card := at_least_three_crossings S ⟨a,aPure⟩ ⟨g,gOutside⟩
    omega
  · exact RelayBond.no_one_white_cap P r bond bin unit tSide xt others (fun y color py =>
      (whites y color py).resolve_left (fun eq => wp (eq ▸ py)))

#print axioms RelayBond.no_one_white_cap_with_short_peak

end HeZhang.FacialMap.Sphere.Branch222
