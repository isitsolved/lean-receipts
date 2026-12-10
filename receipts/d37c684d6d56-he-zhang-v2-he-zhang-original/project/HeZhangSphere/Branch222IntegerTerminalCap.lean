import HeZhangSphere.Branch222IntegerTerminalLocal
import HeZhangSphere.Branch222IntegerTerminalGates
import HeZhangSphere.Branch222Small
import HeZhangSphere.Branch222IntegerTerminalMass

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600 Branch411 Seam
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem restored_requires_white {s : Face G → Bool} {q : Face G}
    (zero : charge P s (!s r) = 0) {b : Fin n} (bq : b ∈ q.val)
    (inside : Strict s (!s r) b)
    (nonpos : charge P (fun g => if g = q then s r else s g) (!s r) ≤ 0) :
    ∃ w ∈ q.val, P.part w = true ∧ Strict s (!s r) w := by
  classical
  let S (g : Face G) := if g = q then s r else s g
  let removed (x : Fin n) : ℤ := if x ∈ q.val ∧ Strict s (!s r) x then 1 else 0
  have strict (x : Fin n) : Strict S (!s r) x ↔ Strict s (!s r) x ∧ x ∉ q.val := by
    constructor
    · intro h
      have no : x ∉ q.val := by
        intro xq
        have bad : s r = !s r := by simpa [S] using h q xq
        cases c : s r <;> simp [c] at bad
      exact ⟨fun g xg => by simpa [S,show g ≠ q from fun e => no (e ▸ xg)] using h g xg,no⟩
    · rintro ⟨h,no⟩ g xg
      simpa [S,show g ≠ q from fun e => no (e ▸ xg)] using h g xg
  by_contra! no
  have point (x : Fin n) :
      (if Strict S (!s r) x then if P.part x then (1 : ℤ) else -1 else 0) =
      (if Strict s (!s r) x then if P.part x then (1 : ℤ) else -1 else 0) + removed x := by
    by_cases h : Strict s (!s r) x <;> by_cases m : x ∈ q.val
    · have black : P.part x = false := by
        cases c : P.part x
        · rfl
        · exact False.elim (no x m c h)
      simp [strict,h,m,removed,black]
    all_goals simp [strict,h,m,removed]
  have sum : charge P S (!s r) = charge P s (!s r) + ∑ x, removed x := by
    unfold charge
    simp_rw [point,Finset.sum_add_distrib]
  have lower : (1 : ℤ) ≤ ∑ x, removed x := by
    have h := Finset.single_le_sum (s := (Finset.univ : Finset (Fin n)))
      (show ∀ x ∈ Finset.univ, 0 ≤ removed x by intro x _; unfold removed; split <;> norm_num)
      (Finset.mem_univ b)
    simpa [removed,bq,inside] using h
  change charge P S (!s r) ≤ 0 at nonpos
  omega

theorem terminal_exterior_neighbor {q : Face G} {w : Fin n} (wq : w ∈ q.val) :
    ∃ b ∈ G.neighbors w, b ∉ q.val := by
  classical
  obtain ⟨x,y,xy,tx,ty⟩ := two_neighbors (List.mem_toFinset.mp q.property) wq
  by_contra! all
  have sub : (G.neighbors w).toFinset ⊆ {x,y} := by
    intro b hb
    have adj := List.mem_toFinset.mp hb
    rcases Disk.two_rim_options tx ty xy (Disk.facial_induced adj wq (all b adj)) with rfl|rfl <;> simp
  have sz := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup (G.simple w).1,G.cubic] at sz
  simp [xy] at sz

theorem terminal_two_inward {R : Fin n → Bool} {v a b : Fin n}
    (an : a ∈ G.neighbors v) (bn : b ∈ G.neighbors v) (ab : a ≠ b) (ra : R a = true) (rb : R b = true) :
    2 ≤ Disk.inwardDegree G R v := by
  classical
  unfold Disk.inwardDegree
  have size : 1 < ((G.neighbors v).toFinset.filter (fun x => R x)).card := Finset.one_lt_card.mpr ⟨a,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr an,ra⟩,
    b,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr bn,rb⟩,ab⟩
  exact size

theorem exceptional_white_touches_raised_black {k t f} (rep : Repaired P r k t f) {s j}
    (cut : MissedLevel (G := G) f j s) {q : Face G}
    (qh : height P r (corner q) = 6*(j+1)) (opp : s q = !s r)
    {w b : Fin n} (wq : w ∈ q.val) (white : P.part w = true) (pure : Strict s (!s r) w)
    (fan : Fan P r q b) : b ∈ G.neighbors w := by
  obtain ⟨p,u,z,_,ar,_,_,rootU,_⟩ := rep.exception_band P r cut qh.le opp
  have wz : w ≠ z := by
    rintro rfl
    obtain ⟨g,_,_,ug,zg,_,_⟩ := edge_faces ar.across
    have bad := (rootU g ug).symm.trans (pure g zg)
    cases c : s r <;> simp [c] at bad
  obtain ⟨a,d,ad,ta,td⟩ := two_neighbors (List.mem_toFinset.mp q.property) fan.2.1
  have aq := (touch_ends ta).2
  have dq := (touch_ends td).2
  have ba := touch_adj (List.mem_toFinset.mp q.property) ta
  have bd := touch_adj (List.mem_toFinset.mp q.property) td
  have ac : P.part a = true := by simp [P.cross _ _ ba,fan.1]
  have dc : P.part d = true := by simp [P.cross _ _ bd,fan.1]
  have az : a ≠ z := fun e => (Nat.not_lt_of_ge (fan_neighbor_high P r fan aq ba).le) (e ▸ ar.wedge.2.2.1)
  have dz : d ≠ z := fun e => (Nat.not_lt_of_ge (fan_neighbor_high P r fan dq bd).le) (e ▸ ar.wedge.2.2.1)
  have all : w = a ∨ w = d := by
    by_contra! no
    have bound := packing_length [w,a,d,z] (q.val.filter P.part)
      (by simp [no.1,no.2,wz,ad,az,dz])
      (by simp [wq,white,aq,ac,dq,dc,ar.wedge.1,ar.wedge.2.1])
    have wh := face_whites P q
    have len := (G.facial _ (List.mem_toFinset.mp q.property)).2
    simp only [List.length_cons,List.length_nil] at bound
    omega
  rcases all with rfl|rfl
  · exact G.symmetric _ _ ba
  · exact G.symmetric _ _ bd

/-- A restored balanced cap at the terminal square cannot be a
matchable missed level. The restored square and the two actual pure
centroids of the exceptional face give a six-vertex shore of width at
most four, which contradicts separation. -/
theorem no_restored_balanced_terminal_cap
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (separated : ¬Disk.AdjacentSquares G)
    (size : 20 ≤ n)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun v => !R v))
    {k t f} (rep : Repaired P r k t f) (sd : 2 ≤ arity P r t)
    (unit : ∀ g, occupancyQ P f g = 1) {s j}
    (cut : MissedLevel (G := G) f j s) {p q : Face G} {u z : Fin n}
    (fan : Fan P r p u) (arr : Arrival P r p u q z)
    (qh : height P r (corner q) = 6*(j+1)) (opp : s q = !s r)
    (zero : charge P s (!s r) = 0)
    (restored : charge P (fun g => if g = q then s r else s g) (!s r) = 0)
    (six : boundaryLength (G := G) (highShore P r s (j+1)) = 6) : False := by
  classical
  let S (g : Face G) := if g = q then s r else s g
  have qr : q ≠ r := by rintro rfl; simp [root_height] at qh
  have root : S r = s r := by simp [S,qr.symm]
  have oldCut : BoundaryAt S (level P r) (j+1) := restore_band P r rep cut qh opp
  have zS : charge P S (!S r) = 0 := by simpa [root] using restored
  obtain ⟨tLen,tHeight,_⟩ := restored_balanced_terminal_cap P r part ac bc cc ra sq separated noThree
    rep sd unit cut fan arr qh opp restored six
  have cS := restored_shore_contains_terminal P r part ac bc cc ra rep unit cut fan arr qh opp
  have ts : S t = !S r := by simpa [S,root] using cS
  obtain ⟨v,vt,vHi⟩ := (positive_initial_high_faces P r oldCut
    (repaired_unit_initial_positive P r rep unit) t).mp ts
  let R := pureShore S (!S r)
  have rv : R v = true := decide_eq_true (of_decide_eq_true vHi).2
  have rootOff {x : Fin n} (xr : x ∈ r.val) : R x = false := by
    apply decide_eq_false
    intro no
    have bad := no r xr
    cases c : S r <;> simp [c] at bad
  have rootWhites := face_whites P r
  obtain ⟨x,hx⟩ := List.exists_mem_of_length_pos (show 0 < (r.val.filter P.part).length by omega)
  obtain ⟨xr,white⟩ := List.mem_filter.mp hx
  have lx : level P r x = 0 := by
    have rad := height_of_radius P r xr
    simp [phase,white,root_height] at rad
    unfold level
    omega
  have outside := root_anchor_outside P r sq xr white (low_strict_root P r oldCut (show level P r x < j+1 by omega))
  change 4 < (vertices (fun x => !R x)).card at outside
  have lo := at_least_three_crossings (G := G) R ⟨v,rv⟩ ⟨x,rootOff xr⟩
  obtain ⟨ub,i,par⟩ := pure_four_parity P r sq oldCut zS
  change boundaryLength (G := G) R ≤ 4 at ub
  change boundaryLength (G := G) R = i+i at par
  have four : boundaryLength (G := G) R = 4 := by omega
  have avoid := pure_avoids_root_color P r part ac bc cc ra oldCut zS
  obtain ⟨g,ga,gLen,cap|cap⟩ := Disk.square_cap_of_bicolored_four part ac bc cc separated R four avoid
  · let c := classColor (G := G) A B
    have proper := classColor_proper part ac bc cc
    have tc := saddle_root_color P r c proper sd
    have gc : c g = c r := by simp [c,classColor,ga,ra]
    have vg : v ∈ g.val := by
      apply List.mem_toFinset.mp
      rw [←cap]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rv⟩
    have gt : g = t := around_distinct G c proper vg vt (gc.trans tc.symm)
    subst g
    have inR {a : Fin n} (ha : a ∈ t.val) : R a = true := by
      have m : a ∈ vertices R := cap.symm ▸ List.mem_toFinset.mpr ha
      exact (Finset.mem_filter.mp m).2
    have outR {a : Fin n} (ha : a ∉ t.val) : R a = false := by
      cases h : R a
      · rfl
      · have m : a ∈ vertices R := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
        exact False.elim (ha (List.mem_toFinset.mp (cap ▸ m)))
    obtain ⟨t',b,w',fb,ar,pb,_,last⟩ := exceptional_tip_next P r rep cut qh opp (by omega)
    have eq : t' = t := last tHeight
    subst t'
    obtain ⟨w,wq,ww,pw⟩ := restored_requires_white P r zero fb.2.1 pb (by rw [restored])
    have wb := exceptional_white_touches_raised_black P r rep cut qh opp wq ww pw fb
    obtain ⟨a,wa,aq⟩ := terminal_exterior_neighbor wq
    have same := restored_high_same P r (s := s) qh
    have width : boundaryLength (G := G) (highShore P r S (j+1)) = 6 := by rw [same,six]
    have bound := opposite_charge_bound P r oldCut
    rw [width,zS] at bound
    have ears : 2 ≤ (lowWhites P r S (j+1)).card := by omega
    have ha := exceptional_white_external_high P r sq qr oldCut ears wq ww
      (exceptional_white_level P r rep cut qh opp wq ww pw) pw wa aq
    have ra' : R a = true := decide_eq_true (of_decide_eq_true ha).2
    have qt : q ≠ t := by
      intro e
      rw [e] at qh
      omega
    have colq := Branch411.arrival_color P r c proper fan arr
    have wt : w ∉ t.val := fun wt => qt (around_distinct G c proper wq wt (colq.trans tc.symm))
    have bw : b ≠ w := by rintro rfl; simp [fb.1] at ww
    have nb : R b = false := outR ar.leftNew
    have nw : R w = false := outR wt
    let R₁ := Disk.adjoin R b
    let R₂ := Disk.adjoin R₁ w
    have offW : R₁ w = false := by simp [R₁,Disk.adjoin,nw,bw.symm]
    have adB := Disk.adjoin_perimeter (G := G) R b nb
    have adW := Disk.adjoin_perimeter (G := G) R₁ w offW
    have hdB : 1 ≤ Disk.inwardDegree G R b :=
      Finset.card_pos.mpr ⟨w',Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ar.across,inR ar.wedge.1⟩⟩
    have hdW : 2 ≤ Disk.inwardDegree G R₁ w := terminal_two_inward wb wa (fun e => aq (e ▸ fb.2.1))
      (by simp [R₁,Disk.adjoin]) (by simp [R₁,Disk.adjoin,ra'])
    change boundaryLength (G := G) R₁ + _ = _ at adB
    change boundaryLength (G := G) R₂ + _ = _ at adW
    have short : boundaryLength (G := G) R₂ ≤ 4 := by omega
    have c₀ : (vertices R).card = 4 := by
      rw [cap,List.toFinset_card_of_nodup (G.facial _ (List.mem_toFinset.mp t.property)).1,tLen]
    have c₁ : (vertices R₁).card = (vertices R).card+1 := Disk.adjoin_vertices nb
    have c₂ : (vertices R₂).card = (vertices R₁).card+1 := Disk.adjoin_vertices offW
    have total := Disk.shore_vertex_count R₂
    have l₁ : largeShore R₂ := Disk.large_of_card (by omega)
    have l₂ : largeShore (fun v => !R₂ v) := Disk.large_of_card (by omega)
    have large₁ := l₁
    have large₂ := l₂
    obtain ⟨v₀,_,i₀,_,_⟩ := l₁
    obtain ⟨v₁,_,o₁,_,_⟩ := l₂
    have min := at_least_three_crossings (G := G) R₂ ⟨v₀,i₀⟩ ⟨v₁,by simpa using o₁⟩
    have four' : boundaryLength (G := G) R₂ = 4 := by
      by_contra NE
      exact noThree ⟨R₂,by omega,large₁,large₂⟩
    obtain ⟨m,mlen,endCap|endCap⟩ := Disk.square_cap_of_four_of_separation four'
      (by omega) (by omega) separated noThree
    · rw [endCap,List.toFinset_card_of_nodup (G.facial _ (List.mem_toFinset.mp m.property)).1,mlen] at c₂
      omega
    · rw [endCap,List.toFinset_card_of_nodup (G.facial _ (List.mem_toFinset.mp m.property)).1,mlen] at total
      omega
  · rw [cap,List.toFinset_card_of_nodup (G.facial _ (List.mem_toFinset.mp g.property)).1,gLen] at outside
    omega

theorem isolated_integer_negative_terminal
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (separated : ¬Disk.AdjacentSquares G)
    {t : Face G} (sd : 2 ≤ arity P r t) (unique : ∀ g, 2 ≤ arity P r g → g = t) :
    cfSize G (2*A.length+B.length) ∨
      ∃ (j k : ℕ) (f : Fin n → ℚ) (s : Face G → Bool) (p q : Face G) (u z : Fin n),
        Repaired P r k t f ∧ MissedLevel (G := G) f j s ∧
        6*(j+1) < height P r (corner t) ∧ height P r (corner q) = 6*(j+1) ∧
        Fan P r p u ∧ Arrival P r p u q z ∧ s q = !s r ∧
        (∀ g, occupancyQ P f g = 1) ∧ 2 ≤ Branch330.shoreCount s (!s r) A ∧
        (∀ b, charge P s b = 0) ∧
        let S (g : Face G) := if g = q then s r else s g
        BoundaryAt S (level P r) (j+1) ∧ charge P S (!S r) = -1 ∧
          ((boundaryLength (G := G) (highShore P r S (j+1)) = 6 ∧ (lowWhites P r S (j+1)).card = 1) ∨
           (boundaryLength (G := G) (highShore P r S (j+1)) = 9 ∧ (lowWhites P r S (j+1)).card = 2)) := by
  classical
  by_cases small : n < 20
  · exact Or.inl (below_twenty part ac bc cc qa qb qc small)
  by_cases three : ∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun v => !R v)
  · obtain ⟨R,w,a,b⟩ := three
    exact Or.inl (nontrivial_three_cut part ac bc cc qa qb qc R w a b)
  rcases isolated_late_obstruction P r part ac bc cc qa qb qc ra sq separated sd unique with
    exactBound|⟨j,k,f,s,p,q,u,z,rep,cut,late,qh,fan,arr,opp,unit,many,_,zero,width⟩
  · exact Or.inl exactBound
  let S (g : Face G) := if g = q then s r else s g
  have root : S r = s r := by simp [S]
  have oldCut : BoundaryAt S (level P r) (j+1) := restore_band P r rep cut qh opp
  have same : highShore P r S (j+1) = highShore P r s (j+1) := restored_high_same P r qh
  have lo : 6 ≤ boundaryLength (G := G) (highShore P r s (j+1)) := by omega
  have profile := restored_negative_or_balanced_six P r rep cut qh opp (zero _) sq lo
  change charge P S (!S r) = -1 ∨
    (charge P S (!S r) = 0 ∧ boundaryLength (G := G) (highShore P r S (j+1)) = 6) at profile
  rcases profile with neg|⟨even,six⟩
  · have mass := original_ear_mass P r oldCut
    rw [neg,same] at mass
    refine Or.inr ⟨j,k,f,s,p,q,u,z,rep,cut,late,qh,fan,arr,opp,unit,many,zero,oldCut,neg,?_⟩
    rw [same]
    rcases width with six|nine
    · have ear : (lowWhites P r S (j+1)).card = 1 := by
        rw [six] at mass
        omega
      exact Or.inl ⟨six,ear⟩
    · have ear : (lowWhites P r S (j+1)).card = 2 := by
        rw [nine] at mass
        omega
      exact Or.inr ⟨nine,ear⟩
  · rw [root] at even
    exact False.elim (no_restored_balanced_terminal_cap P r part ac bc cc ra sq separated
      (by omega) three rep sd unit cut fan arr qh opp (zero _) even (same.symm ▸ six))

#print axioms isolated_integer_negative_terminal
#print axioms no_restored_balanced_terminal_cap

end HeZhang.FacialMap.Sphere.Branch222
