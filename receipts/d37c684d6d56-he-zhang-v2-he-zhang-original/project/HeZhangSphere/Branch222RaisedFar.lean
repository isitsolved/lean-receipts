import HeZhangSphere.Branch222FractionalCutRays
import HeZhangSphere.Parallel222SingleFractionRaisedShore

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch330
open Branch600 (initial occupancyQ)
open scoped Classical
open private root_below_ray_tip from HeZhangSphere.Parallel222SingleFractionUpperThird
open private low_of_fan from HeZhangSphere.Branch222FractionalCutRays
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- The high black anchor must be matched to a white vertex on the
exceptional terminal face. Returning that face to the root shore loses
exactly one strict black vertex and at least its matched white vertex. -/
theorem raised_far_rollback_charge {u i j o : Face G} {F : Fin n → ℚ}
    (data : TracedCommonBands P r u i j F) (c : Face G → ZMod 3)
    (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e)) (ij : c i ≠ c j)
    {b w : Fin n} (two : TwoThirds P r u b w o) (lb : level P r b = height P r (corner u)/6)
    (raised : ∀ v, level P r v = height P r (corner u)/6 →
      F v = initial P r v + if v = b then 1 else 0)
    (unit : ∀ g, occupancyQ P F g = 1) {s : Face G → Bool} (far : s u = !s r)
    (cut : ∀ e : Edge G, s (left G e) ≠ s (right G e) →
      F (src G e) = ((height P r (corner u)/6 : ℕ) : ℚ) ∧
      F (dst G e) = ((height P r (corner u)/6 : ℕ) : ℚ))
    (zero : charge P s (!s r) = 0) (M : Perfect G)
    (preserves : ∀ s' x, Strict s s' x → Strict s s' (M.mate x)) :
    let S (q : Face G) := if q = u then s r else s q
    M.mate b ∈ u.val ∧ M.mate b ≠ w ∧ charge P S (!S r) ≤ 0 ∧
      (charge P S (!S r) = 1 - ((Finset.univ.filter
        (fun x : Fin n => x ∈ u.val ∧ Strict s (!s r) x ∧ P.part x = true)).card : ℤ)) ∧
      (∀ x, Strict S (!S r) x → ¬Strict S (!S r) (M.mate x) →
        P.part x = false ∧ M.mate x ∈ u.val) ∧
      (charge P S (!S r) = 0 → ∀ x, Strict S (!S r) x → Strict S (!S r) (M.mate x)) ∧
      (∀ x, x ∈ u.val → P.part x = false → Strict s (!s r) x → x = b) := by
  classical
  let d := height P r (corner u)/6
  let S (q : Face G) := if q = u then s r else s q
  have ur := two.corner_ne_root P r
  obtain ⟨_,_,anchor,_,rootLow,_⟩ := raised_junction_shore P r data ur c proper ij two.fan.2.1 lb raised unit cut
  have pureB : Strict s (!s r) b := far ▸ anchor
  have pureMate := preserves _ b pureB
  have om : o ≠ u := fun h => two.outside (h ▸ two.opposite)
  have uHeight : height P r (corner u) = 6*d := by
    have mod := height_mod P r (corner u)
    simp only [phase] at mod
    dsimp [d]
    omega
  have ow := rootLow o (by change height P r (corner o) ≤ 6*d; rw [two.low,uHeight]) om
  have mateNot : M.mate b ≠ w := by
    intro eq
    have wrong := ow.symm.trans (pureMate o (eq.symm ▸ two.opposite))
    cases hs : s r <;> simp [hs] at wrong
  have mateIn : M.mate b ∈ u.val := by
    apply Classical.byContradiction
    intro missed
    exact mateNot (next_white_unique two.fan.2.1 (M.adjacent b) two.across missed two.outside)
  have mateWhite : P.part (M.mate b) = true := by simp [P.cross _ _ (M.adjacent b),two.fan.1]
  have uniqueBlack {x : Fin n} (on : x ∈ u.val) (black : P.part x = false) (pure : Strict s (!s r) x) : x = b := by
    have fan : Fan P r u x := ⟨black,on,fun q xq qu => by
      have high : 6*d < height P r (corner q) := by
        apply lt_of_not_ge
        intro le
        have wrong := (rootLow q le qu).symm.trans (pure q xq)
        cases hs : s r <;> simp [hs] at wrong
      have a := height_of_radius P r on
      have z := height_of_radius P r xq
      simp [phase,black,uHeight] at a z
      omega⟩
    exact nonroot_fan_center_unique P r ur fan two.fan
  have rootS : S r = s r := by simp [S]
  have stays (x : Fin n) : Strict S (!S r) x ↔ Strict s (!s r) x ∧ x ∉ u.val := by
    rw [rootS]
    constructor
    · intro hs
      have off : x ∉ u.val := by
        intro xu
        have bad := hs u xu
        cases root : s r <;> simp [S,root] at bad
      exact ⟨fun q xq => by simpa [S,show q ≠ u from fun eq => off (eq ▸ xq)] using hs q xq,off⟩
    · rintro ⟨hs,off⟩ q xq
      simpa [S,show q ≠ u from fun eq => off (eq ▸ xq)] using hs q xq
  let W := Finset.univ.filter (fun x : Fin n => x ∈ u.val ∧ Strict s (!s r) x ∧ P.part x = true)
  have nonempty : W.Nonempty := ⟨M.mate b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,mateIn,pureMate,mateWhite⟩⟩
  have pointwise (x : Fin n) :
      (if Strict s (!s r) x then (if P.part x then (1 : ℤ) else -1) else 0) =
        (if Strict S (!S r) x then (if P.part x then 1 else -1) else 0) +
          (if x ∈ W then 1 else 0) - (if x = b then 1 else 0) := by
    by_cases xb : x = b
    · subst x
      simp [stays,pureB,two.fan.1,W,two.fan.2.1]
    by_cases xu : x ∈ u.val
    · by_cases pure : Strict s (!s r) x
      · have white : P.part x = true := by
          cases col : P.part x
          · exact False.elim (xb (uniqueBlack xu col pure))
          · rfl
        simp [stays,pure,xu,xb,white,W]
      · simp [stays,pure,W,xb]
    · simp [stays,xu,xb,W]
  have eq : charge P s (!s r) = charge P S (!S r) + (W.card : ℤ) - 1 := by
    have whites : (∑ x : Fin n, if x ∈ W then (1 : ℤ) else 0) = W.card := by
      rw [Finset.sum_boole]
      simp
    have anchorCount : (∑ x : Fin n, if x = b then (1 : ℤ) else 0) = 1 := by simp
    calc
      charge P s (!s r) = ∑ x : Fin n,
          ((if Strict S (!S r) x then (if P.part x then (1 : ℤ) else -1) else 0) +
            (if x ∈ W then 1 else 0) - (if x = b then 1 else 0)) := by
        exact Finset.sum_congr rfl (fun x _ => pointwise x)
      _ = _ := by rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,whites,anchorCount]; rfl
  have count : (1 : ℤ) ≤ W.card := by exact_mod_cast Finset.card_pos.mpr nonempty
  have lost {x : Fin n} (pure : Strict S (!S r) x) (missing : ¬Strict S (!S r) (M.mate x)) :
      P.part x = false ∧ M.mate x ∈ u.val := by
    have xp := (stays x).mp pure
    have mp := preserves _ x xp.1
    have mu : M.mate x ∈ u.val := by
      apply Classical.byContradiction
      intro off
      exact missing ((stays _).mpr ⟨mp,off⟩)
    have white : P.part (M.mate x) = true := by
      cases side : P.part (M.mate x)
      · have eqM := uniqueBlack mu side mp
        have same := congrArg M.mate eqM
        rw [M.invol] at same
        exact False.elim (xp.2 (same.symm ▸ mateIn))
      · rfl
    have cross := P.cross _ _ (M.adjacent x)
    cases side : P.part x
    · exact ⟨rfl,mu⟩
    · rw [white,side] at cross
      contradiction
  rw [zero] at eq
  refine ⟨mateIn,mateNot,?_,?_,fun _ => lost,?_,fun _ => uniqueBlack⟩
  · change charge P S (!S r) ≤ 0
    omega
  · change charge P S (!S r) = 1 - (W.card : ℤ)
    omega
  · intro z x pure
    apply Classical.byContradiction
    intro missing
    have one : W.card ≤ 1 := by rw [z] at eq; exact_mod_cast (show (W.card : ℤ) ≤ 1 by omega)
    have inside := lost pure missing
    have mp := preserves _ x ((stays x).mp pure).1
    have col : P.part (M.mate x) = true := by simp [P.cross _ _ (M.adjacent x),inside.1]
    have mem : M.mate x ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ _,inside.2,mp,col⟩
    have eqM := Finset.card_le_one.mp one _ mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,mateIn,pureMate,mateWhite⟩)
    have same := congrArg M.mate eqM
    simp only [M.invol] at same
    exact ((stays x).mp pure).2 (same.symm ▸ two.fan.2.1)

/-- Returning the terminal face to the root shore restores a missed
boundary of the inward pair, even when the raised anchor is on the
nonroot shore. Every newly crossed endpoint is on the old junction
plateau. -/
theorem raised_far_rollback_cut {u i j o : Face G} {F : Fin n → ℚ}
    (data : TracedCommonBands P r u i j F) (c : Face G → ZMod 3)
    (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e)) (ij : c i ≠ c j)
    {b w : Fin n} (two : TwoThirds P r u b w o) (lb : level P r b = height P r (corner u)/6)
    (raised : ∀ v, level P r v = height P r (corner u)/6 →
      F v = initial P r v + if v = b then 1 else 0)
    (unit : ∀ g, occupancyQ P F g = 1) {s : Face G → Bool}
    (cut : ∀ e : Edge G, s (left G e) ≠ s (right G e) →
      F (src G e) = ((height P r (corner u)/6 : ℕ) : ℚ) ∧
      F (dst G e) = ((height P r (corner u)/6 : ℕ) : ℚ)) :
    let d := height P r (corner u)/6
    let S (q : Face G) := if q = u then s r else s q
    ∃ H : Fin n → ℚ, PairBands P r i j H ∧ Binary P H ∧
      (∀ x, level P r x ≤ d → H x = initial P r x) ∧
      (∀ x, d < level P r x → F x = H x) ∧
      (∀ e : Edge G, S (left G e) ≠ S (right G e) →
        H (src G e) = (d : ℚ) ∧ H (dst G e) = (d : ℚ)) ∧
      (∀ x, level P r x < d → ¬Strict s (!s r) x) := by
  classical
  let d := height P r (corner u)/6
  let S (q : Face G) := if q = u then s r else s q
  have ur := two.corner_ne_root P r
  have uHeight : height P r (corner u) = 6*d := by
    have mod := height_mod P r (corner u)
    simp only [phase] at mod
    dsimp [d]
    omega
  have pos : 0 < d := by
    obtain ⟨x,_,small⟩ := lower_incident_center P r ur
    omega
  obtain ⟨z,zVal,_,low,_,_⟩ := raised_junction_shore P r data ur c proper ij two.fan.2.1 lb raised unit cut
  obtain ⟨_,f,H,rep,hist,binH,fixed,lo,hi,_⟩ := data.potentials
  have fLow (x : Fin n) (hx : f x < (d : ℚ)) : Strict s (s r) x := by
    have less : (level P r x : ℚ) < d := by
      rcases rep.range P r x with eq|eq <;> unfold Branch411.initial at eq <;> linarith
    have xl : level P r x < d := by exact_mod_cast less
    apply low x
    have val : (z x : ℚ) < d := by rw [zVal x,lo x xl]; exact hx
    exact_mod_cast val
  obtain ⟨_,a,_,_,_,outside,onlyWhite,blackRoot⟩ := root_below_ray_tip P r rep pos uHeight fLow
  have rootBelow {x : Fin n} (xl : level P r x < d) {q : Face G} (xq : x ∈ q.val) (qu : q ≠ u) : s q = s r := by
    by_cases small : f x < (d : ℚ)
    · exact fLow x small q xq
    have lt : (level P r x : ℚ) < d := by exact_mod_cast xl
    have diff : f x ≠ initial P r x := by unfold initial; linarith
    have up := (rep.range P r x).resolve_left diff
    have level' : level P r x+1 = d := by
      have exact' : (level P r x : ℚ)+1 = d := by
        have le : (level P r x : ℚ)+1 ≤ d := by exact_mod_cast Nat.succ_le_of_lt xl
        unfold Branch411.initial at up
        linarith
      exact_mod_cast exact'
    cases side : P.part x
    · exact blackRoot x side level' diff q xq
    · have same := onlyWhite x side level' diff
      exact outside q (same ▸ xq) qu
  have lowIsNotPure (x : Fin n) (xl : level P r x < d) : ¬Strict s (!s r) x := by
    intro pure
    obtain ⟨L⟩ := Branch600.link_exists (G := G) x
    obtain ⟨j,off⟩ : ∃ j, L.face j ≠ u := by
      by_cases u0 : L.face 0 = u
      · exact ⟨1,fun e => (by decide : (1 : Fin 3) ≠ 0) (L.faces (e.trans u0.symm))⟩
      · exact ⟨0,u0⟩
    have wrong := (rootBelow xl (L.incident j) off).symm.trans (pure _ (L.incident j))
    cases root : s r <;> simp [root] at wrong
  refine ⟨H,hist,binH,fixed,hi,?_,lowIsNotPure⟩
  intro e diff
  change S (left G e) ≠ S (right G e) at diff
  obtain ⟨q,qe,qs⟩ : ∃ q : Face G, q ∈ sides e ∧ S q = !s r := by
    by_cases leftOpp : S (left G e) = !s r
    · exact ⟨left G e,by simp [sides],leftOpp⟩
    refine ⟨right G e,by simp [sides],?_⟩
    exact (by decide : ∀ a b c : Bool, a ≠ b → a ≠ !c → b = !c) _ _ _ diff leftOpp
  have qu : q ≠ u := by
    rintro rfl
    cases root : s r <;> simp [S,root] at qs
  have qs' : s q = !s r := by simpa [S,qu] using qs
  have boundary {x : Fin n} (on : atVertex x e) : H x = (d : ℚ) := by
    have lower : d ≤ level P r x := by
      apply Nat.le_of_not_gt
      intro xl
      have bad := (rootBelow xl (endpoints_on_face on qe) qu).symm.trans qs'
      cases root : s r <;> simp [root] at bad
    by_cases high : d < level P r x
    · have away : u ∉ sides e := by
        intro ue
        have hu := height_of_radius P r (endpoints_on_face on ue)
        have mod := height_mod P r (corner u)
        simp only [phase] at mod
        unfold level at high
        cases col : P.part x <;> simp [phase,col,uHeight] at hu <;> omega
      have ls : left G e ≠ u := fun eq => away (eq ▸ (show left G e ∈ sides e by simp [sides]))
      have rs : right G e ≠ u := fun eq => away (eq ▸ (show right G e ∈ sides e by simp [sides]))
      have cross : s (left G e) ≠ s (right G e) := by simpa [S,ls,rs] using diff
      exact (hi x high).symm.trans (on.elim (· ▸ (cut e cross).1) (· ▸ (cut e cross).2))
    have eq : level P r x = d := by omega
    rw [fixed x eq.le,initial,eq]
  exact ⟨boundary (.inl rfl),boundary (.inr rfl)⟩

/-- A two-thirds rollback has charge zero or negative one. The low
white tip of the terminal face remains incident to the root shore, so
at most two white strict vertices are lost when returning the face. -/
theorem raised_far_charge_interval {u o : Face G} {s : Face G → Bool} {b w : Fin n}
    (two : TwoThirds P r u b w o)
    (low : ∀ x, level P r x < height P r (corner u)/6 → ¬Strict s (!s r) x)
    (formula : let S (q : Face G) := if q = u then s r else s q
      charge P S (!S r) = 1 - ((Finset.univ.filter
        (fun x : Fin n => x ∈ u.val ∧ Strict s (!s r) x ∧ P.part x = true)).card : ℤ)) :
    let S (q : Face G) := if q = u then s r else s q
    (-1 : ℤ) ≤ charge P S (!S r) := by
  obtain ⟨z,zu,below⟩ := lower_incident_center P r (two.corner_ne_root P r)
  have white : P.part z = true := by
    cases co : P.part z
    · exact False.elim ((not_lt_of_ge (fan_black_high P r two.fan z zu co).le) below)
    · rfl
  have mod := height_mod P r (corner u)
  simp only [phase] at mod
  have zl : level P r z < height P r (corner u)/6 := by unfold level; omega
  let W := Finset.univ.filter (fun x : Fin n => x ∈ u.val ∧ Strict s (!s r) x ∧ P.part x = true)
  let U := (u.val.filter P.part).toFinset
  have zU : z ∈ U := by simp [U,zu,white]
  have sub : W ⊆ U.erase z := by
    intro x hx
    obtain ⟨_,xu,pure,xw⟩ := Finset.mem_filter.mp hx
    have ne : x ≠ z := fun eq => low z zl (eq ▸ pure)
    exact Finset.mem_erase.mpr ⟨ne,by simp [U,xu,xw]⟩
  have len := List.toFinset_card_of_nodup ((G.facial _ (List.mem_toFinset.mp u.property)).1.filter P.part)
  have count := face_whites P u
  have size := (G.facial _ (List.mem_toFinset.mp u.property)).2
  have cap := Finset.card_le_card sub
  rw [Finset.card_erase_of_mem zU] at cap
  change U.card = (u.val.filter P.part).length at len
  have bound : (W.card : ℤ) ≤ 2 := by exact_mod_cast (show W.card ≤ 2 by omega)
  change -1 ≤ charge P (fun q => if q = u then s r else s q) !(if r = u then s r else s r)
  rw [formula]
  change -1 ≤ 1 - (W.card : ℤ)
  omega

/-- The only white vertices that can lose strictness when returning the
terminal face are the two neighbors of the anchor along that face. -/
theorem raised_far_lost_whites_touch_anchor {u o : Face G} {s : Face G → Bool} {b w : Fin n}
    (two : TwoThirds P r u b w o)
    (low : ∀ x, level P r x < height P r (corner u)/6 → ¬Strict s (!s r) x)
    {x : Fin n} (xu : x ∈ u.val) (white : P.part x = true) (pure : Strict s (!s r) x) : Touch u.val b x := by
  obtain ⟨z,zu,zw,zlo⟩ := low_of_fan P r two.fan (two.corner_ne_root P r)
  have mod := height_mod P r (corner u)
  simp only [phase] at mod
  have zl : level P r z < height P r (corner u)/6 := by unfold level; omega
  have xz : x ≠ z := fun eq => low z zl (eq ▸ pure)
  let uf := List.mem_toFinset.mp u.property
  obtain ⟨a,d,ad,ta,td⟩ := two_neighbors uf two.fan.2.1
  by_cases xa : x = a
  · exact xa.symm ▸ ta
  by_cases xd : x = d
  · exact xd.symm ▸ td
  have aw : P.part a = true := by simp [P.cross _ _ (touch_adj uf ta),two.fan.1]
  have dw : P.part d = true := by simp [P.cross _ _ (touch_adj uf td),two.fan.1]
  have za : z ≠ a := by
    intro eq
    exact (not_lt_of_ge (fan_neighbor_high P r two.fan zu (touch_adj uf (eq.symm ▸ ta))).le) zlo
  have zd : z ≠ d := by
    intro eq
    exact (not_lt_of_ge (fan_neighbor_high P r two.fan zu (touch_adj uf (eq.symm ▸ td))).le) zlo
  have nd : [x,z,a,d].Nodup := by simp [List.nodup_cons,xz,xa,xd,za,zd,ad]
  have pack := packing_length [x,z,a,d] (u.val.filter P.part) nd
    (by simp [xu,white,zu,zw,(touch_ends ta).2,(touch_ends td).2,aw,dw])
  have size := (G.facial _ uf).2
  have mass := face_whites P u
  simp only [List.length_cons,List.length_nil] at pack
  omega

#print axioms raised_far_rollback_charge
#print axioms raised_far_rollback_cut
#print axioms raised_far_charge_interval
#print axioms raised_far_lost_whites_touch_anchor
end HeZhang.FacialMap.Sphere.Branch222
