import HeZhangSphere.Parallel222DoubleUpper
import HeZhangSphere.Branch600Closure

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600 Branch330
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

set_option maxHeartbeats 600000 in
/-- At the band immediately before the first inward move, the old
white gates inject into the one surviving ray. The new white gate
cannot coexist with any old gate. -/
theorem no_balanced_inward_bridge (sq : r.val.length = 4)
    {q t : Face G} (qs : 2 ≤ arity P r q) (ts : 2 ≤ arity P r t) (qt : q ≠ t)
    {h : Fin n → ℚ} (bin : Binary P h) (bands : InwardBands P r h)
    (rootBand : ∀ v, level P r v = 0 → h v = initial P r v)
    {s : Face G → Bool} {K : ℕ}
    (qK : height P r (corner q) ≤ 6*K)
    (start : (∀ x, level P r x = K+1 → h x = initial P r x) ∨
      ∃ p b w, Inward P r t p b w ∧ level P r b = K+1 ∧ level P r w = K+1 ∧
        ∀ x, level P r x = K+1 →
          h x = initial P r x - (if x = b then 1 else 0) - (if x = w then 1 else 0))
    (flat : ∀ e : Edge G, s (left G e) ≠ s (right G e) →
      h (src G e) = (K : ℚ) ∧ h (dst G e) = (K : ℚ))
    (zero : charge P s (!s r) = 0) {v : Fin n} (pure : Strict s (!s r) v) : False := by
  classical
  let mask (x : Fin n) : ℕ := if h x = (K : ℚ) then 1 else 0
  have cut : BoundaryAt s mask 1 := fun e d => by simp [mask,(flat e d).1,(flat e d).2]
  have off {x : Fin n} (hne : h x ≠ (K : ℚ)) {g : Face G} (xg : x ∈ g.val) :
      Strict s (s g) x :=
    strict_off_level cut (show mask x ≠ 1 by simp [mask,hne]) xg
  have hLe (x : Fin n) : h x ≤ (level P r x : ℚ) := by
    rcases bands.range P r x with a|a <;> unfold initial at a <;> linarith
  have small {g : Face G} (gK : height P r (corner g) ≤ 6*K) : s g = s r := by
    by_cases gr : g = r
    · exact congrArg s gr
    obtain ⟨x,xg,lt⟩ := lower_incident_center P r gr
    have root := short_path_root_side_of_low P r (s := s) (k := K)
      (fun y yK _ yg => off (show h y ≠ (K : ℚ) from
        (lt_of_le_of_lt (hLe y) (by exact_mod_cast yK)).ne) yg)
      (height_path P r (center x)) (by omega : height P r (center x) < 6*K)
    exact root g xg
  have tallWhite {w : Fin n} (white : P.part w = true)
      (old : level P r w = K) (wp : Strict s (!s r) w) (g : Face G) (wg : w ∈ g.val) :
      height P r (corner g) = 6*(K+1) := by
    have gt : ¬height P r (corner g) ≤ 6*K := by
      intro le
      have eq := (small le).symm.trans (wp g wg)
      cases sr : s r <;> simp [sr] at eq
    have rad := height_of_radius P r wg
    have wm := height_mod P r (center w)
    simp [phase,white] at wm rad
    unfold level at old
    omega
  obtain ⟨zq,zqw⟩ := saddle_has_wedge P r qs
  obtain ⟨zt,ztw⟩ := saddle_has_wedge P r ts
  obtain ⟨a,ar,ab,stopQ⟩ := saddle_wedge_on_terminal_arm P r qs zqw
  obtain ⟨b,br,bb,stopT⟩ := saddle_wedge_on_terminal_arm P r ts ztw
  have ne : a ≠ b := fun eq => qt (terminal_unique P r stopQ (eq.symm ▸ stopT)).1
  let B := (r.val.filter (fun x => !P.part x)).toFinset
  have cardB : B.card = 2 := by
    have wh := face_whites P r
    have sum := (List.filter_append_perm P.part r.val).length_eq
    simp only [List.length_append] at sum
    rw [show B.card = (r.val.filter (fun x => !P.part x)).length from
      List.toFinset_card_of_nodup ((G.facial _ (List.mem_toFinset.mp r.property)).1.filter _)]
    omega
  have pair : ({a,b} : Finset _) = B := by
    apply Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_pair ne,cardB])
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl
    · simp [B,ar,ab]
    · simp [B,br,bb]
  have onlyRay {o i x} (live : Arm P r o K i x) : o = b := by
    have base := live.base_fan P r
    have mem : o ∈ B := by simp [B,base.2.1,base.1]
    rw [←pair] at mem
    simp only [Finset.mem_insert,Finset.mem_singleton] at mem
    refine mem.resolve_left ?_
    intro eq
    subst o
    obtain ⟨j,p,u,prior,arrival,dead⟩ := stopQ
    have cap := arm_before_terminal P r prior arrival dead live
    have ht := arm_height P r prior
    have rise := arrival.unitRise
    omega
  let R := pureShore s (!s r)
  let D := crossings (G := G) R
  let W := D.filter (fun d => P.part d.val.1)
  have gate (d : ↥W) : h d.val.val.1 = (K : ℚ) ∧ h d.val.val.2 = (K : ℚ) ∧
      (level P r d.val.val.1 = K ∨ level P r d.val.val.1 = K+1) := by
    obtain ⟨mem,white⟩ := Finset.mem_filter.mp d.property
    obtain ⟨inside,outside⟩ := mem_crossings.mp mem
    have source : Strict s (!s r) d.val.val.1 := of_decide_eq_true inside
    have adj := adjacent G d.val
    obtain ⟨g,_,_,wg,xg,_⟩ := edge_faces adj
    have target : h d.val.val.2 = (K : ℚ) := by
      by_contra nd
      have yes : R d.val.val.2 = true := decide_eq_true (source g wg ▸ off nd xg)
      simp [yes] at outside
    let e := undirected d.val
    have loadEq : load P h e = h d.val.val.2 - h d.val.val.1 := by
      unfold load src dst e
      rw [edge_pair]
      unfold edge
      split <;> simp [white,P.cross _ _ adj]
    have nn : 0 ≤ load P h e := by rcases bin e with l|l <;> simp [l]
    rw [loadEq,target] at nn
    have sv : h d.val.val.1 = (K : ℚ) := by
      apply le_antisymm (by linarith) (le_of_not_gt ?_)
      intro low
      have eq := (inward_bands_low_shore P r bands rootBand flat low g wg).symm.trans (source g wg)
      cases sr : s r <;> simp [sr] at eq
    refine ⟨sv,target,?_⟩
    rcases bands.range P r d.val.val.1 with val|val <;> rw [sv,initial] at val
    · left
      exact_mod_cast val.symm
    · right
      exact_mod_cast (show (level P r d.val.val.1 : ℚ) = (K : ℚ)+1 by linarith)
  have pureSource (d : ↥W) : Strict s (!s r) d.val.val.1 :=
    of_decide_eq_true (mem_crossings.mp (Finset.mem_filter.mp d.property).1).1
  have impureTarget (d : ↥W) : ¬Strict s (!s r) d.val.val.2 := by
    intro yes
    have eq : R d.val.val.2 = true := decide_eq_true yes
    have no := (mem_crossings.mp (Finset.mem_filter.mp d.property).1).2
    simp [eq] at no
  have ordinary (d : ↥W) (wl : level P r d.val.val.1 = K)
      (xl : level P r d.val.val.2 = K) : Ear P r K b d.val.val.1 ∧
      ∃ i, Arm P r b K i d.val.val.2 ∧ d.val.val.1 ∉ i.val := by
    have white := (Finset.mem_filter.mp d.property).2
    have adj := G.symmetric _ _ (adjacent G d.val)
    have black : P.part d.val.val.2 = false := by
      have c := P.cross _ _ adj
      cases color : P.part d.val.val.2
      · rfl
      · simp [color,white] at c
    obtain ⟨i,xi,ih⟩ := black_has_low_corner P r black
    have hm := height_mod P r (corner i)
    simp only [phase] at hm
    have iK : height P r (corner i) = 6*K := by unfold level at xl; omega
    have wi : d.val.val.1 ∉ i.val := fun atI => by
      have tall := tallWhite white wl (pureSource d) i atI
      omega
    have fan : Fan P r i d.val.val.2 := ⟨black,xi,fun g xg gi => by
      rw [iK]
      have tall := tallWhite white wl (pureSource d) g (other_corners_shared adj xi wi xg gi)
      omega⟩
    obtain ⟨o,j,trace,hj⟩ := every_fan_on_arm P r fan
    have jK : j = K := by omega
    subst j
    obtain rfl : o = b := onlyRay trace
    exact ⟨⟨i,_,trace,adj,wi⟩,i,trace,wi⟩
  have sameOrdinary {d e : ↥W} (di : Ear P r K b d.val.val.1)
      (ei : Ear P r K b e.val.val.1)
      (dt : ∃ i, Arm P r b K i d.val.val.2)
      (et : ∃ i, Arm P r b K i e.val.val.2) : d = e := by
    obtain ⟨i,da⟩ := dt
    obtain ⟨j,ea⟩ := et
    exact Subtype.ext (Subtype.ext (Prod.ext (di.unique P r ei) (da.deterministic P r ea).2))
  have one : W.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro d dm e em
    let u : ↥W := ⟨d,dm⟩
    let y : ↥W := ⟨e,em⟩
    have oldTarget (x : ↥W) : level P r x.val.val.2 = K ∨ level P r x.val.val.2 = K+1 := by
      rcases bands.range P r x.val.val.2 with val|val <;> rw [(gate x).2.1,initial] at val
      · left
        exact_mod_cast val.symm
      · right
        exact_mod_cast (show (level P r x.val.val.2 : ℚ) = (K : ℚ)+1 by linarith)
    rcases start with still|⟨p,j,w,mv,jl,wl,values⟩
    · have old {x : Fin n} (atK : h x = (K : ℚ))
          (levelChoice : level P r x = K ∨ level P r x = K+1) : level P r x = K := by
        rcases levelChoice with fixed|next
        · exact fixed
        have eq := still x next
        rw [atK,initial,next,Nat.cast_succ] at eq
        linarith
      obtain ⟨du,di,da,_⟩ := ordinary u (old (gate u).1 (gate u).2.2)
        (old (gate u).2.1 (oldTarget u))
      obtain ⟨eu,ei,ea,_⟩ := ordinary y (old (gate y).1 (gate y).2.2)
        (old (gate y).2.1 (oldTarget y))
      exact congrArg Subtype.val (sameOrdinary du eu ⟨di,da⟩ ⟨ei,ea⟩)
    · have lowered {x : Fin n} (xL : level P r x = K+1) (xH : h x = (K : ℚ)) :
          x = j ∨ x = w := by
        by_contra! no
        have eq : h x = initial P r x := by simpa [no.1,no.2] using values x xL
        rw [xH,initial,xL,Nat.cast_succ] at eq
        linarith
      have flank {x : Fin n} (adj : x ∈ G.neighbors w) (xj : x ≠ j) : h x ≠ (K : ℚ) := by
        have xL := (mv.whiteLegs _ adj xj).trans wl
        intro eq
        rcases lowered xL eq with bad|bad
        · exact xj bad
        · exact (G.simple w).2 (bad ▸ adj)
      have wUniform {g i : Face G} (wg : w ∈ g.val) (wi : w ∈ i.val) : s g = s i := by
        have toTarget {a : Face G} (wa : w ∈ a.val) : s a = s p := by
          obtain ⟨x,ta,tp⟩ := common_edge_at_vertex (List.mem_toFinset.mp a.property)
            (List.mem_toFinset.mp p.property) wa mv.target
          have xj : x ≠ j := fun eq => ((mv.tips P r p).2.mpr rfl).2 (eq ▸ (touch_ends tp).2)
          exact (off (flank (touch_adj (List.mem_toFinset.mp p.property) tp) xj)
            (touch_ends tp).2) a (touch_ends ta).2
        exact (toTarget wg).trans (toTarget wi).symm
      have oldGate (x : ↥W) (xs : level P r x.val.val.1 = K) :
          Ear P r K b x.val.val.1 ∧ ∃ i, Arm P r b K i x.val.val.2 := by
        have xd : level P r x.val.val.2 = K := by
          rcases oldTarget x with fixed|next
          · exact fixed
          exfalso
          have white := (Finset.mem_filter.mp x.property).2
          have adj := G.symmetric _ _ (adjacent G x.val)
          have black : P.part x.val.val.2 = false := by
            have c := P.cross _ _ adj
            cases color : P.part x.val.val.2
            · rfl
            · simp [color,white] at c
          have xj : x.val.val.2 = j := (lowered next (gate x).2.1).resolve_right
            (fun eq => by rw [eq,mv.white] at black; contradiction)
          have jx : x.val.val.1 ∈ G.neighbors j := xj ▸ adj
          have xw : x.val.val.1 ≠ w := by intro eq; rw [eq,wl] at xs; omega
          have xt := (touch_ends (Branch411.external_touch mv.start.onFace mv.across
            ((mv.tips P r t).1.mpr rfl).2 jx xw)).2
          obtain ⟨g,jg,xg,wg⟩ := neighbours_face jx mv.across
          have wp : Strict s (!s r) w := fun i wi => (wUniform wi wg).trans (pureSource x g xg)
          exact impureTarget x (xj ▸ (show Strict s (!s r) j from fun i ji => by
            by_cases wi : w ∈ i.val
            · exact wp i wi
            · have it := (mv.tips P r i).1.mp ⟨ji,wi⟩
              exact it ▸ pureSource x t xt))
        obtain ⟨ear,i,arm,_⟩ := ordinary x xs xd
        exact ⟨ear,i,arm⟩
      have newGate (x : ↥W) (xs : level P r x.val.val.1 = K+1) :
          x.val.val.1 = w ∧ x.val.val.2 = j := by
        have white := (Finset.mem_filter.mp x.property).2
        have ww := (lowered xs (gate x).1).resolve_left
          (fun eq => by rw [eq,mv.start.black] at white; contradiction)
        refine ⟨ww,?_⟩
        by_contra neq
        exact flank (ww ▸ adjacent G x.val) neq (gate x).2.1
      have incompatible (x y : ↥W) (xs : level P r x.val.val.1 = K)
          (ys : level P r y.val.val.1 = K+1) : False := by
        obtain ⟨ear,_⟩ := oldGate x xs
        obtain ⟨yw,yj⟩ := newGate y ys
        have wPure : Strict s (!s r) w := yw ▸ pureSource y
        have hit := collision P r stopT ear (Track.start ts mv.start) mv wl (pureSource x) wPure
        exact impureTarget y (yj ▸ hit.2.2)
      rcases (gate u).2.2 with hu|hu <;> rcases (gate y).2.2 with hy|hy
      · obtain ⟨ue,ut⟩ := oldGate u hu
        obtain ⟨ye,yt⟩ := oldGate y hy
        exact congrArg Subtype.val (sameOrdinary ue ye ut yt)
      · exact False.elim (incompatible u y hu hy)
      · exact False.elim (incompatible y u hy hu)
      · obtain ⟨uw,uj⟩ := newGate u hu
        obtain ⟨yw,yj⟩ := newGate y hy
        exact Subtype.ext (Prod.ext (uw.trans yw.symm) (uj.trans yj.symm))
  have mass := three_times_mass P R
  have val : (∑ x : Fin n, if R x then spin P x else 0) = -charge P s (!s r) := by
    unfold charge
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro x _
    by_cases m : Strict s (!s r) x <;> cases c : P.part x <;> simp [R,pureShore,spin,m,c]
  rw [val,zero,neg_zero,mul_zero,←Finset.sum_filter] at mass
  change 0 = ∑ d ∈ D, spin P d.val.1 at mass
  have per (d : Dart G) : spin P d.val.1 = 1 - 2*(if P.part d.val.1 then 1 else 0) := by
    cases c : P.part d.val.1 <;> simp [spin,c]
  simp_rw [per] at mass
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_boole] at mass
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at mass
  change 0 = (D.card : ℤ) - 2*(W.card : ℤ) at mass
  obtain ⟨u,ur⟩ := List.exists_mem_of_length_pos (show 0 < r.val.length by omega)
  have notPure : ¬Strict s (!s r) u := by
    intro p
    have eq := p r ur
    cases sr : s r <;> simp [sr] at eq
  have lower := at_least_three_crossings (G := G) R ⟨v,decide_eq_true pure⟩ ⟨u,decide_eq_false notPure⟩
  change 3 ≤ D.card at lower
  omega

#print axioms no_balanced_inward_bridge
end HeZhang.FacialMap.Sphere.Branch222
