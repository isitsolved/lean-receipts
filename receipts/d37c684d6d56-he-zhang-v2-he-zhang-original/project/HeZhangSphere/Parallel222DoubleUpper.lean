import HeZhangSphere.Branch330Inward
import HeZhangSphere.Branch600Bands
import HeZhangSphere.Branch600Four
import HeZhangSphere.Branch222TerminalCut

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600 Branch330
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- Once two distinct integer saddles have stopped the two root rays,
no fan on either ray can occupy an integer band at or above both saddles. -/
theorem no_live_ray_after_two_integer_saddles (sq : r.val.length = 4)
    {q t : Face G} (qs : 2 ≤ arity P r q) (ts : 2 ≤ arity P r t) (qt : q ≠ t)
    {K : ℕ} (qK : height P r (corner q) ≤ 6*K)
    (tK : height P r (corner t) ≤ 6*K)
    {a g v} (live : Arm P r a K g v) : False := by
  classical
  obtain ⟨u,uw⟩ := saddle_has_wedge P r qs
  obtain ⟨w,ww⟩ := saddle_has_wedge P r ts
  obtain ⟨b,br,bb,endQ⟩ := saddle_wedge_on_terminal_arm P r qs uw
  obtain ⟨c,cr,cb,endT⟩ := saddle_wedge_on_terminal_arm P r ts ww
  have diff : b ≠ c := fun h => qt (terminal_unique P r endQ (h.symm ▸ endT)).1
  let B := (r.val.filter (fun x => !P.part x)).toFinset
  have cardB : B.card = 2 := by
    have wh := face_whites P r
    have count := (List.filter_append_perm P.part r.val).length_eq
    simp only [List.length_append] at count
    rw [show B.card = (r.val.filter (fun x => !P.part x)).length from
      List.toFinset_card_of_nodup ((G.facial _ (List.mem_toFinset.mp r.property)).1.filter _)]
    omega
  have sub : ({b,c} : Finset _) ⊆ B := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl
    · simp [B,br,bb]
    · simp [B,cr,cb]
  have eq : ({b,c} : Finset _) = B := Finset.eq_of_subset_of_card_le sub (by
    rw [Finset.card_pair diff,cardB])
  have aB : a ∈ B := by
    have base := live.base_fan P r
    simp [B,base.2.1,base.1]
  rw [←eq] at aB
  simp only [Finset.mem_insert,Finset.mem_singleton] at aB
  have impossible {z s} (finish : ArmEnds P r a s z)
      (late : height P r (corner s) ≤ 6*K) : False := by
    obtain ⟨j,p,b,prior,last,dead⟩ := finish
    have lastH := last.unitRise
    have priorH := arm_height P r prior
    have limit := arm_before_terminal P r prior last dead live
    omega
  rcases aB with rfl|rfl
  · exact impossible endQ qK
  · exact impossible endT tK

private theorem inward_cast {f : Fin n → ℚ} (bands : InwardBands P r f)
    (rootBand : ∀ v, level P r v = 0 → f v = initial P r v) (v) :
    (corrected P r f v : ℚ) = f v := by
  unfold corrected
  split
  · rename_i eq
    exact eq.symm
  · rename_i ne
    have pos : 1 ≤ level P r v := by
      by_contra! h
      exact ne (rootBand v (by omega))
    rw [Nat.cast_sub pos, (bands.range P r v).resolve_left ne]
    rfl

private theorem inward_small_corner {f : Fin n → ℚ} {s : Face G → Bool} {K : ℕ}
    (cut : BoundaryAt s (corrected P r f) K) {g : Face G}
    (low : height P r (corner g) ≤ 6*K) : s g = s r := by
  by_cases gr : g = r
  · rw [gr]
  obtain ⟨v,vg,lt⟩ := lower_incident_center P r gr
  have pure := short_path_root_side_of_low P r (s := s) (k := K)
    (fun x le _ xf => strict_off_level cut (lt_of_le_of_lt (corrected_le P r x) le).ne xf)
    (height_path P r (center v)) (by omega : height P r (center v) < 6*K)
  exact pure g vg

private theorem inward_low_corrected {f : Fin n → ℚ} (bands : InwardBands P r f)
    {s : Face G → Bool} {K : ℕ} (cut : BoundaryAt s (corrected P r f) K)
    {v : Fin n} (low : corrected P r f v < K) : Strict s (s r) v := by
  by_cases old : level P r v < K
  · apply short_path_root_side_of_low P r (s := s) (k := K) (a := center v)
      (fun x le _ xf => strict_off_level cut (lt_of_le_of_lt (corrected_le P r x) le).ne xf)
      (height_path P r (center v))
    unfold level at old
    omega
  have diff : f v ≠ initial P r v := by
    intro h
    simp [corrected,h] at low
    omega
  have atK : level P r v = K := by
    simp [corrected,diff] at low
    omega
  obtain ⟨q,t,b,w,mv,bK,wK,values⟩ :=
    (bands K).resolve_left (fun fixed => diff (fixed v atK))
  have which : v = b ∨ v = w := by
    by_contra! neither
    exact diff (by simpa [neither.1,neither.2] using values v atK)
  obtain ⟨g,_,_,bg,wg,_⟩ := edge_faces mv.across
  have eq := wedge_corners P r mv.start bg
  have hm := height_mod P r (corner q)
  simp only [phase] at hm
  have band := (mv.band P r).1
  have root := inward_small_corner P r cut (g := g) (by omega)
  rcases which with rfl|rfl
  · exact root ▸ strict_off_level cut low.ne (f := g) bg
  · exact root ▸ strict_off_level cut low.ne (f := g) wg

/-- Every centroid below a flat inward threshold belongs to the root
shore. The statement uses the actual rhombus from its original band. -/
theorem inward_bands_low_shore {f : Fin n → ℚ} (bands : InwardBands P r f)
    (rootBand : ∀ v, level P r v = 0 → f v = initial P r v)
    {s : Face G → Bool} {K : ℕ}
    (flat : ∀ e : Edge G, s (left G e) ≠ s (right G e) →
      f (src G e) = (K : ℚ) ∧ f (dst G e) = (K : ℚ))
    {v : Fin n} (low : f v < (K : ℚ)) : Strict s (s r) v := by
  have cut : BoundaryAt s (corrected P r f) K := by
    intro e diff
    have ends := flat e diff
    rw [←inward_cast P r bands rootBand,←inward_cast P r bands rootBand] at ends
    exact_mod_cast ends
  exact inward_low_corrected P r bands cut (by
    have low' : (corrected P r f v : ℚ) < (K : ℚ) := (inward_cast P r bands rootBand v).trans_lt low
    exact_mod_cast low')

/-- An inward-only flat bond at or above both terminal saddles cannot
be balanced with a nonempty pure nonroot shore. Every white boundary
dart would have to be the single internal edge of the band rhombus. -/
theorem no_balanced_upper_inward_cut (sq : r.val.length = 4)
    {q t : Face G} (qs : 2 ≤ arity P r q) (ts : 2 ≤ arity P r t) (qt : q ≠ t)
    {f : Fin n → ℚ} (bin : Binary P f) (bands : InwardBands P r f)
    (rootBand : ∀ v, level P r v = 0 → f v = initial P r v)
    {s : Face G → Bool} {K : ℕ}
    (qK : height P r (corner q) ≤ 6*K) (tK : height P r (corner t) ≤ 6*K)
    (flat : ∀ e : Edge G, s (left G e) ≠ s (right G e) →
      f (src G e) = (K : ℚ) ∧ f (dst G e) = (K : ℚ))
    (zero : charge P s (!s r) = 0) {v : Fin n} (pure : Strict s (!s r) v) : False := by
  classical
  have cut : BoundaryAt s (corrected P r f) K := by
    intro e diff
    have ends := flat e diff
    rw [←inward_cast P r bands rootBand,←inward_cast P r bands rootBand] at ends
    exact_mod_cast ends
  have oldWhiteImpossible {w : Fin n} (white : P.part w = true)
      (atK : level P r w = K) (sw : Strict s (!s r) w) : False := by
    have wh : height P r (center w) = 6*K+4 := by
      have hm := height_mod P r (center w)
      simp [phase,white] at hm
      unfold level at atK
      omega
    have high (g : Face G) (wg : w ∈ g.val) : height P r (corner g) = 6*K+6 := by
      have lo : ¬ height P r (corner g) ≤ 6*K := by
        intro le
        have wrong := (inward_small_corner P r cut le).symm.trans (sw g wg)
        cases sr : s r <;> simp [sr] at wrong
      have rad := height_of_radius P r wg
      simp [phase,white] at rad
      omega
    obtain ⟨a,b,fan,ht,_,_⟩ := fan_of_low_white P r white wh high
    obtain ⟨base,j,arm,heightJ⟩ := every_fan_on_arm P r fan
    have eq : j = K := by omega
    subst j
    exact no_live_ray_after_two_integer_saddles P r sq qs ts qt qK tK arm
  let R := pureShore s (!s r)
  let D := crossings (G := G) R
  let W := D.filter (fun d => P.part d.val.1)
  have gate (d : ↥W) : f d.val.val.1 = (K : ℚ) ∧ f d.val.val.2 = (K : ℚ) ∧
      level P r d.val.val.1 = K+1 := by
    obtain ⟨mem,white⟩ := Finset.mem_filter.mp d.property
    obtain ⟨inside,outside⟩ := mem_crossings.mp mem
    have source := of_decide_eq_true inside
    have adj := adjacent G d.val
    obtain ⟨g,_,_,wg,bg,_⟩ := edge_faces adj
    have target : corrected P r f d.val.val.2 = K := by
      by_contra ne
      have all := source g wg ▸ strict_off_level cut ne (f := g) bg
      have yes : R d.val.val.2 = true := decide_eq_true all
      simp [yes] at outside
    have targetVal : f d.val.val.2 = (K : ℚ) := (inward_cast P r bands rootBand _).symm.trans (by simp [target])
    let e := undirected d.val
    have loadEq : load P f e = f d.val.val.2 - f d.val.val.1 := by
      unfold load src dst e
      rw [edge_pair]
      unfold edge
      split <;> simp [white,P.cross _ _ adj]
    have nn : 0 ≤ load P f e := by rcases bin e with h|h <;> simp [h]
    rw [loadEq,targetVal] at nn
    have sourceVal : f d.val.val.1 = (K : ℚ) := by
      apply le_antisymm (by linarith) (le_of_not_gt ?_)
      intro below
      have eq := (inward_bands_low_shore P r bands rootBand flat below g wg).symm.trans (source g wg)
      cases sr : s r <;> simp [sr] at eq
    have levelW : level P r d.val.val.1 = K+1 := by
      rcases bands.range P r d.val.val.1 with h|h
      · rw [sourceVal,initial] at h
        exact False.elim (oldWhiteImpossible white (by exact_mod_cast h.symm) source)
      · rw [sourceVal,initial] at h
        exact_mod_cast (show (level P r d.val.val.1 : ℚ) = (K : ℚ)+1 by linarith)
    exact ⟨sourceVal,targetVal,levelW⟩
  have one : W.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro d hd e he
    let x : ↥W := ⟨d,hd⟩
    let y : ↥W := ⟨e,he⟩
    have changed (a : ↥W) : f a.val.val.1 ≠ initial P r a.val.val.1 := by
      rw [(gate a).1,initial,(gate a).2.2]
      push_cast
      linarith
    obtain ⟨i,j,b,w,mv,bl,wl,values⟩ :=
      (bands (K+1)).resolve_left (fun keep => changed x (keep _ (gate x).2.2))
    have srcW (a : ↥W) : a.val.val.1 = w := by
      have wb : a.val.val.1 ≠ b := by
        have white := (Finset.mem_filter.mp a.property).2
        intro eq
        rw [eq,mv.start.black] at white
        contradiction
      by_contra ne
      exact changed a (by simpa [wb,ne] using values _ (gate a).2.2)
    have dstB (a : ↥W) : a.val.val.2 = b := by
      have adj : a.val.val.2 ∈ G.neighbors w := (srcW a) ▸ adjacent G a.val
      by_contra nb
      have nw : a.val.val.2 ≠ w := fun eq => (G.simple w).2 (eq ▸ adj)
      have lv := (mv.whiteLegs _ adj nb).trans wl
      have keep : f a.val.val.2 = initial P r a.val.val.2 := by
        simpa [nb,nw] using values _ lv
      rw [(gate a).2.1,initial,lv] at keep
      push_cast at keep
      linarith
    exact Subtype.ext (Prod.ext ((srcW x).trans (srcW y).symm) ((dstB x).trans (dstB y).symm))
  have mass := three_times_mass P R
  have z : (∑ v : Fin n, if R v then spin P v else 0) = -charge P s (!s r) := by
    unfold charge
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro x _
    by_cases m : Strict s (!s r) x <;> cases b : P.part x <;> simp [R,pureShore,spin,m,b]
  rw [z,zero,neg_zero,mul_zero,←Finset.sum_filter] at mass
  change 0 = ∑ d ∈ D, spin P d.val.1 at mass
  have per (d : Dart G) : spin P d.val.1 = 1 - 2*(if P.part d.val.1 then 1 else 0) := by
    cases b : P.part d.val.1 <;> simp [spin,b]
  simp_rw [per] at mass
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_boole] at mass
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at mass
  change 0 = (D.card : ℤ) - 2*(W.card : ℤ) at mass
  obtain ⟨u,ur⟩ := List.exists_mem_of_length_pos (show 0 < r.val.length by omega)
  have notPure : ¬Strict s (!s r) u := by
    intro hu
    have eq := hu r ur
    cases sr : s r <;> simp [sr] at eq
  have lower := at_least_three_crossings (G := G) R ⟨v,decide_eq_true pure⟩
    ⟨u,decide_eq_false notPure⟩
  change 3 ≤ D.card at lower
  omega

/-- A positive missed threshold sees the same low shore after any
further changes whose original bands are at or above the threshold. -/
theorem low_shore_of_agree_below {k t} {f F : Fin n → ℚ} (rep : Branch411.Repaired P r k t f)
    (j : Nat) (s : Face G → Bool)
    (agree : ∀ x, level P r x ≤ j → F x = f x)
    (cross : ∀ e : Edge G, s (left G e) ≠ s (right G e) →
      F (src G e) = (j : ℚ)+1 ∧ F (dst G e) = (j : ℚ)+1) :
    ∀ x, f x < (j : ℚ)+1 → Strict s (s r) x := by
  classical
  let mask (x : Fin n) : Nat := if F x = (j : ℚ)+1 then 1 else 0
  have cut : BoundaryAt s mask 1 := fun e diff => by simp [mask,(cross e diff).1,(cross e diff).2]
  have off {x} (le : level P r x ≤ j) (h : f x ≠ (j : ℚ)+1) {g : Face G} (xg : x ∈ g.val) : Strict s (s g) x :=
    strict_off_level cut (show mask x ≠ 1 by simp [mask,agree x le,h]) xg
  have tiny {x} (h : level P r x < j) : f x < (j : ℚ)+1 := by
    have le : (level P r x : ℚ)+1 ≤ j := by exact_mod_cast h
    rcases rep.range P r x with a|a <;> unfold Branch411.initial at a <;> linarith
  have near {x} (h : level P r x < j) : Strict s (s r) x := by
    exact short_path_root_side_of_low P r (k := j)
      (fun _ l _ xf => off l.le (tiny l).ne xf) (height_path P r (center x)) (by unfold level at h; omega)
  have lowCorner {g : Face G} (gh : height P r (corner g) ≤ 6*j) : s g = s r := by
    by_cases gr : g = r
    · rw [gr]
    obtain ⟨x,xg,h⟩ := lower_incident_center P r gr
    exact near (x := x) (by unfold level; omega) g xg
  have blackRoot {b} (bb : P.part b = false) (lb : level P r b ≤ j) (fb : f b < (j : ℚ)+1) :
      Strict s (s r) b := by
    obtain ⟨g,bg,gh⟩ := black_has_low_corner P r bb
    have modB := height_mod P r (center b)
    simp [phase,bb] at modB
    have sg := lowCorner (g := g) (by unfold level at lb; omega)
    exact sg ▸ off lb fb.ne bg
  intro w fw
  have oldLe : level P r w ≤ j := by
    have le : (level P r w : ℚ) < (j : ℚ)+1 := by
      rcases rep.range P r w with a|a <;> unfold Branch411.initial at a <;> linarith
    exact Nat.le_of_lt_succ (by exact_mod_cast le)
  cases cw : P.part w with
  | false => exact blackRoot cw oldLe fw
  | true =>
    by_cases lt : level P r w < j
    · exact near lt
    have wh : height P r (center w) = 6*j+4 := by
      have hm := height_mod P r (center w)
      simp [phase,cw] at hm
      unfold level at oldLe lt; omega
    obtain ⟨a,step,eq⟩ : ∃ a, ∃ weight, MeshStep P a (center w) weight ∧
        height P r a + weight = height P r (center w) := by
      have last {v m} (path : MeshPath P (corner r) v m) (same : v = center w) :
          ∃ a d l, MeshPath P (corner r) a l ∧ MeshStep P a (center w) d ∧ l+d=m := by
        cases path with
        | nil => cases same
        | step prev st => cases same; exact ⟨_,_,_,prev,st,rfl⟩
      obtain ⟨a,d,l,path,st,eq⟩ := last (height_path P r _) rfl
      have le : height P r a ≤ l := Nat.find_min' (mesh_reaches P r _) path
      have ub := height_le_step r st
      exact ⟨a,d,st,by omega⟩
    obtain ⟨st,eq⟩ := eq
    cases st with
    | @radius g _ wg =>
      simp [phase,cw] at eq
      have sg := lowCorner (g := g) (by omega)
      exact sg ▸ off oldLe fw.ne wg
    | @across b _ bw =>
      have bb : P.part b = false := by
        have opp := P.cross _ _ bw
        cases c : P.part b <;> simp_all
      simp [bb] at eq
      have bh : level P r b = j := by unfold level; omega
      by_cases fb : f b < (j : ℚ)+1
      · obtain ⟨g,gm,d⟩ := dart_iff.mp bw
        let g' : Face G := ⟨g,List.mem_toFinset.mpr gm⟩
        obtain ⟨bg,wg⟩ := dart_ends d
        have sg := blackRoot bb bh.le fb g' bg
        exact sg ▸ off oldLe fw.ne (g := g') wg
      have changed : f b ≠ Branch411.initial P r b := by simp [Branch411.initial,bh] at *; linarith
      rcases rep.band P r j with flat|⟨p,q,u,z,fan,hit,hu,hz,touches⟩
      · exact False.elim (changed (flat b bh))
      have bz : b ≠ z := by intro e; simp [e,hit.wedge.2.1] at bb
      have bu : b = u := by
        by_cases h : b = u
        · exact h
        · exact False.elim (changed (by simpa [h,bz] using touches b bh))
      subst u
      have wz : w ≠ z := by
        rintro rfl
        have fz := touches w hz
        simp [Branch411.initial,hz] at fz
        linarith
      have tw := Branch411.external_touch fan.2.1 hit.across hit.leftOld bw wz
      have modP := height_mod P r (corner p)
      simp only [phase] at modP
      have h := (Branch411.arrival_levels P r fan hit).1
      have sg := lowCorner (g := p) (by omega)
      exact sg ▸ off oldLe fw.ne (touch_ends tw).2

/-- A second repair supported in original bands at or above the first
saddle cannot reintroduce a crossed edge from the final descent
rhombus. All its old lower-band vertices are sealed at the terminal
threshold. -/
theorem flat_above_terminal_descent {k q f F} (rep : Branch411.Repaired P r k q f)
    (saddle : 2 ≤ arity P r q) {s : Face G → Bool} {j : ℕ}
    (atTerminal : height P r (corner q) = 6*(j+1))
    (agree : ∀ x, level P r x ≤ j → F x = f x)
    (cut : Branch411.MissedLevel (G := G) F j s)
    (e : Edge G) (cross : s (left G e) ≠ s (right G e)) :
    j+1 ≤ level P r (src G e) ∧ j+1 ≤ level P r (dst G e) := by
  have low := low_shore_of_agree_below P r rep j s agree cut
  cases rep with
  | root => simp [arity,lows,below,root_height] at saddle
  | @extend k p u q z f prev fan arr =>
    have rise := arr.unitRise
    have h : height P r (corner p) / 6 = j := by omega
    obtain ⟨ul,zl,oldLeg,_⟩ := Branch411.arrival_levels P r fan arr
    let R := rhombusPotential f u z
    have after : Branch411.Repaired P r (k+1) q R := prev.extend fan arr
    have unraised {x} (l : level P r x = j) (xu : x ≠ u) (xz : x ≠ z) : Strict s (s r) x := by
      have eq := (prev.invariants P r).2.1 x (by omega)
      apply low x
      change rhombusPotential f u z x < (j : ℚ)+1
      simp [rhombusPotential,eq,xu,xz,Branch411.initial,l]
    have rootU : Strict s (s r) u := by
      intro g ug
      obtain ⟨x,tx,tg⟩ := common_edge_at_vertex (List.mem_toFinset.mp p.property)
        (List.mem_toFinset.mp g.property) fan.2.1 ug
      have adj := touch_adj (List.mem_toFinset.mp p.property) tx
      have xu : x ≠ u := (unequal G (dartOf G adj)).symm
      have xz : x ≠ z := fun eq => arr.leftOld (eq ▸ (touch_ends tx).2)
      exact unraised ((oldLeg x adj xz).trans h) xu xz g (touch_ends tg).2
    have many : 2 ≤ (lows P r q true).length := by unfold arity at saddle; omega
    have nd : (lows P r q true).Nodup := ((G.facial _ (List.mem_toFinset.mp q.property)).1.filter
      (fun x => (P.part x == true) && below P r q x))
    have card : 1 < (lows P r q true).toFinset.card := by
      rw [List.toFinset_card_of_nodup nd]
      omega
    obtain ⟨d,dm,a,am,da⟩ := Finset.one_lt_card.mp card
    have ofLow {x} (m : x ∈ (lows P r q true).toFinset) :
        x ∈ q.val ∧ P.part x = true ∧ height P r (center x) < height P r (corner q) := by
      simpa [lows,below,and_assoc] using List.mem_toFinset.mp m
    have xExists : ∃ x, x ≠ z ∧ x ∈ q.val ∧ P.part x = true ∧
        height P r (center x) < height P r (corner q) := by
      by_cases dz : d = z
      · exact ⟨a,fun az => da (dz.trans az.symm),ofLow am⟩
      · exact ⟨d,dz,ofLow dm⟩
    obtain ⟨x,xz,xq,xw,lower⟩ := xExists
    have xu : x ≠ u := fun eq => by simp [eq,fan.1] at xw
    have lx : level P r x = j := by
      have rad := height_of_radius P r xq
      simp [phase,xw] at rad
      unfold level
      omega
    have rootQ : s q = s r := unraised lx xu xz q xq
    have rootZ : Strict s (s r) z := by
      intro g zg
      by_cases gq : g = q
      · exact gq ▸ rootQ
      exact rootU g (other_corners_shared (G.symmetric _ _ arr.across) arr.wedge.1 arr.leftNew zg gq)
    have exclude {v} (inc : atVertex v e) (eq : F v = (j : ℚ)+1) :
        j+1 ≤ level P r v := by
      by_contra! lowV
      have same : F v = R v := agree _ (by omega)
      have fv : R v = (j : ℚ)+1 := same.symm.trans eq
      have vr : level P r v = j := by
        rcases after.range P r v with a|a <;> unfold Branch411.initial at a
        · have wrong : level P r v = j+1 := by
            exact_mod_cast (show (level P r v : ℚ) = (j : ℚ)+1 by linarith)
          omega
        · exact_mod_cast (show (level P r v : ℚ) = j by linarith)
      have all : Strict s (s r) v := by
        by_cases vu : v = u
        · exact vu ▸ rootU
        by_cases vz : v = z
        · exact vz ▸ rootZ
        exact unraised vr vu vz
      exact cross ((all _ (endpoints_on_face inc (by simp [sides]))).trans
        (all _ (endpoints_on_face inc (by simp [sides]))).symm)
    exact ⟨exclude (.inl rfl) (cut e cross).1,exclude (.inr rfl) (cut e cross).2⟩

#print axioms flat_above_terminal_descent
#print axioms low_shore_of_agree_below
#print axioms no_live_ray_after_two_integer_saddles
#print axioms inward_bands_low_shore
#print axioms no_balanced_upper_inward_cut
end HeZhang.FacialMap.Sphere.Branch222
