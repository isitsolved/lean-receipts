import HeZhangSphere.Branch411UpBond
import HeZhangSphere.Branch600Short

namespace HeZhang.FacialMap.Sphere.Branch411
open Site Fold Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)
variable {f : Fin n → ℚ} {x : Fin n} {s : Face G → Bool} {k : Nat}

/- The upward-strand gate argument uses a single root anchor in this
quota. Moved pairs and the original ears are the shared local objects. -/
private theorem up_old_fan_at (rep : UpRepair P r f) (h : BalancedLevel P r s f x x k)
    {w b} (uw : w ∈ unchanged P r f s k) (adj : w ∈ G.neighbors b) (lk : level P r b = k) :
    ∃ base q, Arm P r base k q b ∧ w ∉ q.val := by
  classical
  obtain ⟨m,keep⟩ := Finset.mem_filter.mp uw
  obtain ⟨white,wl,pure⟩ := (Finset.mem_filter.mp m).2
  have old : level P r w = k := by simpa [corrected,keep] using wl
  have black : P.part b = false := by have c := P.cross _ _ adj; cases col : P.part b <;> simp_all
  have high (g : Face G) (wg : w ∈ g.val) : height P r (corner g) = 6*k+6 := by
    have gt : ¬height P r (corner g) ≤ 6*k := by
      intro le
      have eq := (rep.small_corner P r h.cut le).symm.trans (pure g wg)
      cases z : s r <;> simp [z] at eq
    have rad := height_of_radius P r wg
    have hm := height_mod P r (corner g)
    simp [phase,white] at hm rad; unfold level at old; omega
  obtain ⟨q,bq,qh⟩ := black_has_low_corner P r black
  have hm := height_mod P r (corner q)
  simp only [phase] at hm
  unfold level at lk
  have qk : height P r (corner q) = 6*k := by omega
  have out : w ∉ q.val := fun mem => by have := high q mem; omega
  have fan : Fan P r q b := ⟨black,bq,fun g bg gq => by rw [qk]; exact high _ (other_corners_shared adj bq out bg gq)⟩
  obtain ⟨u,j,arm,eq⟩ := every_fan_on_arm P r fan
  have jk : j = k := by omega
  subst j; exact ⟨u,q,arm,out⟩

theorem UpRepair.changed_pair (rep : UpRepair P r f) {v} (diff : f v ≠ Branch600.initial P r v) :
    ∃ b w, (v = b ∨ v = w) ∧ Moved P r f b w := by
  obtain ⟨_,all⟩ := rep.history
  obtain ⟨_,q,t,b,w,tr,m,h,fb,fw⟩ := all v diff
  exact ⟨b,w,h,⟨q,t,m,tr.color P r⟩,fb,fw⟩

private theorem up_flank_unchanged {b w u} (rep : UpRepair P r f) (m : Moved P r f b w)
    (adj : u ∈ G.neighbors w) (ne : u ≠ b) : f u = Branch600.initial P r u := by
  obtain ⟨q,t,a,ca⟩ := m.witness
  have black : P.part u = false := by simp [P.cross _ _ adj,a.white]
  by_contra diff
  obtain ⟨v,z,h,d⟩ := rep.changed_pair P r diff
  obtain ⟨q',t',a',ca'⟩ := d.witness
  have uv : u = v := h.resolve_right (fun eq => by have := a'.white; simp_all)
  subst v
  have wz : w = z := by
    by_contra n
    have gap := a'.blackLegs w (G.symmetric _ _ adj) n
    have flat := a.whiteLegs u adj ne
    omega
  subst z
  exact ne (a'.same_white P r a (fun c pr => (ca' c pr).trans (ca c pr).symm))

private theorem up_white_uniform {b w} (rep : UpRepair P r f) (h : BalancedLevel P r s f x x k)
    (m : Moved P r f b w) (levelW : level P r w = k+1) :
    ∀ (g t : Face G), w ∈ g.val → w ∈ t.val → s g = s t := by
  classical
  obtain ⟨q,t,mv,_⟩ := m.witness
  have every (g : Face G) (wg : w ∈ g.val) : s g = s t := by
    by_cases same : g = t
    · exact congrArg s same
    obtain ⟨u,tg,tt⟩ := common_edge_at_vertex (List.mem_toFinset.mp g.property) (List.mem_toFinset.mp t.property) wg mv.target
    have ub : u ≠ b := fun eq => ((mv.tips P r t).2.mpr rfl).2 (eq ▸ (touch_ends tt).2)
    have adj := touch_adj (List.mem_toFinset.mp t.property) tt
    have orig := up_flank_unchanged P r rep m adj ub
    have high : corrected P r f u = k+1 := by simp [corrected,orig,mv.whiteLegs u adj ub,levelW]
    exact strict_off_level h.cut (by omega : corrected P r f u ≠ k) (f := t) (touch_ends tt).2 g (touch_ends tg).2
  exact fun g t' wg wt => (every g wg).trans (every t' wt).symm

theorem UpRepair.ge_at_pure (rep : UpRepair P r f) (h : BalancedLevel P r s f x x k)
    {v} (pure : Strict s (!s r) v) : k ≤ corrected P r f v := by
  by_contra! lt
  obtain ⟨L⟩ := link_exists (G := G) v
  have eq := (rep.low_incident_root P r h.cut lt (L.face 0) (L.incident 0)).symm.trans (pure _ (L.incident 0))
  cases z : s r <;> simp [z] at eq

private theorem up_black_of_owner {w b} (rep : UpRepair P r f) (h : BalancedLevel P r s f x x k)
    (m : Moved P r f b w) (l : level P r w = k+1) (g : Face G) (bg : b ∈ g.val)
    (sg : s g = !s r) (c : Face G → ZMod 3) (pr : ∀ e : Edge G, c (left G e) ≠ c (right G e))
    (owner : c g = c r) {i : Face G} (wi : w ∈ i.val) (si : s i = !s r) : Strict s (!s r) b := by
  obtain ⟨q,_,mv,col⟩ := m.witness
  have same := around_distinct G c pr bg mv.start.onFace (owner.trans (col c pr).symm)
  intro j bj
  by_cases wj : w ∈ j.val
  · exact (up_white_uniform P r rep h m l j i wj wi).trans si
  · exact (congrArg s (((mv.tips P r j).1.mp ⟨bj,wj⟩).trans same.symm)).trans sg

private theorem up_flank_high {w b u} (rep : UpRepair P r f) (h : BalancedLevel P r s f x x k)
    (m : Moved P r f b w) (l : level P r w = k+1) (pure : Strict s (!s r) w)
    (uw : w ∈ G.neighbors u) (ne : u ≠ b) :
    highPart (corrected P r f) s (!s r) k u = true := by
  classical
  obtain ⟨_,_,mv,_⟩ := m.witness
  have adj := G.symmetric _ _ uw
  have high : corrected P r f u = k+1 := by simp [corrected,up_flank_unchanged P r rep m adj ne,mv.whiteLegs u adj ne,l]
  obtain ⟨g,_,_,ug,wg,_⟩ := edge_faces uw
  exact decide_eq_true ⟨by omega,pure g wg ▸ strict_off_level h.cut (by omega : corrected P r f u ≠ k) (f := g) ug⟩

theorem UpRepair.changed_white {w} (rep : UpRepair P r f) (white : P.part w = true)
    (diff : f w ≠ Branch600.initial P r w) : ∃ b, Moved P r f b w := by
  obtain ⟨b,z,h,m⟩ := rep.changed_pair P r diff
  obtain ⟨_,_,mv,_⟩ := m.witness
  have eq := h.resolve_left (fun e => by have := mv.start.black; simp_all)
  exact ⟨b,eq ▸ m⟩

theorem UpRepair.changed_black {b} (rep : UpRepair P r f) (black : P.part b = false)
    (diff : f b ≠ Branch600.initial P r b) : ∃ w, Moved P r f b w := by
  obtain ⟨v,w,h,m⟩ := rep.changed_pair P r diff
  obtain ⟨_,_,mv,_⟩ := m.witness
  have eq := h.resolve_right (fun e => by have := mv.white; simp_all)
  exact ⟨w,eq ▸ m⟩

theorem UpRepair.band_of_down (rep : UpRepair P r f) {v}
    (down : f v = Branch600.initial P r v-1) (atK : corrected P r f v = k) : level P r v = k+1 := by
  have z := rep.cast_corrected P r v
  rw [atK,down] at z
  change (k : ℚ) = (level P r v : ℚ)-1 at z
  exact_mod_cast (show (level P r v : ℚ) = ↑k+1 by linarith)

private theorem up_old_ear_flank (rep : UpRepair P r f) (h : BalancedLevel P r s f x x k)
    (sq : r.val.length = 4) (six : boundaryLength (G := G) (highPart (corrected P r f) s (!s r) k) = 6)
    (c : Face G → ZMod 3) (pr : ∀ e : Edge G, c (left G e) ≠ c (right G e))
    {w u : Fin n} (uw : w ∈ G.neighbors u) (m : w ∈ unchanged P r f s k)
    {g : Face G} (wg : w ∈ g.val) (ug : u ∈ g.val) (col : c g = c r) : Strict s (!s r) u := by
  classical
  obtain ⟨wm,keep⟩ := Finset.mem_filter.mp m
  obtain ⟨white,wl,pure⟩ := (Finset.mem_filter.mp wm).2
  have old : level P r w = k := by simpa [corrected,keep] using wl
  have black : P.part u = false := by have z := P.cross _ _ uw; cases b : P.part u <;> simp_all
  have up : level P r u = k+1 := by
    rcases level_step r uw black with eq|eq
    · obtain ⟨_,q,arm,out⟩ := up_old_fan_at P r rep h m uw (eq.trans old)
      have fan := arm.fan P r
      have eq := around_distinct G c pr ug fan.2.1 (col.trans (fan_root_color P r c pr fan).symm)
      exact False.elim (out (eq ▸ wg))
    · omega
  by_cases orig : f u = Branch600.initial P r u
  · have hi : corrected P r f u = k+1 := by simp [corrected,orig,up]
    exact pure g wg ▸ strict_off_level h.cut (by omega : corrected P r f u ≠ k) (f := g) ug
  · obtain ⟨z,mv⟩ := rep.changed_black P r black orig
    obtain ⟨_,_,step,_⟩ := mv.witness
    obtain ⟨i,_,wi,zi⟩ := neighbours_face uw step.across
    exact up_black_of_owner P r rep h mv (step.flat.symm.trans up) g ug (pure g wg) c pr col zi (pure i wi)

theorem UpRepair.white_stays (rep : UpRepair P r f) (h : BalancedLevel P r s f x x k)
    (sq : r.val.length = 4) (six : boundaryLength (G := G) (highPart (corrected P r f) s (!s r) k) = 6)
    (c : Face G → ZMod 3) (pr : ∀ e : Edge G, c (left G e) ≠ c (right G e))
    {u w : Fin n} (uw : w ∈ G.neighbors u) (white : P.part w = true) (pure : Strict s (!s r) w)
    {g : Face G} (wg : w ∈ g.val) (ug : u ∈ g.val) (col : c g = c r) : Strict s (!s r) u := by
  classical
  have ge := rep.ge_at_pure P r h pure
  rcases eq_or_lt_of_le ge with eq|hi
  · by_cases old : f w = Branch600.initial P r w
    · exact up_old_ear_flank P r rep h sq six c pr uw
        (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨by simp,white,eq.symm,pure⟩,old⟩) wg ug col
    · obtain ⟨b,m⟩ := rep.changed_white P r white old
      obtain ⟨q,t,step,owner⟩ := m.witness
      have ne : u ≠ b := by
        rintro rfl
        have same := around_distinct G c pr ug step.start.onFace (col.trans (owner c pr).symm)
        exact ((step.tips P r q).1.mpr rfl).2 (same ▸ wg)
      exact (of_decide_eq_true (up_flank_high P r rep h m (rep.band_of_down P r m.downWhite eq.symm) pure uw ne)).2
  · have black : P.part u = false := by have z := P.cross _ _ uw; cases b : P.part u <;> simp_all
    have mon := rep.monotone P r uw black
    exact pure g wg ▸ strict_off_level h.cut (by omega : corrected P r f u ≠ k) (f := g) ug

theorem UpRepair.pure_black_partner (rep : UpRepair P r f) (h : BalancedLevel P r s f x x k)
    {b} (bm : b ∈ plateau P r f s k false) : ∃ w, w ∈ plateau P r f s k true ∧ Moved P r f b w := by
  classical
  obtain ⟨black,atK,pure⟩ := (Finset.mem_filter.mp bm).2
  have diff : f b ≠ Branch600.initial P r b := by
    intro keep
    have lk : level P r b = k := by simpa [corrected,keep] using atK
    obtain ⟨q,bq,ht⟩ := black_has_low_corner P r black
    have mod := height_mod P r (corner q); simp only [phase] at mod
    unfold level at lk
    have sg := rep.small_corner P r h.cut (g := q) (by omega)
    have eq := sg.symm.trans (pure q bq)
    cases z : s r <;> simp [z] at eq
  obtain ⟨w,m⟩ := rep.changed_black P r black diff
  obtain ⟨_,_,mv,_⟩ := m.witness
  have lk := mv.flat.symm.trans (rep.band_of_down P r m.downBlack atK)
  have fw := rep.cast_corrected P r w
  rw [m.downWhite,show Branch600.initial P r w = (level P r w : ℚ) from rfl,lk] at fw
  have ck : corrected P r f w = k := by exact_mod_cast (by simpa using fw : (corrected P r f w : ℚ) = k)
  obtain ⟨g,_,_,bg,wg,_⟩ := edge_faces mv.across
  exact ⟨w,Finset.mem_filter.mpr ⟨by simp,mv.white,ck,fun t wt => (up_white_uniform P r rep h m lk t g wt wg).trans (pure g bg)⟩,m⟩

theorem UpRepair.all_white_gates (rep : UpRepair P r f) (h : BalancedLevel P r s f x x k)
    (sq : r.val.length = 4) (six : boundaryLength (G := G) (highPart (corrected P r f) s (!s r) k) = 6) :
    let S := pureShore s (!s r)
    ((crossings (G := G) S).filter (fun d => P.part d.val.1)).card = 2 := by
  classical
  let S := pureShore s (!s r)
  let W := plateau P r f s k true
  let B := plateau P r f s k false
  let D := (crossings (G := G) S).filter (fun d => P.part d.val.1)
  have common {w u} (wh : P.part w = true) (wp : Strict s (!s r) w) (adj : u ∈ G.neighbors w)
      (out : S u = false) : corrected P r f w = k := by
    apply le_antisymm _ (rep.ge_at_pure P r h wp)
    apply le_of_not_gt
    intro gt
    have black : P.part u = false := by simp [P.cross _ _ adj,wh]
    have mon := rep.monotone P r (G.symmetric _ _ adj) black
    obtain ⟨g,_,_,wg,ug,_⟩ := edge_faces adj
    have pure : S u = true := decide_eq_true (wp g wg ▸ strict_off_level h.cut (by omega : corrected P r f u ≠ k) (f := g) ug)
    simp [out] at pure
  have inW (d : ↥D) : d.val.val.1 ∈ W := by
    obtain ⟨m,co⟩ := Finset.mem_filter.mp d.property
    obtain ⟨i,o⟩ := mem_crossings.mp m
    have wp : Strict s (!s r) d.val.val.1 := of_decide_eq_true i
    exact Finset.mem_filter.mpr ⟨by simp,co,common co wp (adjacent G d.val) o,wp⟩
  choose mate mW mv using fun t : ↥B => rep.pure_black_partner P r h t.property
  let function : ↥D ⊕ ↥B → ↥W := Sum.elim (fun d => ⟨d.val.val.1,inW d⟩) (fun b => ⟨mate b,mW b⟩)
  have no {w v} (wm : w ∈ W) (wv : v ∈ G.neighbors w) (out : S v = false) :
      ∀ (c : Face G → ZMod 3) (pr : ∀ e : Edge G, c (left G e) ≠ c (right G e))
        (g : Face G), w ∈ g.val → c g = c r → ¬Touch g.val w v := by
    intro c pr g wg col touch
    have m := (Finset.mem_filter.mp wm).2
    have yes : S v = true := decide_eq_true (rep.white_stays P r h sq six c pr (G.symmetric _ _ wv) m.1 m.2.2 wg (touch_ends touch).2 col)
    simp [out] at yes
  have di {d t : ↥D} (eq : d.val.val.1 = t.val.val.1) : d = t := by
    obtain ⟨c,pr⟩ := face_three_color G
    obtain ⟨L⟩ := link_exists (G := G) d.val.val.1
    have cols : Function.Injective (c ∘ L.face) := fun i j e => L.faces (around_distinct G c pr (L.incident i) (L.incident j) e)
    have sur : Function.Surjective (c ∘ L.face) := (Fintype.bijective_iff_injective_and_card _).mpr ⟨cols,by simp⟩ |>.2
    obtain ⟨i,ci⟩ := sur (c r)
    have only (z : ↥D) (e : z.val.val.1 = d.val.val.1) : z.val.val.2 = L.nbr i := by
      have adj := adjacent G z.val
      rw [e] at adj
      obtain ⟨j,hj⟩ := L.neighbors _ adj
      have out := (mem_crossings.mp (Finset.mem_filter.mp z.property).1).2
      have forbid := no (inW z) (adjacent G z.val) out c pr (L.face i) (by rw [e]; exact L.incident i) ci
      have ij : i = j := by
        by_contra ne
        apply forbid
        rw [e,←hj]
        exact (L.touches i j).mpr ne
      rw [←hj,ij]
    exact Subtype.ext (Subtype.ext (Prod.ext eq ((only d rfl).trans (only t eq.symm).symm)))
  have dis (d : ↥D) (b : ↥B) : d.val.val.1 ≠ mate b := by
    intro eq
    have out := (mem_crossings.mp (Finset.mem_filter.mp d.property).1).2
    have m := (mv b)
    have w := (Finset.mem_filter.mp (mW b)).2
    have adj := G.symmetric _ _ (adjacent G d.val)
    rw [eq] at adj
    by_cases eb : d.val.val.2 = b.val
    · have bs : S b.val = true := decide_eq_true (Finset.mem_filter.mp b.property).2.2.2
      simp [eb,bs] at out
    · have hi := up_flank_high P r rep h m (rep.band_of_down P r m.downWhite w.2.1) w.2.2 adj eb
      have ds : S d.val.val.2 = true := decide_eq_true (of_decide_eq_true hi).2
      simp [ds] at out
  have inj : Function.Injective function := by
    intro j i same
    have eq := congrArg Subtype.val same
    cases j with
    | inl d =>
      cases i with
      | inl t => exact congrArg Sum.inl (di eq)
      | inr b => exact False.elim (dis _ _ eq)
    | inr b =>
      cases i with
      | inl d => exact False.elim (dis _ _ eq.symm)
      | inr t =>
        change mate b = mate t at eq
        have v := mv b
        rw [eq] at v
        exact congrArg Sum.inr (Subtype.ext (v.black_unique P r (mv t)))
  have onto : Function.Surjective function := by
    intro v
    obtain ⟨wh,ck,wp⟩ := (Finset.mem_filter.mp v.property).2
    have gate {u} (adj : u ∈ G.neighbors v.val) (out : S u = false) : ∃ d, function d = v :=
      ⟨.inl ⟨dartOf G adj,Finset.mem_filter.mpr ⟨mem_crossings.mpr ⟨decide_eq_true wp,out⟩,wh⟩⟩,rfl⟩
    by_cases orig : f v.val = Branch600.initial P r v.val
    · have lk : level P r v.val = k := by simpa [corrected,orig] using ck
      obtain ⟨_,_,_,q,b,arm,adj,_⟩ := up_ear_of_pure P r rep h.cut wh lk wp
      have root := rep.small_corner P r h.cut (arm_height P r arm).le
      apply gate (G.symmetric _ _ adj)
      cases bs : S b
      · rfl
      · have bad := root.symm.trans ((of_decide_eq_true bs : Strict s (!s r) b) q (arm.fan P r).2.1)
        cases sr : s r <;> simp [sr] at bad
    · obtain ⟨b,m⟩ := rep.changed_white P r wh orig
      obtain ⟨_,_,step,_⟩ := m.witness
      cases bs : S b
      · exact gate (G.symmetric _ _ step.across) bs
      · have eq := rep.cast_corrected P r b
        have lk := step.flat.trans (rep.band_of_down P r m.downWhite ck)
        rw [m.downBlack,show Branch600.initial P r b = (level P r b : ℚ) from rfl,lk] at eq
        have cb : corrected P r f b = k := by exact_mod_cast (by simpa using eq : (corrected P r f b : ℚ) = k)
        let t : ↥B := ⟨b,Finset.mem_filter.mpr ⟨by simp,step.start.black,cb,of_decide_eq_true bs⟩⟩
        exact ⟨.inr t,Subtype.ext ((mv t).white_unique P r m)⟩
  have cnt := Fintype.card_congr (Equiv.ofBijective function ⟨inj,onto⟩)
  simp only [Fintype.card_sum,Fintype.card_coe] at cnt
  have mass := rep.plateau_mass P r h.cut (h.zero _)
  rw [six] at mass
  change (↑(6 : Nat) : ℤ) = 3*((W.card : ℤ)-B.card) at mass
  change D.card = 2
  omega

theorem UpRepair.four (rep : UpRepair P r f) (sq : r.val.length = 4)
    (h : BalancedLevel P r s f x x k)
    (six : boundaryLength (G := G) (highPart (corrected P r f) s (!s r) k) = 6) :
    boundaryLength (G := G) (pureShore s (!s r)) = 4 := by
  classical
  let S := pureShore s (!s r)
  let D := crossings (G := G) S
  let W := D.filter (fun d => P.part d.val.1)
  have white : W.card = 2 := rep.all_white_gates P r h sq six
  have mass := three_times_mass P S
  have zero : (∑ v : Fin n, if S v then spin P v else 0) = 0 := by
    rw [show (∑ v : Fin n, if S v then spin P v else 0) = -charge P s (!s r) from ?_,h.zero,neg_zero]
    unfold charge
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro v _; by_cases m : Strict s (!s r) v <;> cases c : P.part v <;> simp [S,pureShore,m,spin,c]
  rw [zero,mul_zero,←Finset.sum_filter] at mass
  change 0 = ∑ d ∈ D, spin P d.val.1 at mass
  have val (d : Dart G) : spin P d.val.1 = 1 - 2*(if P.part d.val.1 then 1 else 0) := by
    cases c : P.part d.val.1 <;> simp [spin,c]
  simp_rw [val] at mass
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_boole] at mass
  change boundaryLength (G := G) S = 4
  change D.card = 4
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at mass
  change 0 = (D.card : ℤ) - 2*(W.card : ℤ) at mass
  omega

theorem up_bicolored_four (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A)
    (bc : CoversOnce B) (cc : CoversOnce C) (ra : r.val ∈ A)
    (rep : UpRepair P r f) (sq : r.val.length = 4)
    (h : BalancedLevel P r s f x x k)
    (six : boundaryLength (G := G) (highPart (corrected P r f) s (!s r) k) = 6) :
    let S := pureShore s (!s r)
    boundaryLength (G := G) S = 4 ∧
    ∀ e ∈ Seam.gateEdges G S, (left G e).val ∉ A ∧ (right G e).val ∉ A := by
  classical
  let S := pureShore s (!s r)
  let vMass (v : Fin n) := if S v then spin P v else 0
  let val (d : Fin n × Fin n) : ℚ := if P.part d.1 then indicator S d.2-indicator S d.1
    else indicator S d.1-indicator S d.2
  let c : Face G → ZMod 3 := classColor A B
  have proper := classColor_proper part ac bc cc
  have stay {u v : Fin n} {g : Face G} (ga : g.val ∈ A) (gu : u ∈ g.val) (gv : v ∈ g.val)
      (adj : v ∈ G.neighbors u) (wh : P.part u = true) (inside : S u = true) : S v = true := by
    exact decide_eq_true (rep.white_stays P r h sq six c proper (G.symmetric _ _ adj) wh
      (of_decide_eq_true inside) gu gv (by simp [c,classColor,ra,ga]))
  have nn {g : Face G} (ga : g.val ∈ A) {d : Fin n × Fin n} (dg : d ∈ darts g.val) : 0 ≤ val d := by
    have adj := dart_iff.mpr ⟨g.val,List.mem_toFinset.mp g.property,dg⟩
    have ends := dart_ends dg
    have co := P.cross _ _ adj
    cases b : P.part d.1 <;> cases u : S d.1 <;> cases v : S d.2 <;> try simp [val,indicator,b,u,v]
    · have eq := stay ga ends.2 ends.1 (G.symmetric _ _ adj) (by simp [co,b]) v
      simp [u] at eq
    · have eq := stay ga ends.1 ends.2 adj b u
      simp [v] at eq
  have nd (g : Face G) := (List.pairwise_flatMap.mp (darts_nodup G)).1 _ (List.mem_toFinset.mp g.property)
  have bd (g : Face G) : (∑ d ∈ (darts g.val).toFinset, val d) = 2*(faceMass P S g.val : ℚ) := by
    rw [List.sum_toFinset _ (nd g),mass_cast]; exact Branch222.boundary_occupancy P _ g
  have faceNN (l : List (Fin n)) (la : l ∈ A) : 0 ≤ faceMass P S l := by
    let g : Face G := ⟨l,List.mem_toFinset.mpr (part.mem_iff.mp (by simp [la]))⟩
    have sum := Finset.sum_nonneg (s := (darts g.val).toFinset) (fun d m => nn (g := g) la (List.mem_toFinset.mp m))
    rw [bd] at sum
    exact_mod_cast (show (0 : ℚ) ≤ faceMass P S g.val by linarith)
  have sum : (A.map (faceMass P S)).sum = 0 := by
    have group (ls : List (List (Fin n))) : (ls.map (faceMass P S)).sum = (ls.flatten.map vMass).sum := by
      induction ls with
      | nil => rfl
      | cons l ls ih => simp [faceMass,vMass] at ih ⊢; exact ih
    rw [group,(ac.map vMass).sum_eq,←List.sum_toFinset _ (List.nodup_finRange n)]
    rw [show (List.finRange n).toFinset = Finset.univ from by ext; simp]
    rw [show (∑ v : Fin n, vMass v) = -charge P s (!s r) from ?_,h.zero,neg_zero]
    unfold charge; rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro v _; by_cases m : Strict s (!s r) v <;> cases co : P.part v <;> simp [vMass,S,pureShore,m,spin,co]
  have allZero {g : Face G} (ga : g.val ∈ A) {d : Fin n × Fin n} (dg : d ∈ darts g.val) : S d.1 = S d.2 := by
    have ndA := (List.pairwise_append.mp (List.pairwise_append.mp (part.nodup_iff.mpr (faces_nodup G))).1).1
    rw [←List.sum_toFinset _ ndA] at sum
    have zero := (Finset.sum_eq_zero_iff_of_nonneg (fun l m => faceNN l (List.mem_toFinset.mp m))).mp sum _ (List.mem_toFinset.mpr ga)
    have eq := bd g
    rw [zero] at eq
    have z : (∑ i ∈ (darts g.val).toFinset, val i) = 0 := by simpa using eq
    have dz := (Finset.sum_eq_zero_iff_of_nonneg (fun i m => nn ga (List.mem_toFinset.mp m))).mp z _ (List.mem_toFinset.mpr dg)
    cases co : P.part d.1 <;> cases i : S d.1 <;> cases j : S d.2 <;> simp [val,indicator,co,i,j] at dz ⊢
  refine ⟨rep.four P r sq h six,fun e hit => ?_⟩
  have cross := (Seam.gateEdges_iff e).mp hit
  exact ⟨fun ga => cross (allZero ga ((faceOf_eq G (d := e.val)).mp rfl)),
    fun ga => cross (allZero ga ((faceOf_eq G (d := reverseDart G e.val)).mp rfl)).symm⟩


end HeZhang.FacialMap.Sphere.Branch411
#print axioms HeZhang.FacialMap.Sphere.Branch411.up_bicolored_four
