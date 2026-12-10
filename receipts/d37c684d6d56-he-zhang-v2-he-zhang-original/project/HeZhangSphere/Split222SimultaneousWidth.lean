import HeZhangSphere.Split222SimultaneousGeometry
import HeZhangSphere.Branch330IntegerComponentLayers
import HeZhangSphere.Branch411Width

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600 Branch411
open private Branch411.lowPure Branch411.exposed Branch411.ears from HeZhangSphere.Branch411Width
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- Restore the mixed black tip to the original high component containing
the white tip. Every other vertex of that old band or higher is strict
for the repaired cut and keeps its shore. -/
noncomputable def splitHighShore (K : ℕ) (s : Face G → Bool) (p : Face G) (b : Fin n)
    (x : Fin n) : Bool := by
  classical
  exact decide (K+1 ≤ level P r x ∧
    (if x = b then s p = !s r else Strict s (!s r) x))

theorem splitHighShore_closed {q t p : Face G} {k K : ℕ} {f h : Fin n → ℚ}
    {b w : Fin n} {s : Face G → Bool} (M : Perfect G)
    (qH : height P r (corner q) = 6*(K+1))
    (rep : Repaired P r k q f) (bands : Branch330.InwardBands P r h)
    (mv : Inward P r t p b w) (split : s t ≠ s p)
    (bl : level P r b = K+1) (wl : level P r w = K+1)
    (first : ∀ x, level P r x = K+1 → h x = Branch600.initial P r x -
      (if x = b then 1 else 0) - (if x = w then 1 else 0))
    (flat : ∀ e : Edge G, BondEdge s e →
      combine (Branch600.initial P r) f h (src G e) = (K : ℚ) ∧
      combine (Branch600.initial P r) f h (dst G e) = (K : ℚ))
    (matched : ∀ a x, Strict s a x → Strict s a (M.mate x)) :
    let R := splitHighShore P r K s p b
    (∀ x, R x = true → K+1 ≤ level P r x) ∧
    (∀ x y, R x = true → y ∈ G.neighbors x → K+1 ≤ level P r y → R y = true) ∧
    ¬Strict s (!s r) b := by
  classical
  dsimp only
  let R := splitHighShore P r K s p b
  have unpack {x} (hx : R x = true) := of_decide_eq_true hx
  have pack {x} (hx : K+1 ≤ level P r x)
      (side : if x = b then s p = !s r else Strict s (!s r) x) : R x = true :=
    decide_eq_true ⟨hx,side⟩
  obtain ⟨_,pureW,_,_,_,_⟩ := simultaneous_split_ports P r M qH rep mv split bl wl first flat matched
  have notW : w ≠ b := (show b ≠ w from unequal G (dartOf G mv.across)).symm
  have pure {x g} (high : K+1 ≤ level P r x) (xb : x ≠ b) (xg : x ∈ (g : Face G).val) :
      Strict s (s g) x := by
    by_cases xw : x = w
    · subst x
      exact (pureW g xg).symm ▸ pureW
    let F := combine (Branch600.initial P r) f h
    have cut : BoundaryAt s (fun x => if F x = (K : ℚ) then 0 else 1) 0 :=
      fun e ec => by simp [F,(flat e ec).1,(flat e ec).2]
    have fixed := (rep.invariants P r).2.1 x (by omega)
    have fh : F x = h x := by simp [F,combine,fixed,Branch411.initial,Branch600.initial]
    have gt : (K : ℚ) < F x := by
      rw [fh]
      by_cases eq : level P r x = K+1
      · rw [first x eq,Branch600.initial,eq,Nat.cast_succ]
        simp [xb,xw]
      · have le : (K : ℚ)+2 ≤ (level P r x : ℚ) := by exact_mod_cast (show K+2 ≤ level P r x by omega)
        rcases bands.range P r x with z|z <;> unfold Branch600.initial at z <;> linarith
    exact strict_off_level cut (by simp [gt.ne']) xg
  have gate {x} (adj : x ∈ G.neighbors b) (high : K+1 ≤ level P r x) : x = w := by
    by_contra xw
    have eq := mv.blackLegs x adj xw
    omega
  refine ⟨fun x hx => (unpack hx).1,?_,?_⟩
  · intro x y hx xy hy
    obtain ⟨xl,xs⟩ := unpack hx
    obtain ⟨g,_,_,xg,yg,_,_⟩ := edge_faces xy
    by_cases xb : x = b
    · subst x
      have yw := gate xy hy
      have hp : s p = !s r := by simpa using xs
      exact pack hy (by simpa [yw,notW] using (hp ▸ pureW : Strict s (!s r) w))
    have sx : Strict s (!s r) x := by simpa [xb] using xs
    have sg := sx g xg
    by_cases yb : y = b
    · subst y
      have xw := gate (G.symmetric _ _ xy) xl
      exact pack hy (by simpa using ((pureW g (xw ▸ xg)).symm.trans sg : s p = !s r))
    exact pack hy (by simp [yb,sg ▸ pure hy yb yg])
  · intro hb
    obtain ⟨g,_,_,bg,wg,_,_⟩ := edge_faces mv.across
    exact split ((hb t mv.start.onFace).trans ((hb g bg).symm.trans (pureW g wg)))

/-- The proof of the exceptional low face uses only purity below the
missed level. It remains valid when the other repair changes high edges. -/
private theorem split_low_exception {k q f} (rep : Repaired P r k q f) (j : ℕ) (s : Face G → Bool)
    (lower : ∀ x, f x < (j : ℚ)+1 → Strict s (s r) x) :
    (∀ g : Face G, height P r (corner g) ≤ 6*(j+1) → s g = s r) ∨
    ∃ p q u z, Fan P r p u ∧ Arrival P r p u q z ∧ height P r (corner q) = 6*(j+1) ∧
      (∀ g : Face G, u ∈ g.val → s g = s r) ∧
      (∀ g : Face G, z ∈ g.val → g ≠ q → s g = s r) ∧
      (∀ g : Face G, height P r (corner g) ≤ 6*(j+1) → g ≠ q → s g = s r) := by
  have tiny {x} (l : level P r x < j) : Strict s (s r) x := by
    apply lower
    have le : (level P r x : ℚ) + 1 ≤ j := by exact_mod_cast l
    rcases rep.range P r x with v|v <;> unfold Branch411.initial at v <;> linarith
  have low {x} (lx : level P r x = j) (fx : f x = Branch411.initial P r x) : Strict s (s r) x :=
    lower x (by rw [fx]; simp [Branch411.initial,lx])
  rcases rep.band P r j with flat|⟨p,q,u,z,fan,ar,hu,hz,changes⟩
  · left; intro g gh
    by_cases gr : g = r
    · rw [gr]
    obtain ⟨x,xg,lx⟩ := lower_incident_center P r gr
    have ge : level P r x ≤ j := by unfold level; omega
    rcases lt_or_eq_of_le ge with h|h
    · exact tiny h g xg
    · exact low h (flat x h) g xg
  · have hp := (arrival_levels P r fan ar).1
    have hm := height_mod P r (corner p)
    simp only [phase] at hm
    have rise := ar.unitRise
    have pval : height P r (corner p) = 6*j := by omega
    have rootU (g : Face G) (ug : u ∈ g.val) : s g = s r := by
      obtain ⟨v,tv,tg⟩ := common_edge_at_vertex (List.mem_toFinset.mp p.property)
        (List.mem_toFinset.mp g.property) fan.2.1 ug
      have vp := (touch_ends tv).2
      have vz : v ≠ z := fun e => ar.leftOld (e ▸ vp)
      have vu := (G.simple u).2
      have uv := touch_adj (List.mem_toFinset.mp p.property) tv
      have diff : v ≠ u := fun e => vu (e ▸ uv)
      have lv := (arrival_levels P r fan ar).2.2.1 v uv vz
      have vv : level P r v = j := lv.trans (hp.symm.trans hu)
      exact low vv (by simpa [diff,vz] using changes v vv) g (touch_ends tg).2
    have rootZ (g : Face G) (zg : z ∈ g.val) (gq : g ≠ q) : s g = s r :=
      rootU _ (other_corners_shared (G.symmetric _ _ ar.across) ar.wedge.1 ar.leftNew zg gq)
    refine Or.inr ⟨p,q,u,z,fan,ar,by omega,rootU,rootZ,?_⟩
    intro g gh gq
    by_cases gr : g = r
    · rw [gr]
    obtain ⟨v,vg,lo⟩ := lower_incident_center P r gr
    have le : level P r v ≤ j := by unfold level; omega
    rcases lt_or_eq_of_le le with h|h
    · exact tiny h g vg
    by_cases vu : v = u
    · exact rootU _ (vu ▸ vg)
    by_cases vz : v = z
    · exact rootZ _ (vz ▸ vg) gq
    exact low h (by simpa [vu,vz] using changes v h) g vg


private theorem split_exceptional_defect {k t f} (rep : Repaired P r k t f) (j : ℕ) (s : Face G → Bool)
    (lower : ∀ x, f x < (j : ℚ)+1 → Strict s (s r) x) :
    (Branch411.lowPure P r s (!s r) (j+1) true).card ≤ (Branch411.lowPure P r s (!s r) (j+1) false).card +
      (ordinaryEars P r s (j+1)).card + 1 := by
  classical
  let W := Branch411.lowPure P r s (!s r) (j+1) true
  let B := Branch411.lowPure P r s (!s r) (j+1) false
  let E := W.filter (Branch411.exposed P r (j+1))
  let X := W \ E
  have wm {w} (m : w ∈ W) : Strict s (!s r) w ∧ level P r w ≤ j+1 ∧ P.part w = true :=
    (Finset.mem_filter.mp m).2
  have bad {w} (m : w ∈ X) : w ∈ W ∧ ∃ g : Face G, w ∈ g.val ∧ height P r (corner g) ≤ 6*(j+1) := by
    obtain ⟨a,b⟩ := Finset.mem_sdiff.mp m
    refine ⟨a,?_⟩
    apply Classical.byContradiction
    intro no
    apply b
    refine Finset.mem_filter.mpr ⟨a,?_⟩
    intro g wg
    exact lt_of_not_ge (fun gh => no ⟨g,wg,gh⟩)
  have conflict {w g} (wW : w ∈ W) (wg : w ∈ (g : Face G).val) (sg : s g = s r) : False := by
    have := (wm wW).1 g wg
    cases e : s r <;> simp_all
  have card := Finset.card_sdiff_add_card_eq_card (show E ⊆ W from Finset.filter_subset _ _)
  change X.card + E.card = W.card at card
  change W.card ≤ B.card + E.card + 1
  rcases split_low_exception P r rep j s lower with roots|⟨p,q,u,z,fan,ar,qh,rootU,_,rest⟩
  · have empty : X = ∅ := Finset.eq_empty_of_forall_not_mem (fun w m => by
      obtain ⟨wm,g,wg,gh⟩ := bad m
      exact conflict wm wg (roots g gh))
    simp [empty] at card
    omega
  have tip {w} (m : w ∈ X) : w ∈ q.val := by
    obtain ⟨wm,g,wg,gh⟩ := bad m
    by_cases eq : g = q
    · exact eq ▸ wg
    · exact False.elim (conflict wm wg (rest g gh eq))
  have zX : z ∉ X := by
    intro m
    obtain ⟨g,_,_,ug,zg,_⟩ := edge_faces ar.across
    exact conflict (bad m).1 zg (rootU g ug)
  let whites := (q.val.filter P.part).toFinset
  have sub : insert z X ⊆ whites := by
    intro w m
    rcases Finset.mem_insert.mp m with rfl|h
    · simp [whites,ar.wedge.1,ar.wedge.2.1]
    · simp [whites,tip h,(wm (bad h).1).2.2]
  have sizes := Finset.card_le_card sub
  rw [Finset.card_insert_of_not_mem zX] at sizes
  have wh := face_whites P q
  have len := (G.facial _ (List.mem_toFinset.mp q.property)).2
  have wn : whites.card = (q.val.filter P.part).length :=
    List.toFinset_card_of_nodup ((G.facial _ (List.mem_toFinset.mp q.property)).1.filter _)
  by_cases small : X.card ≤ 1
  · omega
  obtain ⟨a,am,d,dm,ad⟩ := Finset.one_lt_card.mp (show 1 < X.card by omega)
  have am' := wm (bad am).1
  have dm' := wm (bad dm).1
  obtain ⟨b,bq,bl,pure⟩ := compensate_two P r ar (tip am) (tip dm) ad
    (fun eq => zX (eq ▸ am)) (fun eq => zX (eq ▸ dm)) am'.2.2 dm'.2.2 am'.1 dm'.1
  have rad := height_of_radius P r bq
  simp [phase,bl] at rad
  have low : level P r b ≤ j+1 := by unfold level; omega
  have pos := Finset.card_pos.mpr (show B.Nonempty from ⟨b,Finset.mem_filter.mpr ⟨by simp,pure,low,bl⟩⟩)
  omega


/-- An exposed white known to be on the root side uses one of the two
source rays and leaves at most one ordinary ear on the opposite side. -/
theorem split_ordinary_ear_budget_of_root_white {K : ℕ} {s : Face G → Bool} {z : Fin n}
    (sq : r.val.length = 4) (white : P.part z = true)
    (lev : level P r z ≤ K)
    (above : ∀ g : Face G, z ∈ g.val → 6*K < height P r (corner g))
    (root : ¬Strict s (!s r) z) :
    (ordinaryEars P r s K).card ≤ 1 := by
  classical
  have used : z ∉ ordinaryEars P r s K := fun mem =>
    root ((Finset.mem_filter.mp (Finset.mem_filter.mp mem).1).2.1)
  have bound := Branch411.ears P r K sq (W := insert z (ordinaryEars P r s K)) (by
    intro w mem
    rcases Finset.mem_insert.mp mem with rfl|mem
    · exact ⟨white,lev,above⟩
    · obtain ⟨lw,ex⟩ := Finset.mem_filter.mp mem
      obtain ⟨_,lo,wh⟩ := (Finset.mem_filter.mp lw).2
      exact ⟨wh,lo,ex⟩)
  rw [Finset.card_insert_of_not_mem used] at bound
  omega

/-- The restored old high shore has width at most twelve. The bound is
nine if the restored black tip stays on the root side, or if there is
at most one ordinary low ear on the nonroot side. -/
theorem split_high_perimeter {q t p : Face G} {k K : ℕ} {f h : Fin n → ℚ}
    {b w : Fin n} {s : Face G → Bool} (M : Perfect G)
    (sq : r.val.length = 4) (kp : 0 < K) (qH : height P r (corner q) = 6*(K+1))
    (rep : Repaired P r k q f) (bands : Branch330.InwardBands P r h)
    (below : ∀ x, level P r x < K+1 → h x = Branch600.initial P r x)
    (mv : Inward P r t p b w) (split : s t ≠ s p)
    (bl : level P r b = K+1) (wl : level P r w = K+1)
    (first : ∀ x, level P r x = K+1 → h x = Branch600.initial P r x -
      (if x = b then 1 else 0) - (if x = w then 1 else 0))
    (flat : ∀ e : Edge G, BondEdge s e →
      combine (Branch600.initial P r) f h (src G e) = (K : ℚ) ∧
      combine (Branch600.initial P r) f h (dst G e) = (K : ℚ))
    (zero : charge P s (!s r) = 0)
    (matched : ∀ a x, Strict s a x → Strict s a (M.mate x)) :
    let R := splitHighShore P r K s p b
    boundaryLength (G := G) R ≤
      3 * ((ordinaryEars P r s K).card+1+(if s p = !s r then 1 else 0)) ∧
    boundaryLength (G := G) R ≤ 12 ∧
    (s p = s r ∨ (ordinaryEars P r s K).card ≤ 1 → boundaryLength (G := G) R ≤ 9) ∧
    ((∀ g : Face G, height P r (corner g) ≤ 6*K → s g = s r) →
      boundaryLength (G := G) R ≤
        3 * ((ordinaryEars P r s K).card+(if s p = !s r then 1 else 0))) := by
  classical
  dsimp only
  let R := splitHighShore P r K s p b
  let c := !s r
  obtain ⟨hi,closed,mixed⟩ :=
    splitHighShore_closed P r M qH rep bands mv split bl wl first flat matched
  have balance := corrected_charge P r (K+1) R s c hi closed
  let B := Branch411.lowPure P r s c K false
  let W := Branch411.lowPure P r s c K true
  let delta : ℤ := if s p = c then 1 else 0
  have corr : correction P s c R = (B.card : ℤ) - W.card - delta := by
    have count (a : Bool) : ((Branch411.lowPure P r s c K a).card : ℤ) =
        ∑ x : Fin n, if Strict s c x ∧ level P r x ≤ K ∧ P.part x = a then 1 else 0 := by
      simp [Branch411.lowPure]
    have single : delta = ∑ x : Fin n, if x = b then delta else 0 := by simp
    change correction P s c R =
      ((Branch411.lowPure P r s c K false).card : ℤ) -
        (Branch411.lowPure P r s c K true).card - delta
    rw [count,count,single,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
    unfold correction
    apply Finset.sum_congr rfl
    intro x _
    by_cases xb : x = b
    · subst x
      have low : ¬level P r b ≤ K := by omega
      by_cases sb : s p = c
      · simp [R,splitHighShore,bl,mixed,mv.start.black,low,delta,sb,c,spin]
      · simp [R,splitHighShore,bl,mixed,mv.start.black,low,delta,sb,c,spin]
    by_cases pure : Strict s c x <;> by_cases low : level P r x ≤ K <;>
      cases col : P.part x <;>
      simp [R,splitHighShore,xb,pure,low,col,spin,c,show (K+1 ≤ level P r x) ↔ ¬level P r x ≤ K by omega]
  rw [show charge P s c = 0 from zero,corr] at balance
  have defect : W.card ≤ B.card + (ordinaryEars P r s K).card+1 := by
    obtain ⟨j,rfl⟩ : ∃ j, K = j+1 := ⟨K-1,by omega⟩
    have agree : ∀ x, level P r x ≤ j → combine (Branch600.initial P r) f h x = f x :=
      fun x lo => by simp [combine,below x (by omega)]
    have low := low_shore_of_agree_below P r rep j s agree (by simpa [Nat.cast_succ] using flat)
    exact split_exceptional_defect P r rep j s low
  have ears := ordinary_ear_budget P r s K sq
  have whiteDefect (lowRoot : ∀ g : Face G, height P r (corner g) ≤ 6*K → s g = s r) :
      W.card ≤ (ordinaryEars P r s K).card := by
    apply Finset.card_le_card
    intro x mem
    have pure := (Finset.mem_filter.mp mem).2.1
    apply Finset.mem_filter.mpr
    refine ⟨mem,?_⟩
    intro g gx
    apply lt_of_not_ge
    intro ht
    have wrong := (lowRoot g ht).symm.trans (pure g gx)
    cases hc : s r <;> simp [c,hc] at wrong
  change boundaryLength (G := G) R ≤
    3 * ((ordinaryEars P r s K).card+1+(if s p = !s r then 1 else 0)) ∧
    boundaryLength (G := G) R ≤ 12 ∧
    (s p = s r ∨ (ordinaryEars P r s K).card ≤ 1 → boundaryLength (G := G) R ≤ 9) ∧
    ((∀ g : Face G, height P r (corner g) ≤ 6*K → s g = s r) →
      boundaryLength (G := G) R ≤
        3 * ((ordinaryEars P r s K).card+(if s p = !s r then 1 else 0)))
  by_cases sp : s p = c
  · have dl : delta = 1 := by simp [delta,sp]
    rw [dl] at balance
    have sp' : s p = !s r := sp
    simp only [sp',if_true]
    refine ⟨by omega,by omega,?_,?_⟩
    · intro bound
      rcases bound with root|ear
      · cases h : s r <;> simp [h] at root
      · omega
    · intro lowRoot
      have := whiteDefect lowRoot
      omega
  · have dl : delta = 0 := by simp [delta,sp]
    rw [dl] at balance
    have sp' : s p ≠ !s r := sp
    simp only [sp',if_false,add_zero]
    refine ⟨by omega,by omega,fun _ => by omega,?_⟩
    intro lowRoot
    have := whiteDefect lowRoot
    omega

/-- The inward saddle supplies an exposed white arrival. If that saddle
is on the root shore, its incoming ray cannot contribute an ordinary
ear to the opposite shore. -/
theorem split_inward_root_ordinary_ears {t : Face G} {K : ℕ} {s : Face G → Bool}
    (sq : r.val.length = 4) (ts : 2 ≤ arity P r t)
    (tH : height P r (corner t) = 6*(K+1)) (root : s t = s r) :
    (ordinaryEars P r s K).card ≤ 1 := by
  obtain ⟨z,wedge⟩ := saddle_has_wedge P r ts
  obtain ⟨p,u,fan,arr⟩ := low_wedge_predecessor P r wedge
  have pH : height P r (corner p) = 6*K := by
    have rise := arr.unitRise
    omega
  have zl : level P r z = K := by
    have lev := (arrival_levels P r fan arr).2.1
    omega
  have exposedZ : ∀ g : Face G, z ∈ g.val → 6*K < height P r (corner g) := by
    intro g zg
    by_cases gt : g = t
    · rw [gt,tH]
      omega
    have ug := other_corners_shared (G.symmetric _ _ arr.across) arr.wedge.1 arr.leftNew zg gt
    have gp : g ≠ p := fun eq => arr.leftOld (eq ▸ zg)
    have next := fan.2.2 g ug gp
    omega
  apply split_ordinary_ear_budget_of_root_white P r sq wedge.2.1 zl.le exposedZ
  intro pure
  have wrong := root.symm.trans (pure t wedge.1)
  cases hh : s r <;> simp [hh] at wrong

/-- Every split at simultaneous saddle height restores to at most nine
old boundary edges. When the restored black tip is counted, the inward
saddle is on the root shore, which removes an ordinary-ear contribution. -/
theorem split_high_perimeter_nine {q t p : Face G} {k K : ℕ} {f h : Fin n → ℚ}
    {b w : Fin n} {s : Face G → Bool} (M : Perfect G)
    (sq : r.val.length = 4) (kp : 0 < K) (ts : 2 ≤ arity P r t)
    (qH : height P r (corner q) = 6*(K+1)) (tH : height P r (corner t) = 6*(K+1))
    (rep : Repaired P r k q f) (bands : Branch330.InwardBands P r h)
    (below : ∀ x, level P r x < K+1 → h x = Branch600.initial P r x)
    (mv : Inward P r t p b w) (split : s t ≠ s p)
    (bl : level P r b = K+1) (wl : level P r w = K+1)
    (first : ∀ x, level P r x = K+1 → h x = Branch600.initial P r x -
      (if x = b then 1 else 0) - (if x = w then 1 else 0))
    (flat : ∀ e : Edge G, BondEdge s e →
      combine (Branch600.initial P r) f h (src G e) = (K : ℚ) ∧
      combine (Branch600.initial P r) f h (dst G e) = (K : ℚ))
    (zero : charge P s (!s r) = 0)
    (matched : ∀ a x, Strict s a x → Strict s a (M.mate x)) :
    boundaryLength (G := G) (splitHighShore P r K s p b) ≤ 9 := by
  have bound := (split_high_perimeter P r M sq kp qH rep bands below mv split bl wl
    first flat zero matched).2.2.1
  by_cases root : s p = s r
  · exact bound (Or.inl root)
  · have tr : s t = s r := by
      cases hh : s r <;> cases hp : s p <;> cases ht : s t <;> simp_all
    exact bound (Or.inr (split_inward_root_ordinary_ears P r sq ts tH tr))

/-- At the terminal altitude of a downward repair, the only old low
corner that can differ from the root is that terminal itself. -/
private theorem split_terminal_low_corners {q : Face G} {k K : ℕ} {f : Fin n → ℚ}
    (pos : 0 < K) (qH : height P r (corner q) = 6*K)
    (rep : Repaired P r k q f) {s : Face G → Bool}
    (lower : ∀ x, f x < (K : ℚ) → Strict s (s r) x)
    (side : s q = s r) :
    ∀ g : Face G, height P r (corner g) ≤ 6*K → s g = s r := by
  classical
  obtain ⟨j,rfl⟩ : ∃ j, K = j+1 := ⟨K-1,by omega⟩
  cases rep with
  | root => simp [root_height] at qH
  | @extend k p u q z f rep fan ar =>
    let F := rhombusPotential f u z
    have pH : height P r (corner p) = 6*j := by have rise := ar.unitRise; omega
    obtain ⟨hu,hz,leg,_⟩ := arrival_levels P r fan ar
    have uk : level P r u = j := by omega
    have zk : level P r z = j := by omega
    have unchanged {x : Fin n} (lx : level P r x = j) (xu : x ≠ u) (xz : x ≠ z) :
        F x = (j : ℚ) := by
      have old := (rep.invariants P r).2.1 x (by omega)
      simp [F,rhombusPotential,old,Branch411.initial,lx,xu,xz]
    have rootU : Strict s (s r) u := by
      intro g ug
      obtain ⟨x,tx,tg⟩ := common_edge_at_vertex (List.mem_toFinset.mp p.property)
        (List.mem_toFinset.mp g.property) fan.2.1 ug
      have xz : x ≠ z := fun eq => ar.leftOld (eq ▸ (touch_ends tx).2)
      have near := touch_adj (List.mem_toFinset.mp p.property) tx
      have xu : x ≠ u := (unequal G (dartOf G near)).symm
      have xj := (leg x near xz).trans (hu.symm.trans uk)
      have small : F x < ((j+1 : ℕ) : ℚ) := by
        rw [unchanged xj xu xz,Nat.cast_succ]
        linarith
      exact lower x small g (touch_ends tg).2
    intro g gh
    by_cases gr : g = r
    · rw [gr]
    by_cases gq : g = q
    · exact gq ▸ side
    obtain ⟨x,xg,lo⟩ := lower_incident_center P r gr
    have xl : level P r x ≤ j := by unfold level; omega
    rcases lt_or_eq_of_le xl with tiny|last
    · have range := (rep.extend fan ar).range P r x
      change F x = _ ∨ F x = _ at range
      have hle : (level P r x : ℚ)+1 ≤ j := by exact_mod_cast tiny
      have small : F x < ((j+1 : ℕ) : ℚ) := by
        rw [Nat.cast_succ]
        rcases range with eq|eq <;> unfold Branch411.initial at eq <;> linarith
      exact lower x small g xg
    by_cases xu : x = u
    · exact rootU g (xu ▸ xg)
    by_cases xz : x = z
    · exact rootU g (other_corners_shared (G.symmetric _ _ ar.across)
        ar.wedge.1 ar.leftNew (xz ▸ xg) gq)
    exact lower x (by change F x < _; rw [unchanged last xu xz,Nat.cast_succ]; linarith) g xg

/-- If the descent saddle is on the root shore, the last downward move
carries that side back to its source face at the missed altitude. -/
private theorem split_low_corners_of_root_descent {q : Face G} {k K : ℕ} {f F : Fin n → ℚ}
    (kp : 0 < K) (qH : height P r (corner q) = 6*(K+1))
    (rep : Repaired P r k q f) {s : Face G → Bool}
    (agree : ∀ x, level P r x ≤ K → F x = f x)
    (flat : ∀ e : Edge G, BondEdge s e → F (src G e) = (K : ℚ) ∧ F (dst G e) = (K : ℚ))
    (root : s q = s r) :
    ∀ g : Face G, height P r (corner g) ≤ 6*K → s g = s r := by
  classical
  have lower : ∀ x, f x < (K : ℚ) → Strict s (s r) x := by
    obtain ⟨j,rfl⟩ : ∃ j, K = j+1 := ⟨K-1,by omega⟩
    rw [Nat.cast_succ]
    exact low_shore_of_agree_below P r rep j s (fun x h => agree x (by omega))
      (by simpa [Nat.cast_succ] using flat)
  cases rep with
  | root => simp [root_height] at qH
  | @extend k p u q z old rep fan ar =>
    have pH : height P r (corner p) = 6*K := by have rise := ar.unitRise; omega
    obtain ⟨hu,hz,_,_⟩ := arrival_levels P r fan ar
    have uk : level P r u = K := by omega
    have zk : level P r z = K := by omega
    have cut : BoundaryAt s (fun x => if F x = (K : ℚ) then 0 else 1) 0 :=
      fun e cross => by simp [(flat e cross).1,(flat e cross).2]
    have bw : u ≠ z := unequal G (dartOf G ar.across)
    have valU : F u = (K : ℚ)+1 := by
      rw [agree u uk.le]
      have fixed := (rep.invariants P r).2.1 u (by omega)
      simp [rhombusPotential,fixed,Branch411.initial,uk,bw]
    have valZ : F z = (K : ℚ)+1 := by
      rw [agree z zk.le]
      have fixed := (rep.invariants P r).2.1 z (by omega)
      simp [rhombusPotential,fixed,Branch411.initial,zk,bw.symm]
    obtain ⟨g,_,_,ug,zg,_,_⟩ := edge_faces ar.across
    have pu := strict_off_level cut (x := u) (by simp [valU]) fan.2.1
    have pz := strict_off_level cut (x := z) (by simp [valZ]) ar.wedge.1
    have sp : s p = s r := (pu g ug).symm.trans ((pz g zg).trans root)
    apply split_terminal_low_corners P r kp pH rep (s := s) ?_ sp
    intro x before
    have lx : level P r x < K := by
      rcases rep.range P r x with eq|eq <;> unfold Branch411.initial at eq <;>
        exact_mod_cast (show (level P r x : ℚ) < (K : ℚ) by linarith)
    have xu : x ≠ u := fun eq => by rw [eq,uk] at lx; omega
    have xz : x ≠ z := fun eq => by rw [eq,zk] at lx; omega
    exact lower x (by simpa [rhombusPotential,xu,xz] using before)

/-- An ordinary lower ear comes from one of the two terminal rays at the
simultaneous height. The inward terminal's low white touches its mixed
black tip, so it cannot itself be pure on either shore. -/
private theorem split_no_ordinary_ears_of_root_descent {q t p : Face G}
    {K : ℕ} {b w : Fin n} {s : Face G → Bool} (sq : r.val.length = 4)
    (qt : q ≠ t) (qs : 2 ≤ arity P r q) (ts : 2 ≤ arity P r t)
    (qH : height P r (corner q) = 6*(K+1)) (tH : height P r (corner t) = 6*(K+1))
    (mv : Inward P r t p b w) (split : s t ≠ s p)
    (pureW : Strict s (s p) w) (qRoot : s q = s r) :
    (ordinaryEars P r s K).card = 0 := by
  classical
  obtain ⟨zq,lq⟩ := saddle_has_wedge P r qs
  obtain ⟨zt,lt⟩ := saddle_has_wedge P r ts
  obtain ⟨aq,aqr,aqb,endQ⟩ := saddle_wedge_on_terminal_arm P r qs lq
  obtain ⟨at',atr,atb,endT⟩ := saddle_wedge_on_terminal_arm P r ts lt
  have bases : aq ≠ at' := fun eq => qt (terminal_unique P r endQ (eq.symm ▸ endT)).1
  obtain ⟨jq,pq,uq,armQ,arrQ,_⟩ := endQ
  obtain ⟨jt,pt,ut,armT,arrT,_⟩ := endT
  have jqK : jq = K := by
    have source := arm_height P r armQ
    have rise := arrQ.unitRise
    omega
  have jtK : jt = K := by
    have source := arm_height P r armT
    have rise := arrT.unitRise
    omega
  subst jq jt
  have tMixed : ¬Strict s (!s r) zt := by
    obtain ⟨x,y,xy,tx,ty⟩ := two_neighbors (List.mem_toFinset.mp t.property) lt.1
    have high {v} (touch : Touch t.val zt v) : v ∈ highs P r t false := by
      have black : P.part v = false := by
        simp [P.cross _ _ (touch_adj (List.mem_toFinset.mp t.property) touch),lt.2.1]
      exact (high_mem P r).mpr ⟨(touch_ends touch).2,black,lt.2.2.2 _ touch⟩
    have bm : b ∈ highs P r t false := (high_mem P r).mpr
      ⟨mv.start.onFace,mv.start.black,mv.start.high⟩
    have count := simultaneous_high_black_count P r sq qt.symm ts qs
    have bz : Touch t.val b zt := by
      by_cases bx : b = x
      · exact bx ▸ tx.symm
      by_cases by' : b = y
      · exact by' ▸ ty.symm
      have cap := packing_length [b,x,y] (highs P r t false) (by simp [bx,by',xy])
        (by simp [bm,high tx,high ty])
      simp [count] at cap
    obtain ⟨g,d,gd,bg,zg,bd,zd⟩ := edge_faces (touch_adj (List.mem_toFinset.mp t.property) bz)
    have other : ∃ g : Face G, g ≠ t ∧ b ∈ g.val ∧ zt ∈ g.val := by
      by_cases gt : g = t
      · exact ⟨d,fun eq => gd (gt.trans eq.symm),bd,zd⟩
      · exact ⟨g,gt,bg,zg⟩
    obtain ⟨g,gt,bg,zg⟩ := other
    have wg := other_corners_shared mv.across mv.start.onFace ((mv.tips P r t).1.mpr rfl).2 bg gt
    intro pure
    exact split ((pure t lt.1).trans ((pure g zg).symm.trans (pureW g wg)))
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_of_forall_not_mem
  intro z mem
  have pure := ((Finset.mem_filter.mp (Finset.mem_filter.mp mem).1).2.1)
  obtain ⟨o,v,fan,oh,vz,zo⟩ := ordinary_ear_fan P r mem
  obtain ⟨a,j,arm,lev⟩ := every_fan_on_arm P r fan
  have jK : j = K := by omega
  subst j
  have which : a = aq ∨ a = at' := by
    by_contra no
    have nqa : a ≠ aq := fun eq => no (Or.inl eq)
    have nta : a ≠ at' := fun eq => no (Or.inr eq)
    let black := r.val.filter (fun x => !P.part x)
    have count : black.length = 2 := by
      have sum := (List.filter_append_perm P.part r.val).length_eq
      have w := face_whites P r
      simp only [List.length_append] at sum
      change _ + black.length = _ at sum
      omega
    have start := arm.base_fan P r
    have cap := packing_length [a,aq,at'] black (by simp [nqa,nta,bases])
      (by simp [black,start.1,start.2.1,aqr,aqb,atr,atb])
    simp [count] at cap
  rcases which with rfl|rfl
  · obtain ⟨rfl,rfl⟩ := arm.deterministic P r armQ
    have eq := next_white_unique fan.2.1 vz arrQ.across zo arrQ.leftOld
    subst z
    have wrong := qRoot.symm.trans (pure q lq.1)
    cases hc : s r <;> simp [hc] at wrong
  · obtain ⟨rfl,rfl⟩ := arm.deterministic P r armT
    have eq := next_white_unique fan.2.1 vz arrT.across zo arrT.leftOld
    exact tMixed (eq ▸ pure)

/-- The descent saddle of an actual split is on the nonroot shore.
Otherwise its last repair and the two terminal rays leave no ordinary
ear or exceptional low defect to balance the restored high shore. -/
theorem split_descent_saddle_nonroot {q t p : Face G} {k K : ℕ} {f h : Fin n → ℚ}
    {b w : Fin n} {s : Face G → Bool} (M : Perfect G)
    (sq : r.val.length = 4) (kp : 0 < K) (qt : q ≠ t)
    (qs : 2 ≤ arity P r q) (ts : 2 ≤ arity P r t)
    (qH : height P r (corner q) = 6*(K+1)) (tH : height P r (corner t) = 6*(K+1))
    (rep : Repaired P r k q f) (bands : Branch330.InwardBands P r h)
    (below : ∀ x, level P r x < K+1 → h x = Branch600.initial P r x)
    (mv : Inward P r t p b w) (split : s t ≠ s p)
    (bl : level P r b = K+1) (wl : level P r w = K+1)
    (first : ∀ x, level P r x = K+1 → h x = Branch600.initial P r x -
      (if x = b then 1 else 0) - (if x = w then 1 else 0))
    (flat : ∀ e : Edge G, BondEdge s e →
      combine (Branch600.initial P r) f h (src G e) = (K : ℚ) ∧
      combine (Branch600.initial P r) f h (dst G e) = (K : ℚ))
    (zero : charge P s (!s r) = 0)
    (matched : ∀ a x, Strict s a x → Strict s a (M.mate x))
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x)) :
    s q = !s r := by
  classical
  by_contra notOpp
  have root : s q = s r := by cases e : s q <;> cases z : s r <;> simp_all
  obtain ⟨_,pureW,_,_,_,_⟩ := simultaneous_split_ports P r M qH rep mv split bl wl first flat matched
  have ears := split_no_ordinary_ears_of_root_descent P r sq qt qs ts qH tH mv split pureW root
  have agree : ∀ x, level P r x ≤ K → combine (Branch600.initial P r) f h x = f x :=
    fun x lo => by simp [combine,below x (by omega)]
  have low := split_low_corners_of_root_descent P r kp qH rep agree flat root
  have width := (split_high_perimeter P r M sq kp qH rep bands below mv split bl wl
    first flat zero matched).2.2.2 low
  let R := splitHighShore P r K s p b
  change boundaryLength (G := G) R ≤ _ at width
  rw [ears,zero_add] at width
  obtain ⟨x,xr⟩ := List.exists_mem_of_length_pos (l := r.val) (by rw [sq]; decide)
  obtain ⟨y,_,_,ty,_⟩ := two_neighbors (List.mem_toFinset.mp r.property) xr
  have xy : x ≠ y := unequal G (dartOf G (touch_adj (List.mem_toFinset.mp r.property) ty))
  have out {v} (vr : v ∈ r.val) : R v = false := by
    have ht := incident_height (P := P) vr
    have lev : ¬K+1 ≤ level P r v := by
      unfold level
      cases c : P.part v <;> simp [phase,c] at ht <;> omega
    simp [R,splitHighShore,lev]
  by_cases hp : s p = !s r
  · have bw : b ≠ w := unequal G (dartOf G mv.across)
    have rb : R b = true := by simp [R,splitHighShore,bl,hp]
    have rw' : R w = true := by
      have pw : Strict s (!s r) w := hp ▸ pureW
      simp [R,splitHighShore,wl,bw.symm,pw]
    have lower := at_least_three_crossings (G := G) R ⟨b,rb⟩ ⟨x,out xr⟩
    simp [hp] at width
    exact noThree ⟨R,by omega,⟨b,w,rb,rw',bw⟩,
      ⟨x,y,by simp [out xr],by simp [out (touch_ends ty).2],xy⟩⟩
  · have ht : s t = !s r := by cases e : s p <;> cases u : s t <;> cases v : s r <;> simp_all
    obtain ⟨_,v,vm,vb,pure⟩ :=
      simultaneous_split_retained_high P r sq qt qs ts qH tH rep mv first flat
    obtain ⟨vg,col,high⟩ := (high_mem P r).mp vm
    have radius := height_of_radius P r vg
    simp [phase,col,tH] at radius
    have vl : level P r v = K+1 := by unfold level; omega
    have rv : R v = true := by
      have pv : Strict s (!s r) v := ht ▸ pure
      simp [R,splitHighShore,vl,vb,pv]
    have lower := at_least_three_crossings (G := G) R ⟨v,rv⟩ ⟨x,out xr⟩
    simp [hp] at width
    omega

#print axioms splitHighShore_closed
#print axioms split_ordinary_ear_budget_of_root_white
#print axioms split_high_perimeter
#print axioms split_high_perimeter_nine
#print axioms split_descent_saddle_nonroot
end HeZhang.FacialMap.Sphere.Branch222
