import HeZhangSphere.Branch222FractionalCutTrace

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600 Branch330
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- A permitted terminal edge may touch only the bottom band.
Every other edge must have an actual corner strictly above it. -/
def RelayGateAbove (k : ℕ) (allowed : Edge G → Prop) (e : Edge G) : Prop :=
  allowed e ∨ ∃ g ∈ sides e, 6*k < height P r (corner g)

def AboveRelayStep (k : ℕ) (guard : Prop) (allowed : Edge G → Prop) (c : Face G → ZMod 3) (i j : ZMod 3)
    (x y : Face G) : Prop :=
  ∃ e : Edge G, sides e = {x,y} ∧
    ((c x = i ∧ c y = j ∧ ¬selected P r e) ∨ (c x = j ∧ c y = i ∧ selected P r e)) ∧
    6*k ≤ height P r (corner x) ∧ 6*k ≤ height P r (corner y) ∧
    (guard → RelayGateAbove P r k allowed e)

def AboveRelayPath (k : ℕ) (c : Face G → ZMod 3) (i j : ZMod 3) (x y : Face G)
    (guard : Prop := False) (allowed : Edge G → Prop := fun _ => False) : Prop :=
  6*k ≤ height P r (corner x) ∧ Relation.ReflTransGen (AboveRelayStep P r k guard allowed c i j) x y

theorem AboveRelayPath.last {k c i j x y guard allowed} (path : AboveRelayPath P r k c i j x y guard allowed) :
    6*k ≤ height P r (corner y) := by
  cases path.2 with
  | refl => exact path.1
  | tail _ h =>
    obtain ⟨_,_,_,_,upper,_⟩ := h
    exact upper

private theorem AboveRelayPath.trans {k c i j x y z guard allowed} (a : AboveRelayPath P r k c i j x y guard allowed)
    (b : AboveRelayPath P r k c i j y z guard allowed) : AboveRelayPath P r k c i j x z guard allowed :=
  ⟨a.1,a.2.trans b.2⟩

private theorem AboveRelayPath.tail {k c i j x y z guard allowed} (a : AboveRelayPath P r k c i j x y guard allowed)
    {e : Edge G} (side : sides e = {y,z})
    (tag : (c y = i ∧ c z = j ∧ ¬selected P r e) ∨ (c y = j ∧ c z = i ∧ selected P r e))
    (top : 6*k ≤ height P r (corner z)) (gate : guard → RelayGateAbove P r k allowed e) :
    AboveRelayPath P r k c i j x z guard allowed := ⟨a.1,a.2.tail ⟨e,side,tag,a.last P r,top,gate⟩⟩

private theorem AboveRelayPath.reverse {k c i j x y guard allowed} (a : AboveRelayPath P r k c i j x y guard allowed) :
    AboveRelayPath P r k c j i y x guard allowed := by
  refine ⟨a.last P r,?_⟩
  obtain ⟨_,path⟩ := a
  induction path with
  | refl => exact .refl
  | tail _ arc ih =>
    obtain ⟨e,side,tag,h₁,h₂,gate⟩ := arc
    exact ih.head ⟨e,by simpa [Finset.pair_comm] using side,
      tag.imp (fun ⟨a,b,d⟩ => ⟨b,a,d⟩) (fun ⟨a,b,d⟩ => ⟨b,a,d⟩),h₂,h₁,gate⟩

private theorem AscendingRelayPath.above {k c i j x y guard allowed} (ij : i ≠ j)
    (a : AscendingRelayPath P r c i j x y) (start : 6*k ≤ height P r (corner x))
    (clear : guard → 6*k < height P r (corner x)) :
    AboveRelayPath P r k c i j x y guard allowed ∧ (guard → 6*k < height P r (corner y)) := by
  induction a with
  | refl => exact ⟨⟨start,.refl⟩,clear⟩
  | @tail u v _ arc ih =>
    have prev := ih.1.last P r
    obtain ⟨⟨e,es,tag⟩,step⟩ := arc
    have vm := height_mod P r (corner v)
    have um := height_mod P r (corner u)
    simp only [phase] at vm um
    have forward : height P r (corner u) ≤ height P r (corner v) := by
      rcases tag with ⟨ui,vj,_⟩|⟨uj,vi,_⟩
      · simp [relayRank,ui,vj,ij] at step
        omega
      · simp [relayRank,uj,vi,ij] at step
        omega
    have clearNext (h : guard) := (ih.2 h).trans_le forward
    exact ⟨ih.1.tail P r es tag (prev.trans forward) (fun h => .inr ⟨v,by simp [es],clearNext h⟩),clearNext⟩

/-- Loop erasure retains the actual edge restrictions of the
alternating walk as well as its bound on vertex height. -/
theorem above_relay_walk {k c i j x y guard allowed} (a : AboveRelayPath P r k c i j x y guard allowed) :
    ∃ vs es, RelayWalk P r c i j x y vs es ∧ vs.Nodup ∧
      (∀ g ∈ vs, 6*k ≤ height P r (corner g)) ∧
      (∀ e ∈ es, guard → RelayGateAbove P r k allowed e) := by
  have suffix {u v} {vs es} (w : RelayWalk P r c i j u v vs es) (nd : vs.Nodup)
      (above : ∀ g ∈ vs, 6*k ≤ height P r (corner g))
      (clear : ∀ e ∈ es, guard → RelayGateAbove P r k allowed e) {z} (zv : z ∈ vs) :
      ∃ us ds, RelayWalk P r c i j z v us ds ∧ us.Nodup ∧ (∀ g ∈ us, 6*k ≤ height P r (corner g)) ∧
        (∀ e ∈ ds, guard → RelayGateAbove P r k allowed e) := by
    induction w with
    | nil u =>
      obtain rfl := List.mem_singleton.mp zv
      exact ⟨_,[],.nil _,nd,above,clear⟩
    | cons edge tag tail ih =>
      rcases List.mem_cons.mp zv with rfl|hv
      · exact ⟨_,_,.cons edge tag tail,nd,above,clear⟩
      · exact ih (List.nodup_cons.mp nd).2 (fun g hg => above g (List.mem_cons_of_mem _ hg))
          (fun e on => clear e (List.mem_cons_of_mem _ on)) hv
  obtain ⟨start,path⟩ := a
  induction path using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[_],[],.nil _,by simp,by simpa using start,by simp⟩
  | @head u v arc _ ih =>
    obtain ⟨e,on,state,lo,mid,gate⟩ := arc
    obtain ⟨vs,es,walk,nd,above,clear⟩ := ih mid
    by_cases again : u ∈ vs
    · exact suffix walk nd above clear again
    · refine ⟨_,_,.cons on state walk,List.nodup_cons.mpr ⟨again,nd⟩,?_,?_⟩
      · intro g hg
        rcases List.mem_cons.mp hg with rfl|inside
        · exact lo
        · exact above g inside
      · intro d hd
        rcases List.mem_cons.mp hd with rfl|inside
        · exact gate
        · exact clear d inside

private theorem strand_to_peak_above {c : Face G → ZMod 3} (proper : ∀ e, c (left G e) ≠ c (right G e))
    {i j : ZMod 3} (ij : i ≠ j) (k : ℕ) {guard : Prop} {allowed : Edge G → Prop} {t : Face G} {w : Fin n} (tag : c t = j)
    (ht : 6*k ≤ height P r (corner t)) (clear : guard → 6*k < height P r (corner t))
    (arm : Strand P r t (center w)) :
    ∃ q, c q = j ∧ AboveRelayPath P r k c i j t q guard allowed ∧ PeakPort P r c i q w := by
  obtain ⟨q,tag',walk,form⟩ := strand_ascending_front P r proper ij tag arm
  refine ⟨q,tag',(walk.above P r ij ht clear).1,?_⟩
  rcases form with ⟨wedge,peak⟩|⟨b,wedge,adj,peak⟩
  · exact .black wedge peak
  have out := white_end_outside P r wedge adj peak
  exact .white wedge.black adj wedge.onFace out peak (fun g bg wg _ =>
    white_end_leg P r wedge adj out bg (fun eq => out (eq.symm ▸ wg)))

private theorem remaining_color (i j a b : ZMod 3) (ij : i ≠ j) (ia : i ≠ a) (ja : j ≠ a)
    (bi : b ≠ i) (ba : b ≠ a) : b = j := by
  have finite : ∀ (i j a b : Fin 3), i ≠ j → i ≠ a → j ≠ a → b ≠ i → b ≠ a → b = j := by
    intro i j a b ij ia ja bi ba
    omega
  exact finite i j a b ij ia ja bi ba

/-- The routes from the external peaks through their saddles to the
fractional port stay at or above the original floor of their own saddle. -/
theorem mixed_port_above {c : Face G → ZMod 3} (proper : ∀ e, c (left G e) ≠ c (right G e))
    {i j : ZMod 3} (ij : i ≠ j) (ir : i ≠ c r) (jr : j ≠ c r)
    {v w : Fin n} {p : Face G} (pi : c p = i) (peak : CenterPeak P r w) (m : MixedPort P r v p w)
    (k : ℕ) (bound : k ≤ level P r v) {guard : Prop} {allowed : Edge G → Prop}
    (clear : guard → k < level P r w ∧ ∀ x, CenterPeak P r x → x = w)
    (bottom : ∀ e, atVertex v e → selected P r e → allowed e) :
    ∃ q, c q = j ∧ AboveRelayPath P r k c i j p q guard allowed ∧ PeakPort P r c i q w := by
  cases m with
  | @third v w p g L a b d ab ad bd h xi xout ap shared =>
    have gi := (ap.endpoint P r c proper).1.symm.trans pi
    have hd (l : Fin 3) : 6*k ≤ height P r (corner (L.face l)) := by
      have kv := (third_base_levels P r L a h).1
      rw [h.flat _ (L.incident l)]
      omega
    have above {t : Face G} {l : Fin 3} (al : a ≠ l) (xt : L.nbr l ∈ t.val) :
        6*k ≤ height P r (corner t) := by
      have lev := (third_side_high P r h ((L.touches a l).mpr al)).2
      have rad := height_of_radius P r xt
      have white : P.part (L.nbr l) = true := by simp [P.cross _ _ (L.adjacent l),h.black]
      simp [phase,white] at rad
      have base := hd a
      omega
    have strictTip {z : Face G} {l : Fin 3} (al : a ≠ l) (xz : L.nbr l ∈ z.val) (bz : v ∉ z.val) :
        guard → 6*k < height P r (corner z) := by
      intro clearHyp
      by_cases lower : k < level P r v
      · have vw := third_side_high P r h ((L.touches a l).mpr al)
        have rad := height_of_radius P r xz
        have white : P.part (L.nbr l) = true := by simp [P.cross _ _ (L.adjacent l),h.black]
        have kv := (third_base_levels P r L a h).1
        have mod := height_mod P r (corner (L.face a))
        simp [phase,white] at rad mod
        omega
      · rcases third_entrance P r h ((L.touches a l).mpr al) with top|⟨z',xz',bz',rise,_⟩
        · have yw := (clear clearHyp).2 _ top
          have wh := (third_side_high P r h ((L.touches a l).mpr al)).2
          rw [yw] at wh
          have kw := (clear clearHyp).1
          have kv := (third_base_levels P r L a h).1
          have md := height_mod P r (corner (L.face a))
          simp [phase] at md
          unfold level at kw
          omega
        · have same : z = z' :=
            Classical.byContradiction (fun ne => bz
              (other_corners_shared (G.symmetric _ _ (L.adjacent l)) xz' bz' xz ne))
          rw [same,rise]
          exact (hd a).trans_lt (Nat.lt_add_of_pos_right (by decide))
    have path : AboveRelayPath P r k c i j p g guard allowed :=
      (((strand_ascending P r proper ij.symm gi ap).above P r ij.symm (above ab xi)
        (strictTip ab xi xout)).1).reverse P r
    have ak := third_base_color P r h c proper
    have same := tip_color L c proper xi xout
    have ai := same.symm.trans gi
    have sep {x y : Fin 3} (ne : x ≠ y) : c (L.face x) ≠ c (L.face y) :=
      fun e => ne (L.faces (around_distinct G c proper (L.incident x) (L.incident y) e))
    have dj := remaining_color i j (c r) (c (L.face d)) ij ir jr (ai ▸ sep bd.symm) (ak ▸ sep ad.symm)
    obtain ⟨e,es,en⟩ := third_short_relay_port P r L ab bd h xi xout
    obtain ⟨base,bs,bo⟩ := third_relay_base P r L ab ad bd h
    have lower := path.tail P r es (.inl ⟨gi,dj,en⟩) (hd d)
      (fun h => .inr ⟨g,by simp [es],strictTip ab xi xout h⟩)
    cases shared with
    | short eq =>
      subst w
      refine ⟨L.face d,dj,lower,.white h.black (L.adjacent d) (L.incident d)
        (fun h => (neighbor_on_corner L d d).mp h rfl) peak ?_⟩
      intro u bu _ ui
      have eq := around_distinct G c proper bu (L.incident b) (ui.trans ai.symm)
      subst u
      exact ⟨base,by simpa [Finset.pair_comm] using bs,bo⟩
    | @long t xt out arm =>
      have tj := (tip_color L c proper xt out).trans dj
      obtain ⟨f,fs,fn⟩ := third_short_relay_port P r L ad bd.symm h xt out
      have fs' : sides f = {L.face b,t} := by simpa [Finset.pair_comm] using fs
      have bs' : sides base = {L.face d,L.face b} := by simpa [Finset.pair_comm] using bs
      have contact : atVertex v base := by
        obtain ⟨e,hit,esame⟩ := incident_dual_edge (L.incident b) (L.incident d)
          (fun eq => bd (L.faces eq))
        exact (sides_injective (esame.trans bs.symm)) ▸ hit
      have whole := (lower.tail P r bs' (.inr ⟨dj,ai,bo⟩) (hd b) (fun _ => .inl (bottom _ contact bo))).tail P r
        fs' (.inl ⟨ai,tj,fn⟩) (above ad xt) (fun h => .inr ⟨t,by simp [fs'],strictTip ad xt out h⟩)
      obtain ⟨q,qj,up,last⟩ := strand_to_peak_above P r proper ij k tj (above ad xt) (strictTip ad xt out) arm
      exact ⟨q,qj,whole.trans P r up,last⟩
  | @twoThirds b v w s t g d p h gd bg vg bd vd ap arm =>
    have gi := (ap.endpoint P r c proper).1.symm.trans pi
    have above {a : Face G} (ba : b ∈ a.val) (va : v ∈ a.val) : 6*k < height P r (corner a) := by
      have ne : a ≠ s := fun eq => h.outside (eq ▸ va)
      have gh := h.fan.2.2 a ba ne
      have br := height_of_radius P r h.fan.2.1
      have bh := fan_black_high P r h.fan b h.fan.2.1 h.fan.1
      have gap := centroid_gap r h.across h.fan.1
      simp [phase,h.fan.1] at br
      unfold level at bound
      omega
    have path : AboveRelayPath P r k c i j p g guard allowed :=
      (((strand_ascending P r proper ij.symm gi ap).above P r ij.symm (above bg vg).le
        (fun _ => above bg vg)).1).reverse P r
    have sr := fan_root_color P r c proper h.fan
    have ds : s ≠ d := fun eq => h.outside (eq.symm ▸ vd)
    have di : c d ≠ i := fun eq => gd (around_distinct G c proper bg bd (gi.trans eq.symm))
    have dr : c d ≠ c r := fun eq => ds (around_distinct G c proper h.fan.2.1 bd (sr.trans eq.symm))
    have dj := remaining_color _ _ _ _ ij ir jr di dr
    obtain ⟨e,es,en⟩ := two_thirds_relay_port P r h gd bg vg bd vd
    obtain ⟨q,qj,up,last⟩ := strand_to_peak_above P r proper ij k (guard := guard) dj (above bd vd).le (fun _ => above bd vd) arm
    exact ⟨q,qj,(path.tail P r es (.inl ⟨gi,dj,en⟩) (above bd vd).le
      (fun _ => .inr ⟨d,by simp [es],above bd vd⟩)).trans P r up,last⟩

private theorem peak_bridge_above {k : ℕ} {c : Face G → ZMod 3}
    (proper : ∀ e, c (left G e) ≠ c (right G e))
    {i j : ZMod 3} (ij : i ≠ j) {q t : Face G} {w : Fin n} (qj : c q = j) (ti : c t = i)
    (a : PeakPort P r c i q w) (b : PeakPort P r c j t w)
    (lo : 6*k ≤ height P r (corner q)) (hi : 6*k ≤ height P r (corner t))
    {guard : Prop} {allowed : Edge G → Prop} (clear : guard → k < level P r w) :
    AboveRelayPath P r k c i j q t guard allowed := by
  have qt : q ≠ t := fun e => ij (ti.symm.trans ((congrArg c e).symm.trans qj))
  have white {v : Fin n} (vB : P.part v = false) (adj : w ∈ G.neighbors v) : P.part w = true := by
    simp [P.cross _ _ adj,vB]
  cases a with
  | black qa peak =>
    cases b with
    | black tb _ =>
      obtain ⟨e,es,old⟩ := black_peak_relay P r qa tb peak qt
      have higher (h : guard) : 6*k < height P r (corner q) := by
        have rad := height_of_radius P r qa.onFace
        have b := qa.high
        have wl := clear h
        unfold level at wl
        simp [phase,qa.black] at rad
        omega
      exact ⟨lo,.single ⟨e,es,.inr ⟨qj,ti,old⟩,lo,hi,fun h => .inr ⟨q,by simp [es],higher h⟩⟩⟩
    | white black adj _ _ _ _ =>
      have h := white black adj
      simp [qa.black] at h
  | @white x xb xw xq wq peak oldQ =>
    cases b with
    | black ht _ =>
      have h := white xb xw
      simp [ht.black] at h
    | @white y yb yw yt wt _ oldT =>
      obtain ⟨L⟩ := link_exists (G := G) w
      obtain ⟨a,rfl⟩ := L.neighbors x (G.symmetric _ _ xw)
      obtain ⟨b,rfl⟩ := L.neighbors y (G.symmetric _ _ yw)
      have aj : c (L.face a) = j := (tip_color L c proper xq wq).symm.trans qj
      have bi : c (L.face b) = i := (tip_color L c proper yt wt).symm.trans ti
      have ab : a ≠ b := fun h => ij (bi.symm.trans (h ▸ aj))
      obtain ⟨e,es,ep⟩ := oldQ (L.face b) ((neighbor_on_corner L b a).mpr ab.symm) (L.incident b) bi
      obtain ⟨f,fs,fp⟩ := oldT (L.face a) ((neighbor_on_corner L a b).mpr ab) (L.incident a) aj
      obtain ⟨d,wd,ds⟩ := incident_dual_edge (L.incident b) (L.incident a) (fun eq => ab (L.faces eq).symm)
      obtain ⟨z,wz,_,sel⟩ := edge_at P r wd
      have zb : P.part z = false := by simp [P.cross _ _ wz,white xb xw]
      have gap := centroid_gap r (G.symmetric _ _ wz) zb
      have modz := height_mod P r (center z)
      have zw := peak.2 z wz
      simp [phase,zb] at modz
      have unused : ¬selected P r d := fun yes => by
        have diff := sel.mp yes
        unfold level at diff
        omega
      have on (e : Edge G) (old : selected P r e) {x y : Face G} (ports : sides e = {x,y}) :
          height P r (corner x) = height P r (corner y) :=
        (selected_at_height P r old (by simp [ports])).trans (selected_at_height P r old (by simp [ports])).symm
      have htB : 6*k ≤ height P r (corner (L.face b)) := by rw [←on e ep es]; exact lo
      have htA : 6*k ≤ height P r (corner (L.face a)) := by rw [←on f fp fs]; exact hi
      have upper (l : Fin 3) (h : guard) : 6*k < height P r (corner (L.face l)) := by
        have rad := height_of_radius P r (L.incident l)
        have mod := height_mod P r (corner (L.face l))
        have wl := clear h
        have high := peak.1 _ (L.incident l)
        simp [phase,white xb xw] at rad mod
        unfold level at wl
        omega
      have start : AboveRelayPath P r k c i j q (L.face b) guard allowed :=
        ⟨lo,.single ⟨e,es,.inr ⟨qj,bi,ep⟩,lo,htB,
          fun h => .inr ⟨L.face b,by simp [es],upper b h⟩⟩⟩
      have fs' : sides f = {L.face a,t} := by simpa [Finset.pair_comm] using fs
      exact (start.tail P r ds (.inl ⟨bi,aj,unused⟩) htA
        (fun h => .inr ⟨L.face b,by simp [ds],upper b h⟩)).tail P r
        fs' (.inr ⟨aj,ti,fp⟩) hi (fun h => .inr ⟨L.face a,by simp [fs'],upper a h⟩)

/-- The actual shared-peak BC walk stays above the earlier saddle
floor. Its simple edge list still has no removed edge below that floor. -/
theorem relay_via_peak_walk_above {c : Face G → ZMod 3} (proper : ∀ e, c (left G e) ≠ c (right G e))
    {i j : ZMod 3} (ij : i ≠ j) (ir : i ≠ c r) (jr : j ≠ c r)
    {u v w : Fin n} {p t : Face G} (pi : c p = i) (tj : c t = j)
    (b : MixedExit P r u p w) (d : MixedExit P r v t w) :
    ∃ vs es, RelayWalk P r c i j p t vs es ∧ vs.Nodup ∧
      (∀ g ∈ vs, 6*min (level P r u) (level P r v) ≤ height P r (corner g)) ∧
      (∀ e ∈ es, selected P r e → min (level P r u) (level P r v) ≤
        max (level P r (src G e)) (level P r (dst G e))) ∧
      (min (level P r u) (level P r v) < level P r w → (∀ x, CenterPeak P r x → x = w) →
        ∀ e ∈ es, RelayGateAbove P r (min (level P r u) (level P r v))
          (fun e => selected P r e ∧ (atVertex u e ∨ atVertex v e)) e) := by
  let k := min (level P r u) (level P r v)
  let guard := k < level P r w ∧ ∀ x, CenterPeak P r x → x = w
  let allowed (e : Edge G) := selected P r e ∧ (atVertex u e ∨ atVertex v e)
  obtain ⟨q,qj,fromB,first⟩ := mixed_port_above P r proper ij ir jr pi b.fractional b.port k (min_le_left ..)
    (guard := guard) (allowed := allowed) id (fun _ atU old => ⟨old,.inl atU⟩)
  obtain ⟨s,si,fromC,last⟩ := mixed_port_above P r proper ij.symm jr ir tj d.fractional d.port k (min_le_right ..)
    (guard := guard) (allowed := allowed) id (fun _ atV old => ⟨old,.inr atV⟩)
  have bridge := peak_bridge_above P r proper ij qj si first last (fromB.last P r) (fromC.last P r)
    (allowed := allowed)
    (fun h : guard => h.1)
  obtain ⟨vs,es,trace,nd,above,clear⟩ :=
    above_relay_walk P r (fromB.trans P r (bridge.trans P r (fromC.reverse P r)))
  refine ⟨vs,es,trace,nd,above,?_,fun high unique e he => clear e he ⟨high,unique⟩⟩
  intro e he esel
  have face : left G e ∈ sides e := by simp [sides]
  have bound := above _ (trace.edges_on P r c i j he face)
  rw [selected_at_height P r esel face] at bound
  change min (level P r u) (level P r v) ≤ _
  change 6 * (min (level P r u) (level P r v)) ≤ _ at bound
  omega

theorem relay_via_peak_above {c : Face G → ZMod 3} (proper : ∀ e, c (left G e) ≠ c (right G e))
    {i j : ZMod 3} (ij : i ≠ j) (ir : i ≠ c r) (jr : j ≠ c r)
    {u v w : Fin n} {p t : Face G} (pi : c p = i) (tj : c t = j)
    (b : MixedExit P r u p w) (d : MixedExit P r v t w) :
    ∃ vs es, RelayWalk P r c i j p t vs es ∧ vs.Nodup ∧
      ∀ e ∈ es, selected P r e → min (level P r u) (level P r v) ≤
        max (level P r (src G e)) (level P r (dst G e)) := by
  obtain ⟨vs,es,walk,nd,_,edges,_⟩ := relay_via_peak_walk_above P r proper ij ir jr pi tj b d
  exact ⟨vs,es,walk,nd,edges⟩

#print axioms mixed_port_above
#print axioms above_relay_walk
#print axioms relay_via_peak_above
#print axioms relay_via_peak_walk_above
end HeZhang.FacialMap.Sphere.Branch222
