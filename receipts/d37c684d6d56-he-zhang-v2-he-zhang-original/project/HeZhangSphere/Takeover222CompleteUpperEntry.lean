import HeZhangSphere.Takeover222CompleteUpperBounded

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600 Branch330

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem RelayBond.bounded_or_crosses_next
    {A B C : List (List (Fin n))} {F : Fin n → ℚ}
    {ab bt ca : List (Edge G)} {floor : ℕ} (bond : RelayBond P r A B C F ab bt ca floor) :
    (∀ e : Edge G, bond.shore (left G e) ≠ bond.shore (right G e) →
      level P r (src G e) ≤ bond.firstLayer ∧ level P r (dst G e) ≤ bond.firstLayer) ∨
    (∃ e : Edge G, bond.shore (left G e) ≠ bond.shore (right G e) ∧ selected P r e ∧
      oldEdgeLayer P r e = bond.firstLayer+1) := by
  by_cases crosses : ∃ e : Edge G, bond.shore (left G e) ≠ bond.shore (right G e) ∧ selected P r e ∧
      oldEdgeLayer P r e = bond.firstLayer+1
  · exact .inr crosses
  left
  let k := bond.firstLayer
  let s := bond.shore
  obtain ⟨a,at',ah,_,al,_⟩ := bond.firstCrossings true
  have aCross : s (left G a) ≠ s (right G a) := by
    have directed : s (tail P a) ≠ s (head P a) := by change bond.shore _ ≠ bond.shore _; simp [at',ah]
    cases color : P.part (src G a) <;> simpa [tail,head,color,ne_comm] using directed
  have start : level P r (src G a) < k+1 := by
    unfold oldEdgeLayer at al
    dsimp [k]
    omega
  intro e cross
  change s (left G e) ≠ s (right G e) at cross
  have bSrc : level P r (src G e) ≤ k := by
    by_contra! hi
    obtain ⟨d,dc,old,band⟩ := bond_crosses_intermediate_old_layer P r bond.nonempty bond.proper
      bond.insideConnected bond.outsideConnected aCross cross start (by omega : k+1 ≤ level P r (src G e))
    exact crosses ⟨d,dc,old,band⟩
  refine ⟨bSrc,?_⟩
  by_contra! bad
  have step : level P r (dst G e) ≤ level P r (src G e)+1 := by
    have adj : dst G e ∈ G.neighbors (src G e) := adjacent G e.val
    cases color : P.part (src G e)
    · have := level_step r adj color
      omega
    · have black : P.part (dst G e) = false := by simp [P.cross _ _ adj,color]
      have := level_step r (G.symmetric _ _ adj) black
      omega
  have old : selected P r e := by unfold selected; omega
  have band : oldEdgeLayer P r e = k+1 := by unfold oldEdgeLayer; omega
  exact crosses ⟨e,cross,old,band⟩

/-- A high bounded omission can only be immediately below its own
integer peak or the isolated black tip of its shared peak. Every
other high omission crosses the next old layer as well. -/
theorem GuardedRelayResidual.upper_adjacent_peak_or_spanning
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w) (uv : u ≠ v)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    {outerP outerT innerU innerV : ℕ → Option (Edge G)}
    (trace : ∀ e ∈ cut.bt, MiddleWithdrawalTrace P r u v w p t outerP outerT innerU innerV e)
    (pastU : height P r (center u) ≤ 6*cut.bond.firstLayer-3)
    (pastV : height P r (center v) ≤ 6*cut.bond.firstLayer-3)
    (above : max (level P r u) (level P r v) < cut.bond.firstLayer)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x)) :
    let k := cut.bond.firstLayer
    let s := cut.bond.shore
    let D (z : Site G) := 6*k-3 < height P r z
    let whole (z : Site G) := ∀ g, s g = !s r → Via D (corner g) z
    (∃ e : Edge G, s (left G e) ≠ s (right G e) ∧ selected P r e ∧ oldEdgeLayer P r e = k+1) ∨
    (whole (corner p) ∧ height P r (corner p) = 6*(k+1)) ∨
    (whole (corner t) ∧ height P r (corner t) = 6*(k+1)) ∨
    (whole (center w) ∧ height P r (center w) = 6*(k+1)+2 ∧
      ∀ x ∈ G.neighbors w, level P r x = k) := by
  dsimp only
  let k := cut.bond.firstLayer
  rcases cut.bond.bounded_or_crosses_next P r with bounded|span
  · obtain ⟨z,component,tag⟩ := cut.strictly_before_own_upper_peak P r part ac bc cc qa qb qc ra sq
      none uv pb tc first second pastU pastV
    have integerNext {m : Face G} (peak : m = p ∨ m = t)
        (comp : ∀ g, cut.bond.shore g = !cut.bond.shore r →
          Via (fun z => 6*k-3 < height P r z) (corner g) (corner m))
        (hi : 6*k < height P r (corner m)) :
        height P r (corner m) = 6*(k+1) := by
      have mod := height_mod P r (corner m)
      simp [phase] at mod
      by_contra diff
      have deep : 6*(k+2) ≤ height P r (corner m) := by omega
      exact cut.no_deep_bounded_outer_band P r part ac bc cc qa qb qc ra sq none
        pb tc first second uv trace pastU pastV above peak deep comp bounded noThree
    rcases tag with ⟨rfl,hi⟩|⟨rfl,hi⟩|⟨rfl,hi⟩
    · exact .inr (.inl ⟨component,integerNext (.inl rfl) component hi⟩)
    · exact .inr (.inr (.inl ⟨component,integerNext (.inr rfl) component hi⟩))
    · have noHigher (x : Fin n) (adj : x ∈ G.neighbors w) : level P r x ≤ k := by
        by_contra! h
        exact cut.no_bounded_shared_band_with_neighbor P r part ac bc cc qa qb qc ra sq none
          pb tc first second uv trace pastU pastV above hi ⟨x,adj,h⟩ component bounded noThree
      obtain ⟨L⟩ := link_exists (G := G) w
      have black : P.part w = false := by
        cases color : P.part w
        · rfl
        · have flip : P.part (L.nbr 0) = false := by simp [P.cross _ _ (L.adjacent 0),color]
          have low := noHigher _ (L.adjacent 0)
          have step := level_step r (G.symmetric _ _ (L.adjacent 0)) flip
          omega
      have each (x : Fin n) (adj : x ∈ G.neighbors w) : level P r x = k := by
        have step := level_step r adj black
        have le := noHigher _ adj
        omega
      have levelW : level P r w = k+1 := by
        have levelX := each _ (L.adjacent 0)
        have step := level_step r (L.adjacent 0) black
        omega
      have hm := height_mod P r (center w)
      simp [phase,black] at hm
      unfold level at levelW
      exact .inr (.inr (.inr ⟨component,by omega,each⟩))
  · exact .inl span

/-- The windows left by the explicit upper exclusions. Each alternative
describes the same recorded bond of the exact relay candidate. -/
def RelayLastWindows {A B C : List (List (Fin n))} {u v w : Fin n} {p t : Face G}
    (cut : GuardedRelayResidual P r A B C u v w p t) : Prop :=
  let s := cut.bond.shore
  let k := cut.bond.firstLayer
  let floor := min (level P r u) (level P r v)
  let late := max (level P r u) (level P r v)
  let H := 6*k-3
  let D (z : Site G) := H < height P r z
  let whole (z : Site G) := ∀ g, s g = !s r → Via D (corner g) z
  (k+1 = floor ∧ level P r u = level P r v ∧
    ∃ e : Edge G, s (left G e) ≠ s (right G e) ∧ selected P r e ∧ oldEdgeLayer P r e = floor) ∨
  (floor ≤ k ∧ k ≤ late) ∨
  (late < k ∧ (H < height P r (center u) ∨ H < height P r (center v))) ∨
  (height P r (center u) ≤ H ∧ height P r (center v) ≤ H ∧
    ((∃ e : Edge G, s (left G e) ≠ s (right G e) ∧ selected P r e ∧ oldEdgeLayer P r e = k+1) ∨
     (whole (corner p) ∧ height P r (corner p) = 6*(k+1)) ∨
     (whole (corner t) ∧ height P r (corner t) = 6*(k+1)) ∨
     (whole (center w) ∧ height P r (center w) = 6*(k+1)+2 ∧
       ∀ x ∈ G.neighbors w, level P r x = k)))

def BalancedQuotaLastWindows (G : Map n) (A B C : List (List (Fin n))) : Prop :=
  ¬Disk.AdjacentSquares G ∧
  (¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
    largeShore R ∧ largeShore (fun x => !R x)) ∧
  ∃ (P : Bipartition G) (r : Face G), r.val ∈ A ∧ r.val.length = 4 ∧ saddles P r = ∅ ∧
    ∃ (u v w : Fin n) (p t : Face G), u ≠ v ∧ p.val ∈ B ∧ t.val ∈ C ∧
      MixedExit P r u p w ∧ MixedExit P r v t w ∧
      ∃ cut : GuardedRelayResidual P r A B C u v w p t,
        FullRelayRecord P r cut ∧ RelayLastWindows P r cut

theorem balanced_quota_exact_or_last_windows {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2) :
    cfSize G (2*A.length+B.length) ∨ BalancedQuotaLastWindows G A B C := by
  rcases balanced_quota_exact_or_recorded_relay part ac bc cc qa qb qc with done|left
  · exact .inl done
  obtain ⟨sep,noThree,P,r,ra,sq,none,u,v,w,p,t,uv,pB,tC,first,second,cut,trace,windows⟩ := left
  refine .inr ⟨sep,noThree,P,r,ra,sq,none,u,v,w,p,t,uv,pB,tC,first,second,cut,trace,?_⟩
  rcases windows with low|saddle|near|⟨hu,hv,_,_⟩
  · exact .inl low
  · exact .inr (.inl saddle)
  · exact .inr (.inr (.inl near))
  · obtain ⟨a,b,c,d,edges⟩ := trace.withdrawals P r
    change height P r (center u) ≤ 6*cut.bond.firstLayer-3 at hu
    change height P r (center v) ≤ 6*cut.bond.firstLayer-3 at hv
    have positive : 0 < cut.bond.firstLayer := by
      obtain ⟨e,_,_,old,layer,_⟩ := cut.bond.firstCrossings true
      unfold oldEdgeLayer at layer
      unfold selected at old
      omega
    have above : max (level P r u) (level P r v) < cut.bond.firstLayer := by
      unfold level
      omega
    exact .inr (.inr (.inr ⟨hu,hv,cut.upper_adjacent_peak_or_spanning P r part ac bc cc qa qb qc ra sq none
      pB tC first second uv edges hu hv above noThree⟩))

#print axioms GuardedRelayResidual.upper_adjacent_peak_or_spanning
#print axioms balanced_quota_exact_or_last_windows

end HeZhang.FacialMap.Sphere.Branch222
