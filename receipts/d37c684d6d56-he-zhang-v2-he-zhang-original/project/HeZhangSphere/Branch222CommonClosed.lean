import HeZhangSphere.Branch222Exits
import HeZhangSphere.Branch222CommonUpperClosed
import HeZhangSphere.Branch222RaisedRoot
import HeZhangSphere.Parallel222SingleFractionOffJunction
import HeZhangSphere.Parallel222SeparateFractionLowerJunction

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch330
open Branch600 (initial occupancyQ saddles)
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)
variable {A B C : List (List (Fin n))}
variable (part : (A ++ B ++ C).Perm G.faces)
variable (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
variable (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
include part ac bc cc qa qb qc

private theorem no_common_bond_below (ra : r.val ∈ A) (sq : r.val.length = 4)
    (none : saddles P r = ∅) {v : Fin n} (critical : Critical P r (center v))
    (separated : ¬Disk.AdjacentSquares G)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x))
    {u i j : Face G} {F : Fin n → ℚ} (ur : u ≠ r) (data : TracedCommonBands P r u i j F)
    (c : Face G → ZMod 3) (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e)) (ij : c i ≠ c j)
    (unit : ∀ g, occupancyQ P F g = 1) {s : Face G → Bool} {k : ℕ} {M : Perfect G}
    (bond : SingleFractionBond P s M k F A B C) (low : k < height P r (corner u)/6) : False := by
  classical
  by_cases pair : ∃ w : Fin n, v ≠ w ∧ Critical P r (center w)
  · obtain ⟨w,vw,cw⟩ := pair
    cases k with
    | zero =>
      obtain ⟨m,f,rep,_,cut⟩ := data.lower_boundary P r c proper ij low bond.cut
      have pos : 0 < m := by
        cases m with
        | zero => cases rep; exact False.elim (ur rfl)
        | succ k => omega
      exact (rep.no_zero_cut P r pos sq s bond.yes bond.no) (by simpa using cut)
    | succ k =>
      have middle (e : Edge G) (cross : s (left G e) ≠ s (right G e)) (x : Fin n)
          (on : atVertex x e) (vl : level P r x = height P r (corner u)/6) : (level P r x : ℚ) ≤ F x := by
        rw [data.cut_unchanged s ((k+1 : ℕ) : ℚ) bond.cut e cross x on vl,initial]
      exact no_separate_fraction_bond_last_lower P r part ac bc cc qa qb qc ra sq none vw critical cw
        separated noThree c proper ij data.toCommonBands unit (j := k) (by omega) middle
        (by simpa [Branch411.MissedLevel] using bond.cut) (bond.charge_zero _) bond.yes bond.no (bond.counts _).1
  · have single (w : Fin n) (cw : Critical P r (center w)) : w = v := by
      by_contra diff
      exact pair ⟨w,fun eq => diff eq.symm,cw⟩
    exact no_single_fractional_bond_below P r part ac bc cc qa qb qc ra sq none single separated noThree
      ur data c proper ij unit bond low

/-- Every missed bond in the actual direct fractional construction meets
the raised two-thirds splice at its junction value. This holds with one
or two fractional saddle centers. -/
theorem common_exact_or_raised_junction (ra : r.val ∈ A) (sq : r.val.length = 4)
    (none : saddles P r = ∅) {v : Fin n} (critical : Critical P r (center v))
    (separated : ¬Disk.AdjacentSquares G)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x))
    (exit : CommonExit P r v (2*A.length+B.length)) :
    cfSize G (2*A.length+B.length) ∨
    ∃ (u i j : Face G) (F : Fin n → ℚ) (c : Face G → ZMod 3) (s : Face G → Bool) (M : Perfect G),
      u ≠ r ∧ EndedRay P r (height P r (corner u)/6) ∧
      (∀ e : Edge G, c (left G e) ≠ c (right G e)) ∧ c i ≠ c j ∧ c i ≠ c r ∧ c j ≠ c r ∧
      CommonPeakSplit P r u i j c F ∧ Binary P F ∧ (support P F).card = 2*A.length+B.length ∧
      (∀ g, occupancyQ P F g = 1) ∧ TracedCommonBands P r u i j F ∧
      SingleFractionBond P s M (height P r (corner u)/6) F A B C ∧
      s u = !s r ∧
      ∃ (b w : Fin n) (t : Face G), TwoThirds P r u b w t ∧
        P.part b = false ∧ level P r b = height P r (corner u)/6 ∧
        (∀ e : Edge G, atVertex b e → load P F e = 1) ∧
        CommonRaisedGeometry P r b w i j c ∧
        ∀ x, level P r x = height P r (corner u)/6 → F x = initial P r x + if x = b then 1 else 0 := by
  classical
  obtain ⟨u,i,j,F,c,proper,ij,ir,jr,data,peaks,stop,residue,bin,cost,unit⟩ := exit
  have ur : u ≠ r := by
    rcases residue with third|⟨_,_,two,_⟩
    · exact third.corner_ne_root P r
    · exact two.corner_ne_root P r
  by_cases force : forcing G (primalEdges G (support P F))
  · let U := support P F
    refine Or.inl ⟨primalEdges G U,U.nodup_toList.map (fun _ _ h => Subtype.ext (Subtype.ext h)),
      by simpa [primalEdges,U] using cost,?_ ,force⟩
    intro e he
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp he
    exact ⟨a.property,adjacent G a.val⟩
  obtain ⟨M,s,h,yes,no,ct,cf,flat,zero,matched,many⟩ := unit_missed_bond P part ac bc cc bin unit force
  obtain ⟨e,cross⟩ : ∃ e : Edge G, s (left G e) ≠ s (right G e) := by
    by_contra! same
    obtain ⟨a,sa⟩ := yes
    obtain ⟨b,sb⟩ := no
    simpa [sa,sb] using dual_connected G s same a b
  obtain ⟨k,hk⟩ := data.natural_values P r ur c proper ij (src G e)
  have value : h = (k : ℚ) := (flat e cross).1.symm.trans hk
  have cut : SingleFractionBond P s M k F A B C :=
    ⟨yes,no,ct,cf,by rw [←value]; exact flat,zero,matched,many⟩
  have connected : ConnectedSide (fun g => s g = !s r) := by
    cases side : s r
    · simpa [side] using ct
    · simpa [side] using cf
  rcases lt_trichotomy k (height P r (corner u)/6) with low|equal|high
  · exact False.elim (no_common_bond_below P r part ac bc cc qa qb qc ra sq none critical separated noThree
      ur data c proper ij unit cut low)
  · subst k
    rcases data.junction with ⟨b,x,y,z,bu,_,bx,by',_,lb,lx,ly,bz,lz,base,junction⟩|raised
    · exact False.elim (no_common_bond_at_third P r sq separated noThree c proper ij ir jr data peaks stop
        unit cut.cut (zero _) yes no connected bu bx by' bz lb lx ly lz base junction)
    · obtain ⟨b,w,t,two,black,lb,full,values⟩ := raised
      obtain third|⟨b',t',actual,sealed,regions⟩ := residue
      · obtain ⟨_,_,_,_,_,_,_,_,_,_,dead⟩ := third_terminal P r third
        exact False.elim (dead _ two.fan)
      have bw : b' = b := by
        by_contra ne
        obtain ⟨_,d,_,uh,vh⟩ := two_thirds_trace P r actual
        have atB : level P r b' = height P r (corner u)/6 := by
          have rad := height_of_radius P r actual.fan.2.1
          have high := fan_black_high P r actual.fan b' actual.fan.2.1 actual.fan.1
          simp [phase,actual.fan.1] at rad
          unfold level
          omega
        have atV : level P r v = height P r (corner u)/6 := by unfold level; omega
        have vw : P.part v = true := by simp [P.cross _ _ actual.across,actual.fan.1]
        have vb : v ≠ b := fun eq => by simp [eq,black] at vw
        let e := undirected (dartOf G actual.across)
        have oldB := values b' atB
        have oldV := values v atV
        have hB : F b' = (↑(height P r (corner u)/6 : ℕ) : ℚ) := by simpa [ne,initial,atB] using oldB
        have hV : F v = (↑(height P r (corner u)/6 : ℕ) : ℚ) := by simpa [vb,initial,atV] using oldV
        have ends : (src G e = b' ∧ dst G e = v) ∨ (src G e = v ∧ dst G e = b') := by
          unfold src dst
          rw [show e.val.val = edge b' v from edge_pair _]
          unfold edge
          split <;> simp
        have selected := sealed e (dart_incident (dartOf G actual.across)).1
        rcases ends with ⟨a,dst⟩|⟨a,dst⟩ <;> simp [load,a,dst,hB,hV] at selected
      subst b'
      have wv : w = v := next_white_unique two.fan.2.1 two.across actual.across two.outside actual.outside
      subst w
      have rootNot : s u ≠ s r := by
        intro eq
        obtain ⟨_,_,_,_,p,t,up,ut,_,_,apart,withPeer⟩ := regions
        by_cases other : ∃ x : Fin n, v ≠ x ∧ Critical P r (center x) ∧ height P r (center x) = height P r (center v)
        · obtain ⟨w,diff,cw,wh⟩ := other
          let D (a : Site G) := height P r (center v) < height P r a ∨ a = center w
          have peers (x : Fin n) (xv : x ≠ v) (_ : height P r (center x) = height P r (center v))
              (cx : Critical P r (center x)) : D (center x) := by
            by_cases xw : x = w
            · exact .inr (congrArg center xw)
            have size := joint_budget P r sq (S := {center v,center w,center x}) (by
              intro z hz
              simp only [Finset.mem_insert,Finset.mem_singleton] at hz
              rcases hz with rfl|rfl|rfl
              · exact critical
              · exact cw
              · exact cx)
            have vw : center (G := G) v ≠ center w := fun e => diff (Site.center.inj e)
            have vx : center (G := G) v ≠ center x := fun e => xv (Site.center.inj e).symm
            have wx : center (G := G) w ≠ center x := fun e => xw (Site.center.inj e).symm
            simp [vw,vx,wx,Finset.card_insert_of_not_mem] at size
          exact no_raised_junction_bond_on_root P r sq separated noThree c proper ij ir jr up ut data stop actual
            (D := D) (fun _ h => .inl h) peers (withPeer w diff wh.ge) lb values unit eq cut.cut
            (zero _) yes no connected
        · exact no_raised_junction_bond_on_root P r sq separated noThree c proper ij ir jr up ut data stop actual
            (fun _ h => h) (fun x ne h cx => False.elim (other ⟨x,fun e => ne e.symm,cx,h⟩)) apart
            lb values unit eq cut.cut (zero _) yes no connected
      have opp : s u = !s r := by cases hs : s u <;> cases hr : s r <;> simp_all
      exact Or.inr ⟨u,i,j,F,c,s,M,ur,stop,proper,ij,ir,jr,peaks,bin,cost,unit,data,cut,opp,b,v,t,two,black,lb,full,regions,values⟩
  · exact False.elim (no_common_bond_above_junction P r sq separated noThree c proper ij ir jr data peaks
      stop unit high cut.cut (zero _) yes no connected)

#print axioms common_exact_or_raised_junction
end HeZhang.FacialMap.Sphere.Branch222
