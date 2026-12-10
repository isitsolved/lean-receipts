import HeZhangSphere.Branch222RaisedComponent
import HeZhangSphere.Branch222SingleTraceResidual
import HeZhangSphere.Branch222CommonClosed

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch330
open Branch600 (CenterPeak initial occupancyQ saddles)
open private common_unit_inward from HeZhangSphere.Branch222CommonUpperClosed
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- The matched upper piece of a raised two-thirds omission lies on
one side of the gap. Its remaining inward cut cannot be matched. -/
theorem no_raised_common_bond
    (sq : r.val.length = 4) (separated : ¬Disk.AdjacentSquares G)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x))
    {u i j o : Face G} {F : Fin n → ℚ} (data : TracedCommonBands P r u i j F)
    (stop : EndedRay P r (height P r (corner u)/6)) (c : Face G → ZMod 3)
    (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e)) (ij : c i ≠ c j) (ir : c i ≠ c r) (jr : c j ≠ c r)
    {b w : Fin n} (two : TwoThirds P r u b w o) (lb : level P r b = height P r (corner u)/6)
    (regions : CommonRaisedGeometry P r b w i j c)
    (raised : ∀ v, level P r v = height P r (corner u)/6 → F v = initial P r v + if v = b then 1 else 0)
    (unit : ∀ g, occupancyQ P F g = 1) {s : Face G → Bool} (far : s u = !s r)
    (cut : ∀ e : Edge G, s (left G e) ≠ s (right G e) →
      F (src G e) = ((height P r (corner u)/6 : ℕ) : ℚ) ∧ F (dst G e) = ((height P r (corner u)/6 : ℕ) : ℚ))
    (zero : charge P s (!s r) = 0) (M : Perfect G)
    (preserves : ∀ a x, Strict s a x → Strict s a (M.mate x)) :
    False := by
  classical
  let k := height P r (corner u)/6
  obtain ⟨_,l,_,uh,wh⟩ := two_thirds_trace P r two
  have wh' : height P r (center w) = 6*k+4 := by dsimp [k]; omega
  have positive : 0 < k := by
    obtain ⟨x,_,small⟩ := lower_incident_center P r (two.corner_ne_root P r)
    omega
  obtain ⟨H,T,a,D,hist,_,fixed,hi,tCut,tr,_,_,_,_,matchT,zeroT,within,higher,gap,_,highT⟩ := raised_far_has_balanced_upper_piece
    P r sq data c proper ij two lb raised unit far cut zero M preserves
  rw [←tr] at matchT zeroT within highT
  obtain ⟨_,_,_,_,p,t,up,ut,_,_,split,splitPeer⟩ := regions
  have apart := gap (corner p) (corner t) split splitPeer
  obtain ⟨f,g,rfl,fi,gj,fc,gc⟩ := hist.components
  let H := combine (initial P r) f g
  have hist : PairBands P r i j H := ⟨f,g,rfl,fi,gj,fc,gc⟩
  have swap : combine (initial P r) g f = H := by funext x; simp [H,combine,add_comm]
  have switched : PairBands P r j i H := ⟨g,f,swap.symm,gj,fi,gc,fc⟩
  have unitH := common_unit_inward P r (u := u) (k := k) le_rfl hi unit
  let Active (f' : Fin n → ℚ) := ∃ (e : Edge G) (v : Fin n),
    T (left G e) ≠ T (right G e) ∧ atVertex v e ∧ level P r v = k+1 ∧ f' v ≠ initial P r v
  have attach {i' j' p' : Face G} {f' g' : Fin n → ℚ}
      (heading : c i' ≠ c j') (hist' : PairBands P r i' j' H)
      (comp : combine (initial P r) f' g' = H)
      (fBands : InwardBands P r f') (fUses : InwardUses P r i' f') (gUses : InwardUses P r j' g')
      (target : ∀ q, arity P r q = 0 → c q = c i' → q = p') (active : Active f') :
      ∃ q : Face G, T q = !T r ∧ Via D (corner p') (corner q) := by
    obtain ⟨e,v,diff,on,vLevel,changed⟩ := active
    rcases fBands (k+1) with still|⟨q,t,x,y,mv,lx,ly,values⟩
    · exact False.elim (changed (still v vLevel))
    have hit : v = x ∨ v = y := by
      by_cases vx : v = x
      · exact .inl vx
      by_cases vy : v = y
      · exact .inr vy
      exact False.elim (changed (by simpa [vx,vy] using values v vLevel))
    have xy : x ≠ y := unequal G (dartOf G mv.across)
    have movedX : f' x = initial P r x-1 := by simpa [xy] using values x lx
    have movedY : f' y = initial P r y-1 := by simpa [xy.symm] using values y ly
    obtain ⟨r',z',b',w',mv',col,inMove⟩ := fUses c proper x (by linarith)
    have col' := (inward_color_unique P r c proper mv mv' (.inl rfl) inMove).trans col
    have old := (PairBands.disjoint P r c proper heading fUses gUses y).resolve_left (by linarith)
    have moveH : H y ≠ initial P r y := by rw [←comp,combine,movedY,old]; linarith
    have contact : ∃ d : Edge G, T (left G d) ≠ T (right G d) ∧ (atVertex x d ∨ atVertex y d) :=
      ⟨e,diff,hit.elim (fun eq => .inl (eq ▸ on)) (fun eq => .inr (eq ▸ on))⟩
    obtain ⟨q,qs,path⟩ := common_contact_reaches_integer_peak P r c proper heading mv col' target hist'
      (threshold := height P r (center w)) wh'.le unitH tCut lx moveH contact
    exact ⟨q,qs,⟨higher _ path.1,path.2.mono (fun _ _ h => ⟨h.1,higher _ h.2.1,higher _ h.2.2⟩)⟩⟩
  have notBoth (fa : Active f) (ga : Active g) : False := by
    obtain ⟨x,xs,px⟩ := attach ij hist rfl fi fc gc up fa
    obtain ⟨y,ys,ty⟩ := attach ij.symm switched swap gj gc fc ut ga
    exact apart ⟨px.1,px.2.trans ((via_symm (within x xs)).2.trans ((within y ys).2.trans (via_symm ty).2))⟩
  have fixedZero (x : Fin n) (hx : level P r x = 0) : H x = 0 := by
    have hx' : H x = initial P r x := fixed x (by omega)
    rw [hx',initial,hx,Nat.cast_zero]
  have flat' {h : Fin n → ℚ} (inactive : ¬Active h) (e : Edge G) (diff : T (left G e) ≠ T (right G e))
      (x : Fin n) (on : atVertex x e) (lev : level P r x = k+1) : h x = initial P r x := by
    apply Classical.byContradiction
    intro ne
    exact inactive ⟨e,x,diff,on,lev,ne⟩
  by_cases hitF : Active f
  · exact no_matched_balanced_pair_cut_one_contact P r sq separated noThree
      c proper ij ir fi gj fc gc positive stop le_rfl fixedZero (flat' (notBoth hitF)) tCut zeroT highT M matchT
  · exact no_matched_balanced_pair_cut_one_contact P r sq separated noThree
      c proper ij.symm jr gj fi gc fc positive stop le_rfl (by rwa [swap]) (flat' hitF)
      (by rwa [swap]) zeroT (by rwa [swap]) M matchT

/-- A fractional saddle with two actual integer endpoints gives the
exact balanced forcing size. The other source ray may also terminate
at a fractional saddle. -/
theorem common_fractional_exact {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {v : Fin n} (critical : Critical P r (center v)) (exit : CommonExit P r v (2*A.length+B.length))
    (separated : ¬Disk.AdjacentSquares G)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x)) : cfSize G (2*A.length+B.length) := by
  rcases common_exact_or_raised_junction P r part ac bc cc qa qb qc ra sq none critical separated noThree exit with done|bond
  · exact done
  obtain ⟨u,i,j,F,c,s,M,_,stop,proper,ij,ir,jr,_,_,_,unit,data,cut,far,b,w,t,two,_,lb,_,regions,raised⟩ := bond
  exact False.elim (no_raised_common_bond P r sq separated noThree data stop c proper ij ir jr
    two lb regions raised unit far cut.cut (cut.charge_zero _) M cut.matched)

/-- Both fractional residues give the exact forcing size at an isolated
A square source with exactly one fractional saddle and no integer saddle. -/
theorem single_fractional_exact {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    (unique : ∃! w : Fin n, Critical P r (center w)) (separated : ¬Disk.AdjacentSquares G)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x)) : cfSize G (2*A.length+B.length) := by
  obtain ⟨v,critical,one⟩ := unique
  have noPeak := no_fractional_peak_of_single_stop P r part ac bc cc qa qb qc ra sq none one
  rcases fractional_geometry P r part ac bc cc qa qb qc ra sq none critical with exit|⟨p,w,mixed⟩
  · exact common_fractional_exact P r part ac bc cc qa qb qc ra sq none critical exit separated noThree
  · exact False.elim (noPeak w mixed.fractional)

#print axioms no_raised_common_bond
#print axioms common_fractional_exact
#print axioms single_fractional_exact
end HeZhang.FacialMap.Sphere.Branch222
