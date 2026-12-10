import HeZhangSphere.Split330IntegerHighCStar
import HeZhangSphere.Split330IntegerHighMass

namespace HeZhang.FacialMap.Sphere.Branch330

open Site Fold Branch600
open scoped BigOperators

variable {n : ℕ} {G : Map n} {P : Bipartition G} {r t : Face G}
variable {A B C : List (List (Fin n))}

private theorem no_charge_on_false {s : Face G → Bool} {g : Face G} (falseG : s g = false) :
    faceHighCharge P s g.val = 0 := by
  have off (v : Fin n) (vg : v ∈ g.val) : ¬Strict s true v := fun pure =>
    Bool.false_ne_true (falseG.symm.trans (pure g vg))
  unfold faceHighCharge
  exact List.sum_eq_zero (fun x hx => by
    obtain ⟨v,vg,rfl⟩ := List.mem_map.mp hx
    simp [highChargeAt,off v vg])

private theorem positive_layer_selected {h : ℕ} {e : Edge G}
    (pos : 0 < load P (layerPotential P r h) e) : selected P r e := by
  intro eq
  change level P r (src G e) = level P r (dst G e) at eq
  simp [layer_load,eq] at pos

private theorem end_color_C
    (part : (A ++ B ++ C).Perm G.faces)
    {d : PureIntegerRoute P r t A B} (p : PureIntegerCapped d) : p.endC.val ∈ C := by
  obtain ⟨e,_,et,eh⟩ := p.end_base
  have col := d.cyclic e
  have aA : d.exit.val ∈ A := d.route.arrive ▸ (d.route.port (Fin.last d.top)).1
  rw [et,eh,main_class_A_iff.mpr aA] at col
  exact (main_class_C_iff part).mp ((by decide : ∀ x : ZMod 3, 0 = x+1 → x = 2) _ col)

private theorem regular_in_upper_layer
    {d : PureIntegerRoute P r t A B} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4)
    (none : ∀ v : Fin n, ¬Critical P r (center v)) (integer : 2 ≤ arity P r t)
    {g : Face G} (underPeak : height P r (corner g) < height P r (corner d.peaks.bPeak))
    (gB : Via (fun z => height P r (corner t) < height P r z) (corner g) (corner d.peaks.bPeak)) :
    arity P r g = 1 := by
  obtain ⟨_,_,_,_,_,unique⟩ := no_fractional_integer_kind P r part ac bc cc qa qb qc ra sq none integer
  have gHi : height P r (corner t) < height P r (corner g) := gB.1
  have nz : arity P r g ≠ 0 := by
    intro eq
    rcases (d.peaks.vacancies g).mp eq with eq|eq|eq
    · rw [eq,root_height] at gHi; omega
    · exact d.peaks.separate (eq ▸ gB)
    · exact (Nat.lt_irrefl _ (eq ▸ underPeak))
  have lt := Nat.lt_of_not_ge (fun h => by have eq := unique g h; rw [eq] at gHi; omega)
  omega

private theorem oriented_ports_of_regular {Q : Bipartition G}
    (orient : Q = P ∨ Q = reverseMainOrientation P)
    {g : Face G} (reg : arity P r g = 1) {h : ℕ} (gh : height P r (corner g) = 6*h) :
    (∃! e : Edge G, 0 < load P (layerPotential P r h) e ∧ tail Q e = g) ∧
    (∃! e : Edge G, 0 < load P (layerPotential P r h) e ∧ head Q e = g) := by
  obtain ⟨a,b⟩ := regular_layer_ports P r reg gh
  rcases orient with eq|eq
  · simpa only [eq] using And.intro a b
  · simpa only [eq,reverseMain_head,reverseMain_tail] using And.intro b a

set_option maxHeartbeats 1400000 in
/-- A missed cut truncating a strict upper layer of the integer route
cannot have zero charge on the B-peak shore. -/
theorem PureIntegerCapped.upper_missed_charge_ne_zero
    {d : PureIntegerRoute P r t A B} (p : PureIntegerCapped d)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4)
    (none : ∀ v : Fin n, ¬Critical P r (center v)) (integer : 2 ≤ arity P r t)
    {s : Face G → Bool} (closed : p.path.Closed s)
    (ct : ConnectedSide (fun g => s g = true)) (cf : ConnectedSide (fun g => s g = false))
    {i : Fin (d.top+1)} (upper : height P r (corner t) < 6*(i.val+1))
    (outT : s (tail d.orientation (p.path.removed i)) = true)
    (outH : s (head d.orientation (p.path.removed i)) = false) :
    charge P s true ≠ 0 := by
  classical
  intro zero
  let h := i.val+1
  let Q := d.orientation
  let e₀ := p.path.removed i
  let a₀ := tail Q e₀
  let D (z : Site G) := height P r (corner t) < height P r z
  let Bcap (g : Face G) := Via D (corner g) (corner d.peaks.bPeak)
  let At (g : Face G) := height P r (corner g) = 6*h
  let Kept (g : Face G) := At g ∧ s g = true
  have a₀A : a₀.val ∈ A := by
    change (tail Q (p.path.removed i)).val ∈ A
    rw [p.sameRemoved]
    exact (d.route.port i).1
  obtain ⟨back,ne,bt,bh,ports,lay⟩ :=
    d.upper_missed_port_pair part ac bc cc qa qb qc ra sq integer none p.path p.sameRemoved
      closed ct cf upper outT outH
  have a₀At : At a₀ := (lay _ (.inl rfl)).2 _ (main_tail_side Q _) |>.1
  have a₀Kept : Kept a₀ := ⟨a₀At,outT⟩
  obtain ⟨_,_,below,offA,above⟩ :=
    d.upper_missed_shores part ac bc cc qa qb qc ra sq integer none p.path p.sameRemoved
      closed ct cf upper outT outH
  have cutB {g : Face G} (sg : s g = true) : Bcap g := by
    have hi : 6*h ≤ height P r (corner g) := le_of_not_gt (fun hn =>
      Bool.false_ne_true ((below g hn).symm.trans sg))
    exact (d.peaks.cover _ (upper.trans_le hi)).resolve_left (fun a =>
      Bool.false_ne_true ((offA g a).symm.trans sg))
  have cross {e : Edge G} (eSel : selected P r e)
      (diff : s (tail Q e) ≠ s (head Q e)) : e = e₀ ∨ e = back :=
    (ports e).mp ⟨by cases p : Q.part (src G e) <;>
      simpa [BondEdge,tail,head,p,ne_comm] using diff,eSel⟩
  have leaves {e : Edge G} (ep : 0 < load P (layerPotential P r h) e)
      (et : s (tail Q e) = true) (eh : s (head Q e) = false) : e = e₀ := by
    exact (cross (positive_layer_selected ep) (by simp [et,eh])).resolve_right
      (fun eq => Bool.false_ne_true (bt.symm.trans (eq ▸ et)))
  have enters {e : Edge G} (ep : 0 < load P (layerPotential P r h) e)
      (et : s (tail Q e) = false) (eh : s (head Q e) = true) : e = back := by
    exact (cross (positive_layer_selected ep) (by simp [et,eh])).resolve_left
      (fun eq => Bool.false_ne_true (et.symm.trans (eq.symm ▸ outT)))
  have allPorts {g : Face G} (gK : Kept g) :
      (∃! e : Edge G, 0 < load P (layerPotential P r h) e ∧ tail Q e = g) ∧
      (∃! e : Edge G, 0 < load P (layerPotential P r h) e ∧ head Q e = g) := by
    have hi : height P r (corner g) < height P r (corner d.peaks.bPeak) := by
      have j := i.isLt
      have gh : height P r (corner g) = 6*h := gK.1
      rw [gh,d.peak_height]
      unfold h
      omega
    exact oriented_ports_of_regular d.compatible
      (regular_in_upper_layer part ac bc cc qa qb qc ra sq none integer hi (cutB gK.2)) gK.1
  let S := C.toFinset
  have cnd : C.Nodup :=
    (List.nodup_append.mp (part.nodup_iff.mpr (faces_nodup G))).2.1
  let face (l : List (Fin n)) (lc : l ∈ S) : Face G :=
    ⟨l,List.mem_toFinset.mpr (part.mem_iff.mp (by simpa [S] using
      (List.mem_append_right (A ++ B) (List.mem_toFinset.mp lc))))⟩
  have frame {g : Face G} (gc : g.val ∈ C) : Nonempty (CStarFrame P r g A B) := by
    obtain ⟨rim⟩ := integer_C_rim P r part ac bc cc qa qb qc ra sq none gc
    exact rim.frame part ac bc cc gc
  have selected_out {g : Face G} (F : CStarFrame P r g A B) (gc : g.val ∈ C) (gK : Kept g) :
      s F.aOut.other = true := by
    have H := (F.integer_upper_heights d.peaks part ac bc cc qa qb qc ra sq none integer
      gc (cutB gK.2)).1
    obtain ⟨_,⟨et,eh⟩⟩ := F.oriented_ports part gc d.cyclic
    have side : g ∈ sides F.aOut.edge := by rw [F.aOut.sidesEq]; simp
    have pos := main_layer_of_selected P r H.aOutSelected side gK.1
    by_contra! miss
    have hf : s F.aOut.other = false := by cases eq : s F.aOut.other <;> simp [eq] at miss ⊢
    have eq := leaves pos (et.symm ▸ gK.2) (eh.symm ▸ hf)
    exact (main_C_not_AB part gc).1 ((et.symm.trans (congrArg (tail Q) eq)) ▸ a₀A)
  have cCases {g : Face G} (F : CStarFrame P r g A B) (gc : g.val ∈ C) (sg : s g = true) :
      faceHighCharge P s g.val =
      if At g then shoreMark s F.aRise.other * (1 - shoreMark s F.bIn.other) - 1
      else if height P r (corner g) = 6*(h+1) then
        -((1 - shoreMark s F.aDrop.other)*(1 - shoreMark s F.bDrop.other))
      else 0 := by
    obtain ⟨H,bd⟩ := F.integer_upper_heights d.peaks part ac bc cc qa qb qc ra sq none integer gc (cutB sg)
    rw [F.integer_upper_charge_cases d.peaks H bd part (h := h) upper below above sg (cutB sg)]
    by_cases gH : At g
    · have mark := selected_out F gc ⟨gH,sg⟩
      simp [At] at gH
      simp [At,gH,shoreMark,mark]
    · simp [At] at gH
      simp [At,gH]
  have cNonpos {g : Face G} (gc : g.val ∈ C) : faceHighCharge P s g.val ≤ 0 := by
    cases sg : s g
    · simp [no_charge_on_false sg]
    · obtain ⟨F⟩ := frame gc
      rw [cCases F gc sg]
      by_cases atG : At g
      · rw [if_pos atG]
        cases a : s F.aRise.other <;> cases b : s F.bIn.other <;> norm_num [shoreMark,a,b]
      · rw [if_neg atG]
        by_cases next : height P r (corner g) = 6*(h+1)
        · rw [if_pos next]
          cases a : s F.aDrop.other <;> cases b : s F.bDrop.other <;>
            norm_num [shoreMark,a,b]
        · simp [next]
  have chargeSum (u : Face G → Bool) : charge P u true = ∑ l ∈ S, faceHighCharge P u l := by
    rw [high_charge_by_class P u cc,←List.sum_toFinset _ cnd]
  have cZero {g : Face G} (gc : g.val ∈ C) : faceHighCharge P s g.val = 0 := by
    have nonneg (l : List (Fin n)) (lc : l ∈ S) : 0 ≤ -(faceHighCharge P s l) :=
      neg_nonneg.mpr (cNonpos (g := face l lc) (List.mem_toFinset.mp lc))
    have sum : ∑ l ∈ S, -(faceHighCharge P s l) = 0 := by
      rw [Finset.sum_neg_distrib,←chargeSum,zero,neg_zero]
    exact neg_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg nonneg).mp sum _ (List.mem_toFinset.mpr gc))
  -- A retained B leads to a retained C with strictly negative charge.
  have noB {g : Face G} (gK : Kept g) (gc : g.val ∈ B) : False := by
    obtain ⟨e,⟨ep,et⟩,_⟩ := (allPorts gK).1
    let c := head Q e
    have cc' : c.val ∈ C := by
      apply (main_class_C_iff part).mp
      have step : classColor A B (head Q e) = classColor A B (tail Q e)+1 := d.cyclic e
      rw [et,main_class_B part gc] at step
      exact step
    have hSide : c ∈ sides e := by rw [main_sides Q]; simp [c]
    have ch : At c := positive_arc_layer P r _ ep c hSide
    have cs : s c = true := by
      cases hs : s c
      · have eq := leaves ep (et.symm ▸ gK.2) hs
        exact (main_A_not_B part (et ▸ (eq.symm ▸ a₀A)) gc).elim
      · rfl
    obtain ⟨F⟩ := frame cc'
    have H := (F.integer_upper_heights d.peaks part ac bc cc qa qb qc ra sq none integer
      cc' (cutB cs)).1
    obtain ⟨⟨it,ih⟩,_⟩ := F.oriented_ports part cc' d.cyclic
    have cSide : c ∈ sides F.bIn.edge := by rw [F.bIn.sidesEq]; simp
    have bPos := main_layer_of_selected P r H.bInSelected cSide ch
    have same := (allPorts ⟨ch,cs⟩).2.unique ⟨bPos,ih⟩ ⟨ep,rfl⟩
    have pred : F.bIn.other = g := it.symm.trans ((congrArg (tail Q) same).trans et)
    have formula := cCases F cc' cs
    rw [if_pos ch,pred,cZero cc'] at formula
    simp [shoreMark,gK.2] at formula
  have keptC_back {g : Face G} (gK : Kept g) (gc : g.val ∈ C) : head Q back = g := by
    obtain ⟨F⟩ := frame gc
    have H := (F.integer_upper_heights d.peaks part ac bc cc qa qb qc ra sq none integer
      gc (cutB gK.2)).1
    obtain ⟨⟨et,eh⟩,_⟩ := F.oriented_ports part gc d.cyclic
    have gh : At F.bIn.other := H.bIn.trans gK.1
    have om : s F.bIn.other = false := by
      cases hs : s F.bIn.other
      · rfl
      · exact (noB ⟨gh,hs⟩ F.bInB).elim
    have side : g ∈ sides F.bIn.edge := by rw [F.bIn.sidesEq]; simp
    have pos := main_layer_of_selected P r H.bInSelected side gK.1
    have eq := enters pos (et.symm ▸ om) (eh.symm ▸ gK.2)
    exact eq ▸ eh
  -- The single incoming crossing either enters C or is the predecessor of A.
  have uniqueA {g : Face G} (gK : Kept g) (gc : g.val ∈ A) : g = a₀ := by
    have pred {a : Face G} (aK : Kept a) (ac' : a.val ∈ A) :
        ∃ e : Edge G, 0 < load P (layerPotential P r h) e ∧ head Q e = a ∧
          (tail Q e).val ∈ C ∧ At (tail Q e) := by
      obtain ⟨e,⟨ep,eh⟩,_⟩ := (allPorts aK).2
      have c := d.cyclic e
      rw [eh,main_class_A_iff.mpr ac'] at c
      exact ⟨e,ep,eh,(main_class_C_iff part).mp
        ((by decide : ∀ x : ZMod 3, 0 = x+1 → x = 2) _ c),
        positive_arc_layer P r _ ep _ (main_tail_side Q e)⟩
    obtain ⟨e,ep,eh,ec,el⟩ := pred gK gc
    obtain ⟨f,fp,fh,fc,fl⟩ := pred a₀Kept a₀A
    by_cases one : ∃ c, Kept c ∧ c.val ∈ C
    · obtain ⟨c,ck,cc'⟩ := one
      have cb := keptC_back ck cc'
      have inside {e : Edge G} {a : Face G} (aK : Kept a) (aA : a.val ∈ A)
          (ep : 0 < load P (layerPotential P r h) e) (eh : head Q e = a) : s (tail Q e) = true := by
        cases eq : s (tail Q e)
        · have same := enters ep eq (eh.symm ▸ aK.2)
          exact ((main_C_not_AB part cc').1 ((eh.symm.trans
            ((congrArg (head Q) same).trans cb)) ▸ aA)).elim
        · rfl
      have eAt := keptC_back ⟨el,inside gK gc ep eh⟩ ec
      have fAt := keptC_back ⟨fl,inside a₀Kept a₀A fp fh⟩ fc
      have eq := (allPorts ck).1.unique ⟨ep,eAt.symm.trans cb⟩ ⟨fp,fAt.symm.trans cb⟩
      exact eh.symm.trans ((congrArg (head Q) eq).trans fh)
    · have out {e : Edge G} (et : At (tail Q e)) (ec : (tail Q e).val ∈ C) :
          s (tail Q e) = false := by
        cases eq : s (tail Q e)
        · rfl
        · exact (one ⟨_,⟨et,eq⟩,ec⟩).elim
      have eEq := enters ep (out el ec) (eh.symm ▸ gK.2)
      have fEq := enters fp (out fl fc) (fh.symm ▸ a₀Kept.2)
      exact eh.symm.trans ((congrArg (head Q) (eEq.trans fEq.symm)).trans fh)

  by_cases last : i = Fin.last d.top
  · have terminal := p.last_cut_keeps_cap part ac bc cc qa qb qc ra sq none closed (last ▸ outT)
    have cC := end_color_C part p
    have htop : h = d.top+1 := by change i.val+1 = _; rw [last,Fin.val_last]
    have cK : Kept p.endC := ⟨terminal.2.2.2.2.trans (by rw [htop]),terminal.2.2.1⟩
    obtain ⟨F⟩ := frame cC
    have cPath := cutB cK.2
    obtain ⟨H,bd⟩ := F.integer_upper_heights d.peaks part ac bc cc qa qb qc ra sq none integer cC cPath
    have bOmit : s F.bIn.other = false := by
      cases eq : s F.bIn.other
      · rfl
      · exact (noB ⟨H.bIn.trans cK.1,eq⟩ F.bInB).elim
    have arKept : s F.aRise.other = true := by
      have z := cCases F cC cK.2
      rw [cZero cC,if_pos cK.1] at z
      cases ar : s F.aRise.other <;> simp [shoreMark,ar,bOmit] at z ⊢
    have arHeight : At F.aRise.other := by
      rcases H.aRise with same|rise
      · exact same.trans cK.1
      have peakBound := d.peaks.bPeak_strict_bound P r
        (no_fractional_center_peak P r part ac bc cc qa qb qc ra sq none) (cutB arKept)
      rcases peakBound with same|lt
      · exact (main_A_not_B part F.aRiseA ((Site.corner.inj same).symm ▸ d.peaks.bColor)).elim
      · have cLev : height P r (corner p.endC) = 6*h := cK.1
        rw [rise,cLev,htop,d.peak_height] at lt
        omega
    have aOut := uniqueA ⟨H.aOut.trans cK.1,selected_out F cC cK⟩ F.aOutA
    have aRise := uniqueA ⟨arHeight,arKept⟩ F.aRiseA
    exact F.rise_out_distinct (aRise.trans aOut.symm)
  · let base := d.peaks.strict_B_shore P r h
    have peak : 6*(h+2) ≤ height P r (corner d.peaks.bPeak) := by
      have less := i.isLt
      have ne : i.val ≠ d.top := fun eq => last (Fin.ext eq)
      unfold h
      rw [d.peak_height]
      omega
    have baseBound : charge P base true ≤ -2 :=
      d.peaks.strict_B_shore_charge_le_neg_two P r part ac bc cc qa qb qc ra sq none integer
        upper.le peak
    have baseAll {g : Face G} (sg : base g = true) :
        6*h < height P r (corner g) ∧ Bcap g :=
      (d.peaks.strict_B_shore_iff P r).mp sg
    have baseAbove (g : Face G) (gh : 6*h < height P r (corner g)) (gB : Bcap g) :
        base g = true := (d.peaks.strict_B_shore_iff P r).mpr ⟨gh,gB⟩
    have baseBelow (g : Face G) (gh : height P r (corner g) ≤ 6*h) : base g = false :=
      Bool.eq_false_iff.mpr (fun yes => (not_lt_of_ge gh) (baseAll yes).1)
    -- Only an upper C star with the retained A as its lower A can gain charge.
    let gain (f : List (Fin n)) := faceHighCharge P s f - faceHighCharge P base f
    let Special (g : Face G) := ∃ F : CStarFrame P r g A B,
      height P r (corner g) = 6*(h+1) ∧ F.aDrop.other = a₀
    have gainCases {g : Face G} (gc : g.val ∈ C) :
        gain g.val ≤ 1 ∧ (0 < gain g.val → Special g) := by
      cases sg : s g
      · have off : base g = false := Bool.eq_false_iff.mpr (fun yes => by
          obtain ⟨hi,path⟩ := baseAll yes
          exact Bool.false_ne_true (sg.symm.trans (above g hi path)))
        simp [gain,no_charge_on_false sg,no_charge_on_false off]
      · by_cases atG : At g
        · have gh : height P r (corner g) = 6*h := atG
          have off := baseBelow g gh.le
          have le := cNonpos (g := g) gc
          simp only [gain,no_charge_on_false off,sub_zero]
          exact ⟨by omega,fun gt => by omega⟩
        have gHi : 6*h < height P r (corner g) :=
          lt_of_not_ge (fun lo => Bool.false_ne_true
            ((below g (lt_of_le_of_ne lo atG)).symm.trans sg))
        have path := cutB sg
        have bs := baseAbove _ gHi path
        obtain ⟨F⟩ := frame gc
        obtain ⟨H,bd⟩ := F.integer_upper_heights d.peaks part ac bc cc qa qb qc ra sq none integer gc path
        have old := F.integer_upper_charge_cases d.peaks H bd part (h := h) upper
          (fun g low => baseBelow g low.le) baseAbove bs path
        have new := cCases F gc sg
        by_cases high : height P r (corner g) = 6*(h+1)
        · have aAt : At F.aDrop.other := by have ad := H.aDrop; unfold At; omega
          have bAt : At F.bDrop.other := by unfold At; omega
          have aOff := baseBelow F.aDrop.other aAt.le
          have bOff := baseBelow F.bDrop.other bAt.le
          have bNo : s F.bDrop.other = false := by
            cases eq : s F.bDrop.other
            · rfl
            · exact (noB ⟨bAt,eq⟩ F.bDropB).elim
          simp [At,atG,high,shoreMark,aOff,bOff] at old
          simp [atG,high,shoreMark,bNo] at new
          change faceHighCharge P s g.val - faceHighCharge P base g.val ≤ 1 ∧ _
          rw [old,new]
          cases eq : s F.aDrop.other
          · simp [gain,old,new,eq]
          · refine ⟨by norm_num,fun _ => ⟨F,high,uniqueA ⟨aAt,eq⟩ F.aDropA⟩⟩
        · simp [At,atG,high] at old new
          simp [gain,old,new]
    have special_unique {g g' : Face G} (gc : g.val ∈ C) (gc' : g'.val ∈ C)
        (hg : Special g) (hg' : Special g') : g = g' := by
      obtain ⟨F,lev,ad⟩ := hg
      obtain ⟨F',lev',ad'⟩ := hg'
      have geometry {g : Face G} (gc : g.val ∈ C) (F : CStarFrame P r g A B)
          (lev : height P r (corner g) = 6*(h+1)) (ad : F.aDrop.other = a₀) :
          ∃ e : Edge G, 0 < load P (layerPotential P r h) e ∧ tail Q e = a₀ ∧ atVertex F.rim.z e := by
        have pth : Bcap g := by
          -- The lower A face connects this C star to the B component.
          have aPath := cutB a₀Kept.2
          have zA := d.peaks.rim_in_B_component P r aPath (ad ▸ F.aDrop.yOther)
          have zG := (touch_ends F.rim.uz).2
          have gh : D (corner g) := by change height P r (corner t) < _; omega
          exact ⟨gh,(Relation.ReflTransGen.single ⟨Spoke.out zG,gh,zA.1⟩).trans zA.2⟩
        obtain ⟨H,bd⟩ := F.integer_upper_heights d.peaks part ac bc cc qa qb qc ra sq none integer gc pth
        obtain ⟨e,ze,ep,et,_⟩ := F.integer_lower_ab_port part ac bc cc qa qb qc ra sq none d.cyclic
          lev (ad.symm ▸ a₀At) (by omega)
        exact ⟨e,ep,et.trans ad,ze⟩
      obtain ⟨e,ep,et,ze⟩ := geometry gc F lev ad
      obtain ⟨e',ep',et',ze'⟩ := geometry gc' F' lev' ad'
      have eq := (allPorts a₀Kept).1.unique ⟨ep,et⟩ ⟨ep',et'⟩
      rw [←eq] at ze'
      have col : P.part (dst G e) = !P.part (src G e) := P.cross _ _ (adjacent G e.val)
      have sameZ : F.rim.z = F'.rim.z := by
        rcases ze with ha|ha
        all_goals rcases ze' with hb|hb
        · exact ha.symm.trans hb
        · simp [ha,hb,F.rim.zBlack,F'.rim.zBlack] at col
        · simp [ha,hb,F.rim.zBlack,F'.rim.zBlack] at col
        · exact ha.symm.trans hb
      exact Subtype.ext (common_vertex_unique (cover_separates cc) gc gc'
        (touch_ends F.rim.uz).2 (sameZ.symm ▸ (touch_ends F'.rim.uz).2))
    let good := S.filter (fun l => 0 < gain l)
    have one : good.card ≤ 1 := by
      apply Finset.card_le_one_iff.mpr
      intro l m lm mm
      obtain ⟨ls,lg⟩ := Finset.mem_filter.mp lm
      obtain ⟨ms,mg⟩ := Finset.mem_filter.mp mm
      exact congrArg Subtype.val (special_unique (List.mem_toFinset.mp ls) (List.mem_toFinset.mp ms)
        ((gainCases (g := face l ls) (List.mem_toFinset.mp ls)).2 lg)
        ((gainCases (g := face m ms) (List.mem_toFinset.mp ms)).2 mg))
    have bounded : (∑ l ∈ S, gain l) ≤ 1 := by
      have up : (∑ l ∈ S, gain l) ≤ ∑ l ∈ S, if 0 < gain l then (1 : ℤ) else 0 := by
        apply Finset.sum_le_sum
        intro l ls
        split_ifs with eq
        · exact (gainCases (g := face l ls) (List.mem_toFinset.mp ls)).1
        · omega
      have tally : (∑ l ∈ S, if 0 < gain l then (1 : ℤ) else 0) = (good.card : ℤ) := by
        rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
      rw [tally] at up
      exact up.trans (by exact_mod_cast one)
    change (∑ l ∈ S, (faceHighCharge P s l - faceHighCharge P base l)) ≤ 1 at bounded
    rw [Finset.sum_sub_distrib,←chargeSum,←chargeSum,zero] at bounded
    omega

/-- A balanced crossing of the repaired capped route lies at or below
the integer saddle. This form is ready for the residual cut split. -/
theorem PureIntegerCapped.balanced_crossing_at_or_below_saddle
    {d : PureIntegerRoute P r t A B} (p : PureIntegerCapped d)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4)
    (none : ∀ v : Fin n, ¬Critical P r (center v)) (integer : 2 ≤ arity P r t)
    {s : Face G → Bool} (closed : p.path.Closed s)
    (ct : ConnectedSide (fun g => s g = true)) (cf : ConnectedSide (fun g => s g = false))
    (zero : charge P s true = 0) {i : Fin (d.top+1)}
    (outT : s (tail d.orientation (p.path.removed i)) = true)
    (outH : s (head d.orientation (p.path.removed i)) = false) :
    6*(i.val+1) ≤ height P r (corner t) :=
  le_of_not_gt (fun upper =>
    p.upper_missed_charge_ne_zero part ac bc cc qa qb qc ra sq none integer closed ct cf upper outT outH zero)

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.PureIntegerCapped.upper_missed_charge_ne_zero

#print axioms HeZhang.FacialMap.Sphere.Branch330.PureIntegerCapped.balanced_crossing_at_or_below_saddle
