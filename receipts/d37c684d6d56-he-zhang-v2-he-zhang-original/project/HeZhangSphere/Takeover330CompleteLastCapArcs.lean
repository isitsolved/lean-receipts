import HeZhangSphere.Takeover330CompleteLastPropagation

namespace HeZhang.FacialMap.Sphere.Branch330

open Site Fold Branch600
open scoped Classical
open private old_layer_agrees from HeZhangSphere.Takeover330IntegerLowLayer
open private neighbor_face_gap from HeZhangSphere.Branch330MainPathCaps

variable {n : ℕ} {G : Map n} {P : Bipartition G} {r t : Face G}
variable {A B C : List (List (Fin n))}

private theorem PureIntegerCapped.last_lower_opened_monotone
    {d : PureIntegerRoute P r t A B} (p : PureIntegerCapped d)
    {s : Face G → Bool} (closed : p.path.Closed s)
    {i : Fin (d.top+1)} (lower : 6*(i.val+1) < height P r (corner t))
    (L : OrientedOpenedLayer P d.orientation r (i.val+1) (p.path.removed i)) :
    L.faces.Pairwise (fun a b => s a = true → s b = true) := by
  let _ : IsTrans (Face G) (fun a b => s a = true → s b = true) :=
    ⟨fun _ _ _ ab bc sa => bc (ab sa)⟩
  apply List.chain'_iff_pairwise.mp
  apply List.chain'_iff_get.mpr
  intro j hj sa
  obtain ⟨e,ep,et,eh⟩ := List.chain'_iff_get.mp L.chain j hj
  have hit : 0 < load P (integerSection d.f (i.val+1)) e := by
    rwa [old_layer_agrees (d := d) lower]
  have diff (k : Fin (d.top+1)) : e ≠ p.path.removed k := by
    intro eq
    have kp := (d.route.port k).2.2
    rw [←p.sameRemoved,←eq] at kp
    have same := integer_section_levels P d.binary hit kp
    have ki : k = i := Fin.ext (by omega)
    subst k
    have head := L.first
    rw [List.head?_eq_getElem?,getElem?_pos _ _ (by omega)] at head
    have sameHead := (Option.some.inj head).trans (eq ▸ eh)
    have sameIdx := L.nodup.getElem_inj_iff.mp sameHead
    omega
  have kept := p.path.edgeSet_kept (integer_section_retains P d.binary hit) diff
  exact eh ▸ closed e kept (et.symm ▸ sa)

/-- The B-facing arc of the cut layer ends at an omitted fan. Every
face before that fan is omitted, and every regular face after it
has its higher neighbors on the A side of the saddle. -/
theorem PureIntegerCapped.last_lower_cutoff_cap_arcs
    {d : PureIntegerRoute P r t A B} (p : PureIntegerCapped d)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (saddle : 2 ≤ arity P r t)
    (none : ∀ v, ¬Critical P r (center v))
    {s : Face G → Bool} (closed : p.path.Closed s)
    (ct : ConnectedSide (fun g => s g = true)) (cf : ConnectedSide (fun g => s g = false))
    {i : Fin (d.top+1)} (last : 6*(i.val+2) = height P r (corner t))
    (aFalse : s d.peaks.aPeak = false)
    (outT : s (tail d.orientation (p.path.removed i)) = true)
    (outH : s (head d.orientation (p.path.removed i)) = false)
    (low : PureIntegerLowCut p s i)
    (entrance : LastSaddleEntrance P r d (p.path.removed i)) :
    ∃ (L : OrientedOpenedLayer P d.orientation r (i.val+1) (p.path.removed i))
      (other : Face G) (pre post : List (Face G)) (u v : Fin n),
      Fan P r other u ∧ Arrival P r other u t v ∧ other ≠ tail d.orientation (p.path.removed i) ∧
      L.faces = pre ++ [other] ++ post ∧ s other = false ∧
      (∀ g ∈ pre, s g = false) ∧
      (∀ g ∈ post, g ≠ tail d.orientation (p.path.removed i) → ∀ q, Adjacent g q →
        height P r (corner q) = height P r (corner t) → q ≠ t → ¬HasSaddleBContact d.peaks q) := by
  classical
  let Q := d.orientation
  let h := i.val+1
  let e := p.path.removed i
  let a := tail Q e
  let b := head Q e
  have th : height P r (corner t) = 6*(h+1) := last.symm
  have positive : 0 < h := by unfold h; omega
  have aA : a.val ∈ A := by dsimp [a,e,Q]; rw [p.sameRemoved]; exact (d.route.port i).1
  have bB : b.val ∈ B := by dsimp [b,e,Q]; rw [p.sameRemoved]; exact (d.route.port i).2.1
  have tA : t.val ∈ A := main_class_A_iff.mp ((saddle_root_color P r (classColor A B)
    (classColor_proper part ac bc cc) saddle).trans (main_class_A_iff.mpr ra))
  obtain ⟨L,_,_,_,_,_,_⟩ := low.opened
  have ah : height P r (corner a) = 6*h := (L.complete _).mp (List.mem_of_getLast? L.last)
  have ep : 0 < load P (layerPotential P r h) e := by
    dsimp [h,e]
    rw [←old_layer_agrees (d := d) low.lower,p.sameRemoved]
    exact (d.route.port i).2.2
  obtain ⟨x,y,xy,xW,yW,unique⟩ :=
    no_fractional_integer_kind P r part ac bc cc qa qb qc ra sq none saddle
  obtain ⟨q,u,v,_,_,_,z,_,fan,arr,qB,qh,uq,vq,zq,_,_,zB⟩ := entrance
  have regular (g : Face G) (gh : height P r (corner g) = 6*h) : arity P r g = 1 := by
    have nz : arity P r g ≠ 0 := by
      intro eq
      have aboveA := d.peaks.aAbove
      have aboveB := d.peaks.bAbove
      rcases (d.peaks.vacancies g).mp eq with eq|eq|eq
      · rw [eq,root_height] at gh; omega
      · rw [eq] at gh; omega
      · rw [eq] at gh; omega
    have notMore : ¬2 ≤ arity P r g := fun many => by rw [unique g many] at gh; omega
    omega
  have regA := regular a ah
  have qBcap : HasSaddleBContact d.peaks q := ⟨z,zq,zB⟩
  have ab : a ≠ b := fun eq => main_A_not_B part aA (by simpa only [eq] using bB)
  have outB : cutoffEdgeUsesB d.peaks h e = true := by
    apply (cutoff_fan_port_uses_upper_contact_of_same_color part ac bc cc qa qb qc ra sq
      saddle none positive th xy xW yW fan ah regA ep (main_sides Q e) ab
      uq qh (fun eq => main_A_not_B part tA (eq ▸ qB)) (by rw [main_class_B part qB,main_class_B part bB])).mpr
    exact qBcap
  obtain ⟨c,cC,uc,_,ch,cAshore⟩ := chosen_fan_upper_C_faces_A part ac bc sq tA
    (by omega) th xy xW yW arr qB vq qBcap
  have endA {g : Face G} {e' : Edge G} (ep' : 0 < load P (layerPotential P r h) e')
      (eg : tail Q e' = g) (ea : head Q e' = a) :
      cutoffEdgeUsesB d.peaks h e' = false := by
    have color := d.cyclic e'
    change classColor A B (head Q e') = classColor A B (tail Q e') + 1 at color
    rw [eg,ea,main_class_A_iff.mpr aA] at color
    have gCol : classColor A B g = 2 := by
      have calc3 := (by decide : ∀ x : ZMod 3, 0 = x+1 → x = 2)
      exact calc3 _ color
    have gC := (main_class_C_iff part).mp gCol
    have ag : a ≠ g := fun eq => (main_C_not_AB part gC).1 (eq ▸ aA)
    have sidesEq : sides e' = {a,g} := by rw [main_sides Q,eg,ea,Finset.pair_comm]
    apply Bool.eq_false_iff.mpr
    exact fun yes => cAshore
      ((cutoff_fan_port_uses_upper_contact_of_same_color part ac bc cc qa qb qc ra sq
        saddle none positive th xy xW yW fan ah regA ep' sidesEq ag uc ch
        (fun eq => (main_C_not_AB part cC).1 (eq.symm ▸ tA))
        ((main_class_C_iff part).mpr cC |>.trans gCol.symm)).mp yes)
  obtain ⟨other,u',v',fan',arr',neq,_,oh⟩ := last_lower_second_fan positive th xy xW yW fan arr
  obtain ⟨pre,post,split'⟩ := List.append_of_mem ((L.complete other).mpr oh)
  have split : L.faces = pre ++ [other] ++ post := by simpa using split'
  have localLabel (g : Face G) (gm : g ∈ L.faces) (go : g ≠ other) (ga : g ≠ a)
      {e₁ e₂ : Edge G} (ep₁ : 0 < load P (layerPotential P r h) e₁)
      (ep₂ : 0 < load P (layerPotential P r h) e₂) (eg₁ : g ∈ sides e₁) (eg₂ : g ∈ sides e₂) := by
    have gh := (L.complete g).mp gm
    have reg := regular g gh
    exact consecutive_cutoff_edges_use_same_cap part ac bc cc qa qb qc ra sq saddle none positive th
      xy xW yW gh reg (last_lower_only_fans_have_two_high_whites part ac bc cc ra sq positive
        fan fan' ah oh neq.symm gh reg ga go) (peaks := d.peaks) ep₁ ep₂ eg₁ eg₂
  obtain ⟨preB,postA⟩ := cutoff_split_rising_contacts L split neq.symm ep outB endA localLabel
  have ordered := p.last_lower_opened_monotone closed low.lower L
  rw [split'] at ordered
  obtain ⟨_,rest,monotone⟩ := List.pairwise_append.mp ordered
  have postKept := (List.pairwise_cons.mp rest).1
  have otherOff : s other = false := by
    apply Bool.eq_false_iff.mpr
    intro otherOn
    have falseInPre {g : Face G} (gh : height P r (corner g) = 6*h) (gs : s g = false) : g ∈ pre := by
      have mem := (L.complete g).mpr gh
      rw [split',List.mem_append,List.mem_cons] at mem
      exact mem.resolve_right (fun branch => Bool.false_ne_true (gs.symm.trans
        (branch.elim (fun eq => eq.symm ▸ otherOn) (fun gm => postKept g gm otherOn))))
    have root : s r = false := low.below r (by rw [root_height]; omega)
    have below {g} (walk : Inside (fun x => s x = false) r g) :
        height P r (corner g) ≤ 6*h := by
      induction walk with
      | nil => rw [root_height]; omega
      | @snoc g k prior adj ks step =>
        apply Classical.byContradiction
        intro upper
        obtain ⟨dt,left,right⟩ := adj
        have ar : sides (undirected dt) = {g,k} := by rw [dart_sides,left,right]
        have zg := (side_contains (show g ∈ sides (undirected dt) by rw [ar]; simp)).1
        have zk := (side_contains (show k ∈ sides (undirected dt) by rw [ar]; simp)).1
        have gap := (neighbor_face_gap P r zg zk).2
        have gMod := height_mod P r (corner g)
        have kMod := height_mod P r (corner k)
        simp [phase] at gMod kMod
        have gh : height P r (corner g) = 6*h := by omega
        have kh : height P r (corner k) = height P r (corner t) := by omega
        have kt : k ≠ t := by
          intro eq
          have edge : Adjacent g k := ⟨dt,left,right⟩
          exact last_lower_not_adjacent_to_saddle part ac bc cc qa qb qc ra sq saddle none gh th
            (eq ▸ edge)
        obtain ⟨z,zk,zB⟩ := preB g (falseInPre gh prior.last) k ⟨dt,left,right⟩ kh kt
        have kept := (p.last_lower_saddle_band_shores part ac bc cc qa qb qc ra sq saddle none
          closed ct cf last outT outH kh kt zk).2 zB
        exact Bool.false_ne_true (ks.symm.trans kept)
    have tooLow := below (cf r root d.peaks.aPeak aFalse)
    have peak := d.peaks.aAbove
    omega
  refine ⟨L,other,pre,post,u',v',fan',arr',neq,split,otherOff,?_,postA⟩
  intro g gm
  apply Bool.eq_false_iff.mpr
  exact fun yes => Bool.false_ne_true (otherOff.symm.trans (monotone g gm other (by simp) yes))

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.PureIntegerCapped.last_lower_cutoff_cap_arcs
