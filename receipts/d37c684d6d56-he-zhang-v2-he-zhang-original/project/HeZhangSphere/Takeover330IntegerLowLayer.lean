import HeZhangSphere.Branch330IntegerLargeCapLastMass

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
variable {n : ℕ} {G : Map n} {P : Bipartition G} {r t : Face G}
variable {A B C : List (List (Fin n))}

private theorem split_bool_chain {α : Type*} (s : α → Bool) (l : List α)
    (mono : l.Chain' (fun a b => s a = true → s b = true)) :
    ∃ lo hi, l = lo ++ hi ∧ (∀ a ∈ lo, s a = false) ∧ (∀ a ∈ hi, s a = true) := by
  induction l with
  | nil => exact ⟨[],[],rfl,by simp,by simp⟩
  | cons a l ih =>
    cases sa : s a
    · obtain ⟨lo,hi,eq,low,high⟩ := ih (List.chain'_cons'.mp mono).2
      exact ⟨a :: lo,hi,by simp [eq],by simpa [sa] using low,high⟩
    · refine ⟨[],a :: l,rfl,by simp,?_⟩
      intro b bm
      have all (a : α) (l : List α)
          (h : (a :: l).Chain' (fun x y => s x = true → s y = true))
          (sa : s a = true) : ∀ b ∈ a :: l, s b = true := by
        induction l generalizing a with
        | nil => simp [sa]
        | cons c l ih =>
          intro b bm
          rcases List.mem_cons.mp bm with rfl|bm
          · exact sa
          · obtain ⟨step,rest⟩ := List.chain'_cons.mp h
            exact ih c rest (step sa) b bm
      exact all a l mono sa b bm

private theorem old_layer_agrees {d : PureIntegerRoute P r t A B}
    {h : ℕ} (lower : 6*h < height P r (corner t)) :
    integerSection d.f h = layerPotential P r h := by
  have mod := height_mod P r (corner t)
  simp [phase] at mod
  funext v
  have agree : (h : ℚ) ≤ d.f v ↔ h ≤ level P r v := by
    by_cases fixed : level P r v < height P r (corner t)/6
    · rw [d.fixed v fixed,initial]
      exact_mod_cast (Iff.rfl : h ≤ level P r v ↔ h ≤ level P r v)
    · have hv : h+1 ≤ level P r v := by omega
      have cv : ((h+1 : ℕ) : ℚ) ≤ (level P r v : ℚ) := by exact_mod_cast hv
      rcases d.bands.range P r v with eq|eq <;>
        rw [eq,initial] <;> push_cast at cv <;>
        exact iff_of_true (by linarith) (by omega)
  simp [integerSection,indicator,layerPotential,agree]

/-- The cutoff of an actual capped route strictly below the saddle is
an initial omitted segment followed by a retained suffix of the opened
original layer. Each directed link in that layer is an actual selected edge. -/
theorem PureIntegerCapped.lower_opened_suffix {d : PureIntegerRoute P r t A B}
    (p : PureIntegerCapped d)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (saddle : 2 ≤ arity P r t)
    (none : ∀ v, ¬Critical P r (center v))
    {s : Face G → Bool} (closed : p.path.Closed s) {i : Fin (d.top+1)}
    (lower : 6*(i.val+1) < height P r (corner t)) :
    ∃ L : OrientedOpenedLayer P d.orientation r (i.val+1) (p.path.removed i),
      ∃ lo hi, L.faces = lo ++ hi ∧
        (∀ a ∈ lo, s a = false) ∧ (∀ a ∈ hi, s a = true) := by
  classical
  let e := p.path.removed i
  have sectionPos (j : Fin (d.top+1)) :
      0 < load P (integerSection d.f (j.val+1)) (p.path.removed j) := by
    rw [p.sameRemoved]
    exact (d.route.port j).2.2
  have agree := old_layer_agrees (d := d) lower
  have ep : 0 < load P (layerPotential P r (i.val+1)) e := by
    rw [←agree]
    exact sectionPos i
  obtain ⟨_,_,_,_,_,unique⟩ := no_fractional_integer_kind P r part ac bc cc qa qb qc ra sq none saddle
  have bridge := d.peaks.bridge_at_saddle P r
  have mono {z : Site G} (hz : height P r (corner t) ≤ height P r z) :
      6*(i.val+1) < height P r z := lower.trans_le hz
  have regular (g : Face G) (gh : height P r (corner g) = 6*(i.val+1)) : arity P r g = 1 := by
    have nonzero : arity P r g ≠ 0 := by
      intro zero
      rcases (d.peaks.vacancies g).mp zero with rfl|rfl|rfl
      · rw [root_height] at gh; omega
      · have := d.peaks.aAbove; omega
      · have := d.peaks.bAbove; omega
    have nS : ¬2 ≤ arity P r g := fun h => lower.ne (gh.symm.trans (congrArg (fun a => height P r (corner a)) (unique g h)))
    omega
  obtain ⟨L₀⟩ := open_layer_below_peak_bridge P r
    (no_fractional_center_peak P r part ac bc cc qa qb qc ra sq none)
    (fun g gr zero => ((d.peaks.vacancies g).mp zero).resolve_left gr)
    ⟨mono bridge.1,bridge.2.mono (fun _ _ h => ⟨h.1,mono h.2.1,mono h.2.2⟩)⟩ regular e ep
  obtain ⟨L⟩ := L₀.oriented d.compatible
  refine ⟨L,split_bool_chain s _ (List.chain'_iff_get.mpr ?_)⟩
  intro j hj sa
  obtain ⟨f,pos,ft,fh⟩ := List.chain'_iff_get.mp L.chain j hj
  have diff : f ≠ e := by
    intro eq
    have atZero : L.faces[0]'(by omega) = head d.orientation e := by
      have h := L.first
      rw [List.head?_eq_getElem?,getElem?_pos _ _ (by omega)] at h
      exact Option.some.inj h
    have nextIsFirst := L.nodup.getElem_inj_iff.mp ((eq ▸ fh).symm.trans atZero.symm)
    omega
  have pos' : 0 < load P (integerSection d.f (i.val+1)) f := by rwa [agree]
  have keep := p.path.edgeSet_kept (integer_section_retains P d.binary pos') (fun k eq => by
    have h := integer_section_levels P d.binary pos' (eq.symm ▸ sectionPos k)
    have ik : i = k := Fin.ext (by omega)
    subst k
    exact diff eq)
  exact fh ▸ closed f keep (ft.symm ▸ sa)

/-- The terminal one or two faces are the only possible nonempty suffix
that retains no B face. -/
theorem PureIntegerCapped.lower_short_of_no_retained_B {d : PureIntegerRoute P r t A B}
    (p : PureIntegerCapped d)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (saddle : 2 ≤ arity P r t)
    (none : ∀ v, ¬Critical P r (center v))
    {s : Face G → Bool} (closed : p.path.Closed s) {i : Fin (d.top+1)}
    (lower : 6*(i.val+1) < height P r (corner t))
    (outT : s (tail d.orientation (p.path.removed i)) = true)
    (noB : ∀ g : Face G, height P r (corner g) = 6*(i.val+1) → g.val ∈ B → s g = false) :
    (∃ a : Face G, height P r (corner a) = 6*(i.val+1) ∧
      ∀ g, height P r (corner g) = 6*(i.val+1) → (s g = true ↔ g = a)) ∨
    (∃ (a c : Face G) (e : Edge G), a.val ∈ A ∧ c.val ∈ C ∧
      height P r (corner a) = 6*(i.val+1) ∧ sides e = {a,c} ∧ selected P r e ∧
      ∀ g, height P r (corner g) = 6*(i.val+1) → (s g = true ↔ g = a ∨ g = c)) := by
  classical
  obtain ⟨L,lo,hi,split,neg,pos⟩ :=
    p.lower_opened_suffix part ac bc cc qa qb qc ra sq saddle none closed lower
  let a := tail d.orientation (p.path.removed i)
  have aA : a.val ∈ A := by dsimp [a]; rw [p.sameRemoved]; exact (d.route.port i).1
  have aMem : a ∈ hi := by
    have hm := List.mem_of_getLast? L.last
    rw [split,List.mem_append] at hm
    exact hm.resolve_left (fun al => Bool.false_ne_true ((neg _ al).symm.trans outT))
  have aLev := (L.complete a).mp (split.symm ▸ List.mem_append_right lo aMem)
  have last : hi.getLast? = some a := by
    have h := L.last
    rwa [split,List.getLast?_append_of_ne_nil lo (List.ne_nil_of_mem aMem)] at h
  have exactCut (g) (gh : height P r (corner g) = 6*(i.val+1)) : s g = true ↔ g ∈ hi.reverse := by
    rw [List.mem_reverse]
    refine ⟨fun yes => ?_,pos g⟩
    have hm := (L.complete g).mpr gh
    rw [split,List.mem_append] at hm
    exact hm.resolve_left (fun gm => Bool.false_ne_true ((neg g gm).symm.trans yes))
  have chain := L.chain
  rw [split] at chain
  have reverseChain := (List.chain'_reverse.mpr (List.chain'_append.mp chain).2.1 :
    hi.reverse.Chain' (fun x y => MainLayerArc P d.orientation r (i.val+1) y x))
  have first : hi.reverse.head? = some a := by simpa using last
  cases hs : hi.reverse with
  | nil => simp [hs] at first
  | cons z rest =>
    simp [hs] at first
    subst z
    cases rest with
    | nil =>
      exact .inl ⟨a,aLev,fun g gh => by simpa [hs] using exactCut g gh⟩
    | cons c more =>
      rw [hs] at reverseChain
      obtain ⟨arc,restChain⟩ := List.chain'_cons.mp reverseChain
      obtain ⟨e,ep,et,eh⟩ := arc
      have cColor := d.cyclic e
      rw [et,eh,main_class_A_iff.mpr aA] at cColor
      have cC := (main_class_C_iff part).mp
        ((by decide : ∀ x : ZMod 3, 0 = x+1 → x = 2) _ cColor)
      have es : sides e = {a,c} := by rw [main_sides d.orientation,et,eh,Finset.pair_comm]
      have sel : selected P r e := by
        rw [layer_load] at ep
        intro he
        change level P r (src G e) = level P r (dst G e) at he
        simp [he] at ep
      cases more with
      | nil =>
        exact .inr ⟨a,c,e,aA,cC,aLev,es,sel,fun g gh => by simpa [hs] using exactCut g gh⟩
      | cons b more =>
        obtain ⟨⟨f,fp,ft,fh⟩,_⟩ := List.chain'_cons.mp restChain
        have bColor := d.cyclic f
        rw [ft,fh,(main_class_C_iff part).mpr cC] at bColor
        have bB := (main_class_B_iff part).mp
          ((by decide : ∀ x : ZMod 3, 2 = x+1 → x = 1) _ bColor)
        have bLev := positive_arc_layer P r _ fp b (ft ▸ main_tail_side d.orientation f)
        have bm : b ∈ hi.reverse := by simp [hs]
        exact (Bool.false_ne_true ((noB b bLev bB).symm.trans ((exactCut b bLev).mpr bm))).elim

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.PureIntegerCapped.lower_opened_suffix
#print axioms HeZhang.FacialMap.Sphere.Branch330.PureIntegerCapped.lower_short_of_no_retained_B
