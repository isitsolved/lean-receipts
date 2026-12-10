import HeZhangSphere.Takeover330CompleteLastFanCaps

namespace HeZhang.FacialMap.Sphere.Branch330

open Site Fold Branch600
open scoped Classical

variable {n : ℕ} {G : Map n} {P Q : Bipartition G} {r t : Face G}
variable {A B C : List (List (Fin n))}

/-- Propagate the same cap label down a chain whose interior faces have
at most one upper white. The endpoint can be a fan. -/
private theorem propagate_cutoff_label
    {h : ℕ} {peaks : IntegerPeakPair P r t A B} {label : Bool}
    {R : Face G → Face G → Prop}
    (arc : ∀ {a b}, R a b → ∃ e, 0 < load P (layerPotential P r h) e ∧ a ∈ sides e ∧ b ∈ sides e)
    {stop : Face G} (xs : List (Face G)) (chain : (xs ++ [stop]).Chain' R)
    (localLabel : ∀ g ∈ xs, ∀ {e e' : Edge G},
      0 < load P (layerPotential P r h) e → 0 < load P (layerPotential P r h) e' →
      g ∈ sides e → g ∈ sides e' → cutoffEdgeUsesB peaks h e = cutoffEdgeUsesB peaks h e' ∧
      ∀ q, Adjacent g q → height P r (corner q) = height P r (corner t) → q ≠ t →
        (cutoffEdgeUsesB peaks h e = true ↔ HasSaddleBContact peaks q))
    {seed : Edge G} (seedPos : 0 < load P (layerPotential P r h) seed)
    (seedMark : cutoffEdgeUsesB peaks h seed = label)
    (seedSide : xs.head?.getD stop ∈ sides seed) :
    ∀ g ∈ xs, ∀ q, Adjacent g q → height P r (corner q) = height P r (corner t) → q ≠ t →
      (label = true ↔ HasSaddleBContact peaks q) := by
  induction xs generalizing seed with
  | nil => simp
  | cons a xs ih =>
    let next := xs.head?.getD stop
    have cons : xs ++ [stop] = next :: (xs ++ [stop]).tail := by
      cases xs <;> rfl
    have chainCons := chain
    change (a :: (xs ++ [stop])).Chain' R at chainCons
    rw [cons] at chainCons
    obtain ⟨adj,tailChain⟩ := List.chain'_cons.mp chainCons
    rw [←cons] at tailChain
    obtain ⟨e,ep,ea,en⟩ := arc adj
    have seedA : a ∈ sides seed := seedSide
    obtain ⟨same,rising⟩ := localLabel a (by simp) seedPos ep seedA ea
    intro g hg q adj qh qt
    rcases List.mem_cons.mp hg with eq|mem
    · subst g
      simpa only [seedMark] using rising q adj qh qt
    · exact ih tailChain (fun g gm => localLabel g (List.mem_cons_of_mem a gm))
        ep (same.symm.trans seedMark) en g mem q adj qh qt

private theorem cutoff_arc_incident {h : ℕ} {a b : Face G}
    (ab : MainLayerArc P Q r h a b) :
    ∃ e, 0 < load P (layerPotential P r h) e ∧ a ∈ sides e ∧ b ∈ sides e := by
  obtain ⟨e,ep,et,eh⟩ := ab
  exact ⟨e,ep,by rw [main_sides Q,et,eh]; simp,by rw [main_sides Q,et,eh]; simp⟩

/-- Along the opened cutoff, the rising contacts stay on the B cap up to
the other fan. Along the return arc to the selected fan, they stay on A. -/
theorem cutoff_split_rising_contacts
    {h : ℕ} {peaks : IntegerPeakPair P r t A B} {e : Edge G}
    (L : OrientedOpenedLayer P Q r h e)
    {a : Face G} {pre post : List (Face G)}
    (split : L.faces = pre ++ [a] ++ post)
    (tailNe : tail Q e ≠ a)
    (ep : 0 < load P (layerPotential P r h) e)
    (eB : cutoffEdgeUsesB peaks h e = true)
    (endA : ∀ {g d}, 0 < load P (layerPotential P r h) d → tail Q d = g → head Q d = tail Q e →
      cutoffEdgeUsesB peaks h d = false)
    (localLabel : ∀ g ∈ L.faces, g ≠ a → g ≠ tail Q e → ∀ {d d' : Edge G},
      0 < load P (layerPotential P r h) d → 0 < load P (layerPotential P r h) d' →
      g ∈ sides d → g ∈ sides d' → cutoffEdgeUsesB peaks h d = cutoffEdgeUsesB peaks h d' ∧
      ∀ q, Adjacent g q → height P r (corner q) = height P r (corner t) → q ≠ t →
        (cutoffEdgeUsesB peaks h d = true ↔ HasSaddleBContact peaks q)) :
    (∀ g ∈ pre, ∀ q, Adjacent g q → height P r (corner q) = height P r (corner t) → q ≠ t →
      HasSaddleBContact peaks q) ∧
    (∀ g ∈ post, g ≠ tail Q e → ∀ q, Adjacent g q →
      height P r (corner q) = height P r (corner t) → q ≠ t → ¬HasSaddleBContact peaks q) := by
  classical
  have whole := L.chain
  rw [split] at whole
  have preChain := (List.chain'_append.mp whole).1
  have postChain := (List.chain'_append.mp whole).2.1
  have preAf : ∀ g ∈ pre, g ≠ a := by
    have distinct := L.nodup
    rw [split,List.append_assoc,List.singleton_append] at distinct
    simp only [List.nodup_append,List.disjoint_cons_right] at distinct
    exact fun g gm eq => distinct.2.2.1 (eq ▸ gm)
  have postAf : ∀ g ∈ post, g ≠ a := by
    have distinct := L.nodup
    rw [split,List.append_assoc,List.singleton_append] at distinct
    exact fun g gm eq => (List.nodup_cons.mp (List.nodup_append.mp distinct).2.1).1 (eq ▸ gm)
  have postNonempty : post ≠ [] := by
    intro empty
    have last := L.last
    rw [split,empty,List.append_nil,List.getLast?_append_of_ne_nil pre (by simp : [a] ≠ [])] at last
    exact tailNe (Option.some.inj last).symm
  have postLast : post.getLast? = some (tail Q e) := by
    simpa only [split,List.getLast?_append_of_ne_nil _ postNonempty] using L.last
  have tailInPost := List.mem_of_getLast? postLast
  have preTail : ∀ g ∈ pre, g ≠ tail Q e := by
    have distinct := L.nodup
    rw [split] at distinct
    have dis := (List.nodup_append.mp distinct).2.2
    intro g gm eq
    exact (List.disjoint_left.mp dis) (List.mem_append_left _ gm) (eq.symm ▸ tailInPost)
  constructor
  · intro g gm q adj qh qt
    have seedSide : pre.head?.getD a ∈ sides e := by
      cases pre with
      | nil => simp at gm
      | cons x xs =>
        have first := L.first
        rw [split] at first
        have eq : x = head Q e := by simpa using first
        simp [main_sides Q,eq]
    have out := propagate_cutoff_label (fun w => cutoff_arc_incident w) pre preChain
      (fun g gm _ _ dp dp' dg dg' =>
        localLabel g (by rw [split]; exact List.mem_append_left _ (List.mem_append_left _ gm))
          (preAf g gm) (preTail g gm) dp dp' dg dg') ep eB seedSide g gm q adj qh qt
    exact out.mp rfl
  · intro g gm gt q adj qh qt
    have postRev : post.reverse.head? = some (tail Q e) := by simpa using postLast
    obtain ⟨ys,rev⟩ := List.head?_eq_some_iff.mp postRev
    have gYs : g ∈ ys := by
      have mem : g ∈ post.reverse := List.mem_reverse.mpr gm
      rw [rev,List.mem_cons] at mem
      exact mem.resolve_left gt
    cases ys with
    | nil => simp at gYs
    | cons y zs =>
      have longRev : ((y :: zs) ++ [a]).Chain' (fun x y => MainLayerArc P Q r h y x) := by
        have revChain := whole
        rw [List.append_assoc] at revChain
        have chain := (List.chain'_append.mp revChain).2.1
        have reverseChain := List.chain'_reverse.mpr chain
        rw [List.reverse_append,rev,List.reverse_singleton,List.cons_append] at reverseChain
        exact (List.chain'_cons.mp reverseChain).2
      have revL := List.chain'_reverse.mpr postChain
      rw [rev] at revL
      obtain ⟨d,dp,dt,dh⟩ := (List.chain'_cons.mp revL).1
      have dA := endA dp dt dh
      have loc (g : Face G) (gm : g ∈ y :: zs) := @localLabel g
        (by
          have inPost : g ∈ post := List.mem_reverse.mp (by rw [rev]; exact List.mem_cons_of_mem _ gm)
          rw [split]
          exact List.mem_append_right _ inPost)
        (postAf g (List.mem_reverse.mp (by rw [rev]; exact List.mem_cons_of_mem _ gm)))
        (by
          have nd := L.nodup
          rw [split] at nd
          have nd : post.reverse.Nodup := List.nodup_reverse.mpr (List.nodup_append.mp nd).2.1
          rw [rev] at nd
          exact fun eq => (List.nodup_cons.mp nd).1 (eq ▸ gm))
      have dif : y ∈ sides d := by rw [main_sides Q,dt,dh]; simp
      have revArc {x y : Face G} (w : MainLayerArc P Q r h y x) :
          ∃ e, 0 < load P (layerPotential P r h) e ∧ x ∈ sides e ∧ y ∈ sides e := by
        obtain ⟨b,hit,by',bx⟩ := cutoff_arc_incident w
        exact ⟨b,hit,bx,by'⟩
      have out := propagate_cutoff_label revArc (y :: zs) longRev
        (fun g gm _ _ dp dp' dg dg' => loc g gm dp dp' dg dg') dp dA dif g gYs q adj qh qt
      exact fun cap => Bool.false_ne_true (out.mpr cap)

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.cutoff_split_rising_contacts
