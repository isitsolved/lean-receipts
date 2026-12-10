import HeZhangSphere.Branch330IntegerCapped
import HeZhangSphere.Branch330IntegerRootBond
import HeZhangSphere.Parallel330IntegerLast
import HeZhang.FacialLower

namespace HeZhang.FacialMap.Sphere.Branch330

open Site Fold Branch600
variable {n : ℕ} {G : Map n} {P : Bipartition G} {r t : Face G}
variable {A B C : List (List (Fin n))}

private theorem closed_reverse (s : Face G → Bool) (S : Finset (Edge G)) (P : Bipartition G) :
    (∀ e ∈ S, s (tail P e) = true → s (head P e) = true) ↔
    (∀ e ∈ S, (!s (tail (reverseMainOrientation P) e)) = true →
      (!s (head (reverseMainOrientation P) e)) = true) := by
  simp only [reverseMain_tail,reverseMain_head]
  constructor <;> intro h e mem
  all_goals
    have d := h e mem
    cases a : s (tail P e) <;> cases b : s (head P e) <;> simp_all

/-- The two protecting triangles rule out every cut closed on the old
repair. The root case uses parity propagation around its actual rim. -/
theorem PureIntegerCapped.no_original_closed {d : PureIntegerRoute P r t A B}
    (p : PureIntegerCapped d)
    (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (sep : ¬Disk.AdjacentSquares G)
    (saddle : 2 ≤ arity P r t) (none : ∀ x, ¬Critical P r (center x))
    {s : Face G → Bool} (closed : p.path.Closed s)
    (yes : ∃ a, s a = true) (no : ∃ a, s a = false)
    (cs : ∀ b, ConnectedSide (fun a => s a = b)) (zero : ∀ b, charge P s b = 0) :
    ¬(∀ e ∈ supp P d.f, s (tail d.orientation e) = true → s (head d.orientation e) = true) := by
  classical
  intro oldClosed
  have pr : d.peaks.bPeak ≠ r := fun h => main_A_not_B part ra (h ▸ d.peaks.bColor)
  have arity0 : arity P r d.peaks.bPeak = 0 := (d.peaks.vacancies _).mpr (.inr (.inr rfl))
  have exitA : d.exit.val ∈ A := d.route.arrive ▸ (d.route.port (Fin.last d.top)).1
  have exitNePeak : d.exit ≠ d.peaks.bPeak := fun h => main_A_not_B part exitA (h.symm ▸ d.peaks.bColor)
  have root := (p.root_tied s closed).1
  have peak := (p.peak_tied s closed).1
  have cross : ∃ e : Edge G, BondEdge s e := by
    by_contra! all
    obtain ⟨a,sa⟩ := yes
    obtain ⟨b,sb⟩ := no
    have same := dual_connected G s (fun e => Classical.not_not.mp (all e)) a b
    simp [sa,sb] at same
  have rootNotCross : ¬BondEdge s p.path.enter := by
    have same : s (tail d.orientation p.path.enter) = s (head d.orientation p.path.enter) := by
      rw [p.path.enter_tail,p.path.enter_head]
      exact root
    cases c : d.orientation.part (src G p.path.enter) <;> simpa [BondEdge,tail,head,c,eq_comm] using same
  have atRoot : r ∈ sides p.path.enter := by rw [main_sides d.orientation,p.path.enter_tail]; simp
  have impossible (u : Face G → Bool) (sameCut : ∀ e, BondEdge u e ↔ BondEdge s e)
      (samePeak : u d.exit = u d.peaks.bPeak)
      (uy : ∃ a, u a = true) (un : ∃ a, u a = false)
      (uc : ∀ b, ConnectedSide (fun a => u a = b)) (uz : ∀ b, charge P u b = 0)
      (uClosed : ∀ e ∈ supp P d.f, u (tail P e) = true → u (head P e) = true) : False := by
    obtain ⟨_,_,ends⟩ := integer_banded_closed_bond_cases P r part ac bc cc qa qb qc ra sq sep
      saddle none pr arity0 d.peaks.aColor d.peaks.aAbove d.strand d.bands d.binary d.fixed d.first d.occupied
      u uy un (uc true) (uc false) uClosed (uz _)
    rcases ends with ⟨_,all⟩|isolated
    · obtain ⟨e,he⟩ := cross
      exact rootNotCross (bond_on_face_is_full he (fun f hf => all f ((sameCut f).mpr hf)) atRoot)
    · have far := (isolated d.peaks.bPeak).mpr rfl
      exact exitNePeak ((isolated d.exit).mp (samePeak.trans far))
  rcases d.compatible with direct|backward
  · have dClosed : ∀ e ∈ supp P d.f, s (tail P e) = true → s (head P e) = true := by
      simpa only [direct] using oldClosed
    exact impossible s (fun _ => Iff.rfl) peak.symm yes no cs zero dClosed
  · let u (a : Face G) := !s a
    have uy : ∃ a, u a = true := by simpa [u] using no
    have un : ∃ a, u a = false := by simpa [u] using yes
    have uc (b) : ConnectedSide (fun a => u a = b) := by
      have eq (a : Face G) : u a = b ↔ s a = !b := by cases b <;> simp [u]
      simpa only [eq] using cs (!b)
    have uz (b) : charge P u b = 0 := by
      have eq (v : Fin n) : Strict u b v ↔ Strict s (!b) v := by
        cases b <;> simp [Strict,u]
      simpa only [charge,eq] using zero (!b)
    have uClosed : ∀ e ∈ supp P d.f, u (tail P e) = true → u (head P e) = true :=
      (closed_reverse u _ P).mpr (by simpa [u,backward] using oldClosed)
    exact impossible u (fun e => by simp [BondEdge,u]) (congrArg Bool.not peak.symm) uy un uc uz uClosed

/-- Every missed bond of the actual repaired and capped route breaks
one of its old AB ports, from the B-peak side towards the source side. -/
theorem PureIntegerCapped.crossing_of_not_forcing {d : PureIntegerRoute P r t A B}
    (p : PureIntegerCapped d)
    (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (sep : ¬Disk.AdjacentSquares G)
    (saddle : 2 ≤ arity P r t) (none : ∀ x, ¬Critical P r (center x))
    (failure : ¬forcing G (primalEdges G p.path.edgeSet)) :
    ∃ (M : Perfect G) (s : Face G → Bool) (i : Fin (d.top+1)),
      p.path.Closed s ∧ (∀ b, ConnectedSide (fun a => s a = b)) ∧
      (∀ b, charge P s b = 0) ∧ (∀ b v, Strict s b v → Strict s b (M.mate v)) ∧
      s r = false ∧ s d.peaks.bPeak = true ∧
      s (tail d.orientation (p.path.removed i)) = true ∧
      s (head d.orientation (p.path.removed i)) = false := by
  classical
  obtain ⟨M,s,yes,no,ct,cf,closed,zero,internal⟩ := matched_bond_of_not_forcing P _ failure
  have fixed (e : Edge G) (he : e ∈ p.path.edgeSet) : s (tail P e) = true → s (head P e) = true :=
    closed e ((primalEdges_mem G).mpr he)
  have package :
      ∃ u : Face G → Bool, p.path.Closed u ∧ (∃ g, u g = true) ∧ (∃ g, u g = false) ∧
        (∀ b, ConnectedSide (fun a => u a = b)) ∧ (∀ b, charge P u b = 0) ∧
        (∀ b v, Strict u b v → Strict u b (M.mate v)) := by
    have cs (b) : ConnectedSide (fun a => s a = b) := by cases b; exact cf; exact ct
    rcases d.compatible with dir|rev
    · exact ⟨s,by simpa [IntegerBackbone.Closed,dir] using fixed,yes,no,cs,zero,internal⟩
    · let u (a : Face G) := !s a
      have uy : ∃ a, u a = true := by simpa [u] using no
      have un : ∃ a, u a = false := by simpa [u] using yes
      have uc (b) : ConnectedSide (fun a => u a = b) := by
        have eq (a : Face G) : u a = b ↔ s a = !b := by cases b <;> simp [u]
        simpa only [eq] using cs (!b)
      have eq (b) (v : Fin n) : Strict u b v ↔ Strict s (!b) v := by cases b <;> simp [Strict,u]
      have uz (b) : charge P u b = 0 := by simpa only [charge,eq] using zero (!b)
      refine ⟨u,by simpa [IntegerBackbone.Closed,u,rev] using (closed_reverse s _ P).mp fixed,
        uy,un,uc,uz,?_⟩
      intro b v h
      exact (eq b (M.mate v)).mpr (internal (!b) v ((eq b v).mp h))
  obtain ⟨u,cu,uy,un,uc,uz,ui⟩ := package
  have broken := p.no_original_closed part ac bc cc qa qb qc ra sq sep saddle none cu uy un uc uz
  push_neg at broken
  obtain ⟨e,old,et,eh⟩ := broken
  have headFalse : u (head d.orientation e) = false := Bool.eq_false_iff.mpr eh
  have removed : e ∈ Finset.univ.image p.path.removed := by
    apply Classical.byContradiction
    intro ne
    have kept := p.path.edgeSet_kept old (fun i eq => ne (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,eq.symm⟩))
    exact eh (cu e kept et)
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp removed
  have rFalse : u r = false := Bool.eq_false_iff.mpr (fun hr =>
    Bool.false_ne_true (headFalse.symm.trans (p.path.follow u cu (p.path.from_root i) hr)))
  have qTrue : u d.peaks.bPeak = true := p.path.follow u cu (p.path.to_peak i) et
  exact ⟨M,u,i,cu,uc,uz,ui,rFalse,qTrue,et,headFalse⟩

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.PureIntegerCapped.no_original_closed
#print axioms HeZhang.FacialMap.Sphere.Branch330.PureIntegerCapped.crossing_of_not_forcing
