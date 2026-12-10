import HeZhangSphere.Takeover222HalfRepairCandidate

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600 Branch330
open private pair_on_path pair_unique from HeZhangSphere.Branch222Toggle

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem upper_edges_disjoint {c : Face G → ZMod 3} {p q t : Face G}
    (b : IntegerHalfUpper P r c 1 p t) (a : IntegerHalfUpper P r c 2 p q) :
    List.Disjoint b.edges a.edges := by
  apply List.disjoint_left.mpr
  intro e eb ea
  obtain ⟨x,y,x0,y1,xy⟩ := pair_on_path P r b.walk eb
  exact pair_unique (by decide : (1 : ZMod 3) ≠ 2) (by decide : (0 : ZMod 3) ≠ 2)
    ⟨y,x,y1,x0,by simpa [Finset.pair_comm] using xy⟩ (pair_on_path P r a.walk ea)

theorem RankedSquareHalfRepair.grouped_loads {A B : List (List (Fin n))} {q t : Face G}
    {d : SameHeightHalfRepairCase P r q t} (rep : RankedSquareHalfRepair P r A B d) :
    ∀ e, load P rep.potential e = load P (initial P r) e +
      toggle P r rep.downB.edges e + toggle P r (rep.upB.edges ++ rep.upC.edges) e +
      toggle P r rep.downC.edges e := by
  classical
  intro e
  have disj := List.disjoint_left.mp (upper_edges_disjoint P r rep.upB rep.upC)
  have combine : toggle P r (rep.upB.edges ++ rep.upC.edges) e =
      toggle P r rep.upB.edges e + toggle P r rep.upC.edges e := by
    by_cases a : e ∈ rep.upB.edges
    · simp [toggle,List.mem_append,a,disj a]
    · by_cases b : e ∈ rep.upC.edges <;> simp [toggle,List.mem_append,a,b]
  rw [rep.loads,combine]
  ring

theorem RankedSquareHalfRepair.upper_removal_layer {A B C : List (List (Fin n))} {q t : Face G}
    {d : SameHeightHalfRepairCase P r q t} (rep : RankedSquareHalfRepair P r A B d)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (ra : r.val ∈ A) (qs : 2 ≤ arity P r q) :
    ∀ e ∈ rep.upB.edges ++ rep.upC.edges, selected P r e → oldEdgeLayer P r e = d.layer+1 := by
  let c := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  have root0 : c r = 0 := by simp [c,classColor,ra]
  have q0 := (saddle_root_color P r c proper qs).trans root0
  have peak0 := (d.moveQ.same_color P r c proper).symm.trans q0
  intro e mem sel
  rcases List.mem_append.mp mem with b|a
  · have term := rep.upB.walk.selected_at_upper_half_terminal P r (by decide) peak0
      rep.upB.simple rep.upB.ends b sel
    have band := d.heightT.symm.trans (selected_at_height P r sel term)
    unfold oldEdgeLayer
    omega
  · have term := rep.upC.walk.selected_at_upper_half_terminal P r (by decide) peak0
      rep.upC.simple rep.upC.ends a sel
    have band := d.heightQ.symm.trans (selected_at_height P r sel term)
    unfold oldEdgeLayer
    omega

/-- The cut of the indexed candidate retains the actual matching and,
below the saddle, its two oppositely directed source crossings. -/
theorem ranked_half_repair_exact_or_bond {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (sep : ¬Disk.AdjacentSquares G)
    {q t : Face G} (qt : q ≠ t) (qs : 2 ≤ arity P r q) (ts : 2 ≤ arity P r t)
    (d : SameHeightHalfRepairCase P r q t) :
    cfSize G (2*A.length+B.length) ∨
      ∃ rep : RankedSquareHalfRepair P r A B d,
        Nonempty (RelayBond P r A B C rep.potential rep.downB.edges
          (rep.upB.edges ++ rep.upC.edges) rep.downC.edges (d.layer+1)) := by
  classical
  obtain ⟨rep⟩ := ranked_square_half_repair P r part ac bc cc qa qb qc ra sq qt qs ts d
  by_cases force : forcing G (primalEdges G (support P rep.potential))
  · exact .inl ⟨primalEdges G (support P rep.potential),
      (support P rep.potential).nodup_toList.map (fun _ _ eq => Subtype.ext (Subtype.ext eq)),
      by simpa [primalEdges] using rep.budget,
      (fun e he => by
        obtain ⟨v,_,rfl⟩ := List.mem_map.mp he
        exact ⟨v.property,adjacent G v.val⟩),force⟩
  exact .inr ⟨rep,relay_bond_of_failure P r part ac bc cc ra sq sep rep.binary rep.unit
    (rep.grouped_loads P r)
    (fun e mem sel => (rep.upper_removal_layer P r part ac bc cc ra qs e mem sel).ge)
    rep.downB.once rep.downC.once force⟩

/-- No edge withdrawn by a source half-walk belongs to a layer above
its terminal corner. -/
theorem IntegerHalfSource.removal_layer_le {c : Face G → ZMod 3} {j : ZMod 3} (j0 : j ≠ 0)
    {q : Face G} {k : ℕ} (source : IntegerHalfSource P r c j q k)
    {e : Edge G} (mem : e ∈ source.edges) (sel : selected P r e) :
    oldEdgeLayer P r e ≤ k+1 := by
  obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨_,_,_,_,_,tag⟩ := source_edge_slot P r j0.symm source.walk source.rank hit
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp hit
  rcases tag with ⟨absent,_⟩|⟨_,_,band⟩
  · exact False.elim (absent sel)
  · change oldEdgeLayer P r e = (i+1)/2 at band
    rw [source.length] at lt
    omega

theorem RankedSquareHalfRepair.crossed_layer_le {A B C : List (List (Fin n))} {q t : Face G}
    {d : SameHeightHalfRepairCase P r q t} (rep : RankedSquareHalfRepair P r A B d)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (ra : r.val ∈ A) (qs : 2 ≤ arity P r q)
    (bond : RelayBond P r A B C rep.potential rep.downB.edges
      (rep.upB.edges ++ rep.upC.edges) rep.downC.edges (d.layer+1)) {e : Edge G}
    (cross : BondEdge bond.shore e) (sel : selected P r e) :
    oldEdgeLayer P r e ≤ d.layer+1 := by
  rcases (relay_crossing P (rep.grouped_loads P r) bond.flat e cross).mp sel with h|h|h
  · exact rep.downB.removal_layer_le P r (by decide) h sel
  · exact (rep.upper_removal_layer P r part ac bc cc ra qs e h sel).le
  · exact rep.downC.removal_layer_le P r (by decide) h sel

/-- Same-height assembly with the original matching witnesses and the
indexed half-walks retained in both orientations of the square core. -/
theorem same_height_integer_exact_or_ranked_bonds {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (sep : ¬Disk.AdjacentSquares G)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x))
    {q t : Face G} (qs : 2 ≤ arity P r q) (ts : 2 ≤ arity P r t) (qt : q ≠ t)
    (equal : height P r (corner q) = height P r (corner t)) :
    cfSize G (2*A.length+B.length) ∨
      ∃ d : SameHeightHalfRepairCase P r q t,
        (∃ rep : RankedSquareHalfRepair P r A B d,
          Nonempty (RelayBond P r A B C rep.potential rep.downB.edges
            (rep.upB.edges ++ rep.upC.edges) rep.downC.edges (d.layer+1))) ∧
        (∃ rep : RankedSquareHalfRepair P r A B (d.swap P r),
          Nonempty (RelayBond P r A B C rep.potential rep.downB.edges
            (rep.upB.edges ++ rep.upC.edges) rep.downC.edges (d.layer+1))) := by
  rcases same_height_integer_exact_or_half_omissions P r part ac bc cc qa qb qc ra sq sep noThree
      qs ts qt equal with done|⟨d,_,_⟩
  · exact .inl done
  rcases ranked_half_repair_exact_or_bond P r part ac bc cc qa qb qc ra sq sep qt qs ts d with done|first
  · exact .inl done
  rcases ranked_half_repair_exact_or_bond P r part ac bc cc qa qb qc ra sq sep qt.symm ts qs
      (d.swap P r) with done|second
  · exact .inl done
  exact .inr ⟨d,first,second⟩

#print axioms IntegerHalfSource.removal_layer_le
#print axioms RankedSquareHalfRepair.crossed_layer_le
#print axioms same_height_integer_exact_or_ranked_bonds
#print axioms RankedSquareHalfRepair.grouped_loads
#print axioms RankedSquareHalfRepair.upper_removal_layer
#print axioms ranked_half_repair_exact_or_bond

end HeZhang.FacialMap.Sphere.Branch222
