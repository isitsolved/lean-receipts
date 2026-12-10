import HeZhangSphere.Branch222FractionalCutTrace

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600 Branch330
open private high_white_wedge_saddle from HeZhangSphere.Branch222FractionalCutTrace

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- An approach to an integer peak records the seed of its increasing
route and the white endpoint of the last actual inward move. -/
inductive OuterTipRoute : Face G → Face G → Fin n → Prop where
  | last {q p b w} : Inward P r q p b w → OuterTipRoute q p w
  | earlier {q t p b w z} : Inward P r q t b w → OuterTipRoute t p z → OuterTipRoute q p z

theorem OuterTipRoute.rise {q p : Face G} {w : Fin n} (route : OuterTipRoute P r q p w) :
    height P r (corner q) < height P r (corner p) := by
  induction route with
  | last move => have := move.rise; omega
  | earlier move _ ih => have := move.rise; omega

private theorem forward_inward_unique (none : saddles P r = ∅)
    {q u v : Face G} {a b z w : Fin n} (first : Inward P r q u a z) (second : Inward P r q v b w) :
    u = v ∧ z = w := by
  have small : arity P r q ≤ 1 := by
    by_contra! many
    have mem : q ∈ saddles P r := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩
    simp [none] at mem
  have noWhite : highs P r q true = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x hx
    obtain ⟨xq,white,high⟩ := (high_mem P r).mp hx
    have bad := high_white_wedge_saddle P r xq white high first.start
    omega
  have centers : a = b := by
    by_contra ne
    have two := packing_length [a,b] (highs P r q false) (by simp [ne]) (by
      simp [(high_mem P r).mpr ⟨first.start.onFace,first.start.black,first.start.high⟩,
        (high_mem P r).mpr ⟨second.start.onFace,second.start.black,second.start.high⟩])
    have cap := (caps P r q).1
    unfold arity at small
    simp [noWhite] at cap
    simp at two
    omega
  subst b
  have same : z = w := by
    apply Classical.byContradiction
    intro different
    have lower := first.blackLegs w second.across (fun eq => different eq.symm)
    have flat := second.flat
    omega
  subst w
  refine ⟨?_,rfl⟩
  apply Classical.byContradiction
  intro different
  have out := ((first.tips P r u).2.mpr rfl).2
  have out' := ((second.tips P r v).2.mpr rfl).2
  exact out' (other_corners_shared (G.symmetric _ _ first.across) first.target out second.target (fun eq => different eq.symm))

theorem OuterTipRoute.unique (none : saddles P r = ∅)
    {q p : Face G} {z w : Fin n} (one : OuterTipRoute P r q p z) (two : OuterTipRoute P r q p w) :
    z = w := by
  induction one generalizing w with
  | last a =>
    cases two with
    | last b => exact (forward_inward_unique P r none a b).2
    | earlier b rest =>
      have eq := (forward_inward_unique P r none a b).1
      have bad := rest.rise P r
      rw [←eq] at bad
      omega
  | earlier a rest ih =>
    cases two with
    | last b =>
      have eq := (forward_inward_unique P r none a b).1
      have bad := rest.rise P r
      rw [eq] at bad
      omega
    | earlier b tail =>
      exact ih ((forward_inward_unique P r none a b).1.symm ▸ tail)

/-- A new rim edge of the outer cap records its own terminal entrance,
with the same seed as the whole strand. -/
def TerminalEdgeFrom (q p : Face G) (e : Edge G) : Prop :=
  ¬selected P r e → p ∈ sides e → ∃ w, atVertex w e ∧ OuterTipRoute P r q p w

theorem terminal_tip_contact {c : Face G → ZMod 3} (proper : ∀ e, c (left G e) ≠ c (right G e))
    {q t p : Face G} {b w : Fin n} (move : Inward P r q t b w) (rest : Strand P r t (corner p))
    {e : Edge G} (atW : atVertex w e) (there : t ∈ sides e) (side : p ∈ sides e) :
    ∃ z, atVertex z e ∧ OuterTipRoute P r q p z := by
  have ct := (rest.endpoint P r c proper).1.symm
  have eq : t = p := by
    simp only [sides,Finset.mem_insert,Finset.mem_singleton] at there side
    rcases there with a|a <;> rcases side with d|d
    · exact a.trans d.symm
    · exact (proper e ((congrArg c a).symm.trans (ct.trans (congrArg c d)))).elim
    · exact (proper e ((congrArg c d).symm.trans (ct.symm.trans (congrArg c a)))).elim
    · exact a.trans d.symm
  exact ⟨w,atW,.last (eq ▸ move)⟩

theorem TerminalEdgeFrom.prepend {q t p : Face G} {b w : Fin n} {e : Edge G}
    (tag : TerminalEdgeFrom P r t p e) (move : Inward P r q t b w) :
    TerminalEdgeFrom P r q p e := by
  intro new side
  obtain ⟨z,ze,last⟩ := tag new side
  exact ⟨z,ze,.earlier move last⟩

/-- A mixed port with its actual outer seed as an index. Both
alternating walks can be constructed from this one witness. -/
inductive MixedPortSeed : Fin n → Face G → Fin n → Face G → Prop where
  | third {v w : Fin n} {p g : Face G} (L : Link (G := G) v) {k a d : Fin 3} :
    k ≠ a → k ≠ d → a ≠ d → Third P r (L.face k) v →
    L.nbr a ∈ g.val → v ∉ g.val → Strand P r g (corner p) →
    ThirdEndpoint P r v (L.nbr d) w → MixedPortSeed v p w g
  | twoThirds {b v w : Fin n} {q t i j p : Face G} :
    TwoThirds P r q b v t → i ≠ j → b ∈ i.val → v ∈ i.val → b ∈ j.val → v ∈ j.val →
    Strand P r i (corner p) → Strand P r j (center w) → MixedPortSeed v p w i

theorem MixedPort.outer_seed {v w : Fin n} {p : Face G} (port : MixedPort P r v p w) :
    ∃ q, MixedPortSeed P r v p w q := by
  cases port with
  | third L ka kd ad h xi out path endp => exact ⟨_,.third L ka kd ad h xi out path endp⟩
  | twoThirds h ij bi vi bj vj path arm => exact ⟨_,.twoThirds h ij bi vi bj vj path arm⟩

#print axioms OuterTipRoute.unique
#print axioms terminal_tip_contact

end HeZhang.FacialMap.Sphere.Branch222
