import Ver6

/- Additional audit, separate from the archived v2 release.
   Use with Lean 4.19.0 after building Ver6. No new mathematical assumptions. -/
open HeZhang.FacialMap HeZhang.FacialMap.Sphere HeZhang.FacialMap.GraphModel
namespace Coverage
variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]

/-- Extreme square counts use all three colours, including ties.
    The equations avoid truncated subtraction and division. -/
def Result (P : PlaneInput H) (x y z : ℕ) : Prop :=
  let hi := max x (max y z)
  let lo := min x (min y z)
  let k := completeForcingNumber P
  k = clarNumber P + friesNumber P ∧
  6*k + 2*lo = 3*Fintype.card V + 12 + 2*hi ∧
  ∃ d : ℕ, k = P.faces.length + d ∧ hi = lo + 3*d ∧ d ≤ 2

private theorem ordered (P : PlaneInput H)
    {A B C : List (List (Fin (Fintype.card V)))}
    (part : (A ++ B ++ C).Perm (toMap P (Fintype.equivFin V)).faces)
    (a : CoversOnce A) (b : CoversOnce B) (c : CoversOnce C)
    (ab : B.length ≤ A.length) (bc : C.length ≤ B.length) :
    Result P (squares A) (squares B) (squares C) := by
  let G := toMap P (Fintype.equivFin V)
  obtain ⟨k,hk,_,offset,formula⟩ := Ver6.explicit_formula part a b c ab bc
  obtain ⟨ha,hb⟩ := exact_colored_face_numbers part a b c ab bc
  obtain ⟨ek,_,_⟩ := numbers_of_map_extrema P hk ha hb
  have cases4 := ordered_face_quotas G A B C part a b c ab bc
  have nf : G.faces.length = P.faces.length := by simp [G,toMap]
  change k + C.length = G.faces.length + A.length at offset
  unfold Result
  dsimp only
  refine ⟨he_zhang_original P, ?_, A.length - C.length, ?_⟩
  · rcases cases4 with h|h|h|h <;> omega
  · rcases cases4 with h|h|h|h <;> omega

private theorem anyOrder (P : PlaneInput H)
    {A B C : List (List (Fin (Fintype.card V)))}
    (p : (A ++ B ++ C).Perm (toMap P (Fintype.equivFin V)).faces)
    (a : CoversOnce A) (b : CoversOnce B) (c : CoversOnce C) :
    Result P (squares A) (squares B) (squares C) := by
  have bac := (List.perm_append_comm (l₁ := B) (l₂ := A)).append_right C |>.trans p
  have cab : (C ++ A ++ B).Perm (toMap P (Fintype.equivFin V)).faces := by
    rw [List.append_assoc]
    exact List.perm_append_comm.trans p
  have cba : (C ++ B ++ A).Perm (toMap P (Fintype.equivFin V)).faces := by
    rw [List.append_assoc]
    exact List.perm_append_comm.trans bac
  have acb := (List.perm_append_comm (l₁ := A) (l₂ := C)).append_right B |>.trans cab
  have bca := (List.perm_append_comm (l₁ := B) (l₂ := C)).append_right A |>.trans cba
  rcases le_total A.length B.length with ab|ba
  · rcases le_total B.length C.length with bc|cb
    · simpa only [Result,max_assoc,max_comm,max_left_comm,min_assoc,min_comm,min_left_comm] using
        ordered P cba c b a bc ab
    rcases le_total A.length C.length with ac|ca
    · simpa only [Result,max_assoc,max_comm,max_left_comm,min_assoc,min_comm,min_left_comm] using
        ordered P bca b c a cb ac
    · simpa only [Result,max_assoc,max_comm,max_left_comm,min_assoc,min_comm,min_left_comm] using
        ordered P bac b a c ab ca
  · rcases le_total A.length C.length with ac|ca
    · simpa only [Result,max_assoc,max_comm,max_left_comm,min_assoc,min_comm,min_left_comm] using
        ordered P cab c a b ac ba
    rcases le_total B.length C.length with bc|cb
    · simpa only [Result,max_assoc,max_comm,max_left_comm,min_assoc,min_comm,min_left_comm] using
        ordered P acb a c b ca bc
    · exact ordered P p a b c ba cb

/-- Theorem 1 and the numerical excess, on the published finite input.
    There is a proper colouring. Every proper colouring gives the formula.
    The lists partition all faces with multiplicity and are precisely its colour fibres. -/
theorem paper_theorem_one (P : PlaneInput H) :
    let G := toMap P (Fintype.equivFin V)
    (∃ col : Face G → ZMod 3, ∀ e : Edge G, col (left G e) ≠ col (right G e)) ∧
    ∀ col : Face G → ZMod 3, (∀ e : Edge G, col (left G e) ≠ col (right G e)) →
      ∃ A B C : List (List (Fin (Fintype.card V))),
        (A ++ B ++ C).Perm G.faces ∧
        (∀ f : Face G, (f.val ∈ A ↔ col f = 0) ∧
          (f.val ∈ B ↔ col f = 1) ∧ (f.val ∈ C ↔ col f = 2)) ∧
        Result P (squares A) (squares B) (squares C) := by
  intro G
  refine ⟨face_three_color G, ?_⟩
  intro col proper
  obtain ⟨A,B,C,p,a,b,c,h⟩ :=
    color_classes_from_coloring G col proper 0 1 2 (by decide) (by decide) (by decide)
  exact ⟨A,B,C,p,h,anyOrder P p a b c⟩

#print Result
#check @paper_theorem_one
#print axioms paper_theorem_one
end Coverage
