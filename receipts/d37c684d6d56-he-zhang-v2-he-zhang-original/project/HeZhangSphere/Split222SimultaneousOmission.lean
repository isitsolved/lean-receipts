import HeZhangSphere.Split222SimultaneousWalks
import HeZhangSphere.Branch222UnitCut

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem half_crossing {f : Fin n → ℚ} {e₁ e₂ e₃ e₄ : List (Edge G)}
    (loads : ∀ e, load P f e = load P (initial P r) e +
      toggle P r e₁ e + toggle P r e₂ e + toggle P r e₃ e + toggle P r e₄ e)
    {s : Face G → Bool} {h : ℚ}
    (flat : ∀ e : Edge G, BondEdge s e → f (src G e) = h ∧ f (dst G e) = h)
    (e : Edge G) (cross : BondEdge s e) :
    selected P r e ↔ e ∈ e₁ ∨ e ∈ e₂ ∨ e ∈ e₃ ∨ e ∈ e₄ := by
  classical
  have zero : load P f e = 0 := by obtain ⟨a,b⟩ := flat e cross; simp [load,a,b]
  have eq := loads e
  rw [zero] at eq
  unfold initial at eq
  rw [height_load] at eq
  by_cases a : e ∈ e₁ <;> by_cases b : e ∈ e₂ <;> by_cases c : e ∈ e₃ <;> by_cases d : e ∈ e₄ <;>
    by_cases sel : selected P r e <;> norm_num [toggle,toggleWeight,a,b,c,d,sel] at eq ⊢

/-- A residual matched omission of the actual four-walk half repair.
A crossed old selected edge belongs to one of those four walks. -/
def SquareHalfMatchedOmission {q t : Face G} (d : SameHeightHalfRepairCase P r q t)
    (A B C : List (List (Fin n))) : Prop :=
  let c := classColor (G := G) A B
  ∃ (f : Fin n → ℚ) (e₁ e₂ e₃ e₄ : List (Edge G)) (M : Perfect G) (s : Face G → Bool) (h : ℚ),
    Binary P f ∧ (support P f).card = 2*A.length+B.length ∧ (∀ g, occupancyQ P f g = 1) ∧
    (∀ e, load P f e = load P (initial P r) e +
      toggle P r e₁ e + toggle P r e₂ e + toggle P r e₃ e + toggle P r e₄ e) ∧
    (∃ v₁, RelayWalk P r c 0 1 r q v₁ e₁ ∧ v₁.Nodup ∧
      ∀ x ∈ v₁, height P r (corner x) ≤ height P r (corner q) ∧
        (c x = 0 → x = q ∨ height P r (corner x) < height P r (corner q))) ∧
    ((∃ v₂, RelayWalk P r c 0 1 d.peak t v₂ e₂ ∧ v₂.Nodup) ∧
      ∀ e ∈ e₂, d.peak ∈ sides e ∨ t ∈ sides e) ∧
    (∃ v₃, RelayWalk P r c 0 2 r t v₃ e₃ ∧ v₃.Nodup ∧
      ∀ x ∈ v₃, height P r (corner x) ≤ height P r (corner t) ∧
        (c x = 0 → x = t ∨ height P r (corner x) < height P r (corner t))) ∧
    ((∃ v₄, RelayWalk P r c 0 2 d.peak q v₄ e₄ ∧ v₄.Nodup) ∧
      ∀ e ∈ e₄, d.peak ∈ sides e ∨ q ∈ sides e) ∧
    (∃ g, s g = true) ∧ (∃ g, s g = false) ∧
    ConnectedSide (fun g => s g = true) ∧ ConnectedSide (fun g => s g = false) ∧
    (∀ e : Edge G, BondEdge s e → f (src G e) = h ∧ f (dst G e) = h) ∧
    (∀ b, charge P s b = 0) ∧ (∀ b x, Strict s b x → Strict s b (M.mate x)) ∧
    (∀ b, 2 ≤ Branch330.shoreCount s b A ∧ Branch330.shoreCount s b A = Branch330.shoreCount s b B ∧
      Branch330.shoreCount s b A = Branch330.shoreCount s b C) ∧
    (∀ e : Edge G, BondEdge s e →
      (selected P r e ↔ e ∈ e₁ ∨ e ∈ e₂ ∨ e ∈ e₃ ∨ e ∈ e₄))

/-- The square-core repair either attains the forcing budget or has
the matched omission described by its four actual walks. -/
theorem square_half_repair_exact_or_omission {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4)
    {q t : Face G} (qt : q ≠ t) (qs : 2 ≤ arity P r q) (ts : 2 ≤ arity P r t)
    (d : SameHeightHalfRepairCase P r q t) :
    cfSize G (2*A.length+B.length) ∨ SquareHalfMatchedOmission P r d A B C := by
  classical
  obtain ⟨f,e₁,e₂,e₃,e₄,bin,card,unit,loads,w₁,w₂,w₃,w₄⟩ :=
    square_half_repair_candidate P r part ac bc cc qa qb qc ra sq qt qs ts d
  by_cases done : forcing G (primalEdges G (support P f))
  · exact .inl ⟨primalEdges G (support P f),
      (support P f).nodup_toList.map (fun _ _ eq => Subtype.ext (Subtype.ext eq)),
      by simpa [primalEdges] using card,
      (fun e he => by
        obtain ⟨v,_,rfl⟩ := List.mem_map.mp he
        exact ⟨v.property,adjacent G v.val⟩),done⟩
  obtain ⟨M,s,h,yes,no,ct,cf,flat,zero,matched,tallies⟩ :=
    unit_missed_bond P part ac bc cc bin unit done
  exact .inr ⟨f,e₁,e₂,e₃,e₄,M,s,h,bin,card,unit,loads,w₁,w₂,w₃,w₄,yes,no,ct,cf,flat,zero,matched,tallies,
    half_crossing P r loads flat⟩

/-- Reversing which ray carries the first half-deficit exchanges the
two saddles and keeps the actual square core. -/
def SameHeightHalfRepairCase.swap {q t : Face G}
    (d : SameHeightHalfRepairCase P r q t) : SameHeightHalfRepairCase P r t q where
  layer := d.layer
  positive := d.positive
  heightQ := d.heightT
  heightT := d.heightQ
  peak := d.peak
  peakSquare := d.peakSquare
  peakArity := d.peakArity
  anchor := d.anchor
  anchorOnPeak := d.anchorOnPeak
  gateQ := d.gateT
  gateT := d.gateQ
  whiteQ := d.whiteT
  whiteT := d.whiteQ
  whiteDistinct := d.whiteDistinct.symm
  moveQ := d.moveT
  moveT := d.moveQ
  sideQ := d.sideT
  sideT := d.sideQ
  sideQOnSaddle := d.sideTOnSaddle
  sideTOnSaddle := d.sideQOnSaddle
  common := fun x => (d.common x).trans (by tauto)
  sideQ_single := d.sideT_single
  sideT_single := d.sideQ_single
  sideQ_outside := d.sideT_outside
  sideT_outside := d.sideQ_outside
  sides_apart := by
    apply Bool.eq_false_iff.mpr
    intro hit
    have eq := (d.sideT_single _).mp hit
    have self := (d.sideQ_single d.sideQ).mpr rfl
    exact Bool.false_ne_true (d.sides_apart.symm.trans (eq ▸ self))

/-- The only unresolved same-height case now supplies matched omissions
of both actual half repairs of one common square core. -/
theorem same_height_integer_exact_or_half_omissions {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (separated : ¬Disk.AdjacentSquares G)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x))
    {q t : Face G} (qs : 2 ≤ arity P r q) (ts : 2 ≤ arity P r t) (qt : q ≠ t)
    (equal : height P r (corner q) = height P r (corner t)) :
    cfSize G (2*A.length+B.length) ∨
      ∃ d : SameHeightHalfRepairCase P r q t, SquareHalfMatchedOmission P r d A B C ∧
        SquareHalfMatchedOmission P r (SameHeightHalfRepairCase.swap P r d) A B C := by
  rcases same_height_integer_forcing_or_square_core P r part ac bc cc qa qb qc ra sq separated noThree
    qs ts qt equal with done|residual
  · exact .inl done
  obtain ⟨d⟩ := residual
  rcases square_half_repair_exact_or_omission P r part ac bc cc qa qb qc ra sq qt qs ts d with done|one
  · exact .inl done
  rcases square_half_repair_exact_or_omission P r part ac bc cc qa qb qc ra sq qt.symm ts qs
    (SameHeightHalfRepairCase.swap P r d) with done|two
  · exact .inl done
  · exact .inr ⟨d,one,two⟩

#print axioms square_half_repair_exact_or_omission
#print axioms same_height_integer_exact_or_half_omissions
end HeZhang.FacialMap.Sphere.Branch222
