import Std

namespace HeZhang.Circulation

/-- Weighted sum over a list of vertices or arcs. -/
private def total (xs : List α) (f : α → Nat) : Nat :=
  (xs.map f).sum

private theorem total_swap (xs : List α) (ys : List β) (f : α → β → Nat) :
    total xs (fun x => total ys (f x)) =
      total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    induction ys with
    | nil => rfl
    | cons y ys ih => simpa [total] using ih
  | cons x xs ih =>
    change total ys (f x) + total xs _ = _
    rw [ih]
    clear ih
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      simp only [total, List.map_cons, List.sum_cons] at *
      omega

private theorem total_at [DecidableEq V] (vs : List V) (p : V) (w : Nat)
    (side : V → Bool) (hn : vs.Nodup) (hp : p ∈ vs) :
    total vs (fun v => if side v && decide (v = p) then w else 0) =
      (if side p then w else 0) := by
  induction vs with
  | nil => simp at hp
  | cons v vs ih =>
    obtain ⟨hv, hn⟩ := List.nodup_cons.mp hn
    rcases List.mem_cons.mp hp with h | h
    · subst v
      have hz : ∀ u ∈ vs, (if side u && decide (u = p) then w else 0) = 0 := by
        intro u hu
        have hne : u ≠ p := fun he => hv (he ▸ hu)
        simp [hne]
      have aux {xs : List V} (hh : ∀ u ∈ xs, (if side u && decide (u = p) then w else 0) = 0) :
          total xs (fun u => if side u && decide (u = p) then w else 0) = 0 := by
        induction xs with
        | nil => rfl
        | cons u us hi =>
          change (if _ then w else 0) + total us _ = 0
          rw [hh u (by simp), hi (by intro a ha; exact hh a (by simp [ha]))]
      change (if side p && decide (p = p) then w else 0) + total vs _ = _
      rw [aux hz]
      simp
    · have hne : v ≠ p := fun he => hv (he.symm ▸ h)
      change (if _ then w else 0) + total vs _ = _
      rw [ih hn h]
      simp [hne]

/-- Weight crossing from the true side to the false side. Zero-weight arcs
are allowed and lie outside the support. -/
def cutWeight (arcs : List E) (src dst : E → V) (weight : E → Nat)
    (side : V → Bool) : Nat :=
  (arcs.map (fun e => if side (src e) && !side (dst e) then weight e else 0)).sum

/-- Vertex conservation implies that the two directions of every cut carry
the same total weight. The arc list may include parallel arcs and loops. -/
theorem cut_balance [DecidableEq V] (vertices : List V) (arcs : List E)
    (src dst : E → V) (weight : E → Nat) (side : V → Bool)
    (uniqueVertices : vertices.Nodup) (complete : ∀ v, v ∈ vertices)
    (balance : ∀ v, (arcs.map (fun e => if v = src e then weight e else 0)).sum =
                    (arcs.map (fun e => if v = dst e then weight e else 0)).sum) :
    cutWeight arcs src dst weight side = cutWeight arcs dst src weight side := by
  have collect (endpoint : E → V) :
      total vertices (fun v => total arcs (fun e =>
          if side v && decide (v = endpoint e) then weight e else 0)) =
        total arcs (fun e => if side (endpoint e) then weight e else 0) := by
    rw [total_swap]
    exact congrArg (total arcs) (funext fun e =>
      total_at vertices (endpoint e) (weight e) side uniqueVertices (complete _))
  have localEq (v : V) :
      total arcs (fun e => if side v && decide (v = src e) then weight e else 0) =
      total arcs (fun e => if side v && decide (v = dst e) then weight e else 0) := by
    cases hs : side v <;> simp [hs, total, balance]
  have eqSides := congrArg (total vertices) (funext localEq)
  rw [collect src, collect dst] at eqSides
  have split (es : List E) :
      total es (fun e => if side (src e) then weight e else 0) + cutWeight es dst src weight side =
      total es (fun e => if side (dst e) then weight e else 0) + cutWeight es src dst weight side := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      cases hs : side (src e) <;> cases hd : side (dst e) <;>
        simp [total, cutWeight, hs, hd] at * <;> omega
  have h := split arcs
  omega

/-- A cut has zero outgoing weight precisely when no positive-weight arc
leaves it. -/
theorem cutWeight_zero_iff (arcs : List E) (src dst : E → V)
    (weight : E → Nat) (side : V → Bool) :
    cutWeight arcs src dst weight side = 0 ↔
      ∀ e ∈ arcs, 0 < weight e → side (src e) = true → side (dst e) = true := by
  induction arcs with
  | nil => simp [cutWeight]
  | cons e es ih =>
    change (if side (src e) && !side (dst e) then weight e else 0) +
      cutWeight es src dst weight side = 0 ↔ _
    rw [Nat.add_eq_zero_iff, ih, List.forall_mem_cons]
    cases hs : side (src e) <;> cases hd : side (dst e) <;> simp [hs, hd]

/-- If no positive arc leaves a side, every positive arc has both ends
on the same side. This is the support statement used for omitted cuts. -/
theorem no_crossing_of_no_exit [DecidableEq V] (vertices : List V) (arcs : List E)
    (src dst : E → V) (weight : E → Nat) (side : V → Bool)
    (uniqueVertices : vertices.Nodup) (complete : ∀ v, v ∈ vertices)
    (balance : ∀ v, (arcs.map (fun e => if v = src e then weight e else 0)).sum =
                    (arcs.map (fun e => if v = dst e then weight e else 0)).sum)
    (noExit : ∀ e ∈ arcs, 0 < weight e → side (src e) = true → side (dst e) = true) :
    ∀ e ∈ arcs, 0 < weight e → side (src e) = side (dst e) := by
  have hz := (cutWeight_zero_iff arcs src dst weight side).mpr noExit
  rw [cut_balance vertices arcs src dst weight side uniqueVertices complete balance] at hz
  have noEntry := (cutWeight_zero_iff arcs dst src weight side).mp hz
  intro e he hp
  have fwd := noExit e he hp
  have rev := noEntry e he hp
  cases hs : side (src e) <;> cases hd : side (dst e) <;> simp_all

end HeZhang.Circulation

#print axioms HeZhang.Circulation.cut_balance
#print axioms HeZhang.Circulation.cutWeight_zero_iff
#print axioms HeZhang.Circulation.no_crossing_of_no_exit
