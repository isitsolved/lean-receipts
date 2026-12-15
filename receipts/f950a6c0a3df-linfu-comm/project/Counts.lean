import Stats
namespace LF
def check4 (c : Nat) (f : Mark) (a : Four) (p : Six) :=
  (if c ≤ p.u then f p.h else 0) * flag a.k p.a.k
def cell (c : Nat) (f : Mark) (a : Four) (p : Six) :=
  check4 c f a p * flag a.x p.a.x * flag a.z p.a.z * flag (a.t+1) (p.a.t+1)

variable {l r : List W} {p q : score}
theorem at_cell (e : jointAt l r p q) (c : Nat) (f : Mark) (a : Four) :
    total l (fun w => cell c f a (p w)) = total r (fun w => cell c f a (q w)) := by
  let A (p : score) (z t : Rat) (w : W) :=
    check4 c f a (p w) * z^(p w).a.z * t^((p w).a.t+1)
  have ea (x z t : Rat) (nz : z ≠ 0) :
      pol l (fun w => (p w).a.x) (A p z t) x = pol r (fun w => (q w).a.x) (A q z t) x := by
    have d (p : score) (w : W) :
        A p z t w * x^(p w).a.x = val x z t c a.k f (p w) := by
      unfold A check4 val; split <;> grind
    simp only [pol,d,e x z t nz c a.k f]
  let B (p : score) (t : Rat) (w : W) :=
    check4 c f a (p w) * flag a.x (p w).a.x * t^((p w).a.t+1)
  have eb (z t : Rat) (nz : z ≠ 0) :
      pol l (fun w => (p w).a.z) (B p t) z = pol r (fun w => (q w).a.z) (B q t) z := by
    have d (p : score) (w : W) :
        A p z t w * flag a.x (p w).a.x = B p t w * z^(p w).a.z := by
      unfold A B; grind only
    have b := extract _ _ _ _ _ _ a.x (fun x _ => ea x z t nz)
    simp only [coeff,d] at b; exact b
  let C (p : score) (w : W) :=
    check4 c f a (p w) * flag a.x (p w).a.x * flag a.z (p w).a.z
  have ec (t : Rat) :
      pol l (fun w => (p w).a.t+1) (C p) t = pol r (fun w => (q w).a.t+1) (C q) t := by
    have d (p : score) (w : W) :
        B p t w * flag a.z (p w).a.z = C p w * t^((p w).a.t+1) := by
      unfold B C; grind only
    have b := extract _ _ _ _ _ _ a.z (fun z hz => eb z t hz)
    simp only [coeff,d] at b; exact b
  exact extract _ _ _ _ _ _ (a.t+1) (fun t _ => ec t)

def fiber4 (l : List W) (p : score) (a : Four) :=
  l.filter (fun w => decide (a = (p w).a))
def fiber (l : List W) (p : score) (a : Six) :=
  l.filter (fun w => decide (a = p w))

theorem total_count (l : List W) (g : W → Bool) :
    total l (fun w => if g w then 1 else 0) = ((l.filter g).length : Rat) := by
  induction l with
  | nil => rfl
  | cons w l ih =>
    cases h : g w <;> simp [h,ih,Rat.natCast_add] <;> grind

theorem cell_eq (c : Nat) (f : Mark) (a : Four) (s : Six) :
    cell c f a s = if c ≤ s.u ∧ a=s.a then f s.h else 0 := by
  unfold cell check4 flag
  cases s with
  | mk b u h => cases a; cases b; simp only [Four.mk.injEq]; grind

theorem four_eq (e : jointAt l r p q) (a : Four) :
    (fiber4 l p a).length = (fiber4 r q a).length := by
  apply Rat.natCast_inj.mp
  rw [fiber4,fiber4,← total_count,← total_count]
  simpa [cell_eq] using at_cell e 0 (fun _ => 1) a

theorem translate (l : List W) (p : score) (a : Six) :
    total l (fun w => cell a.u (flag a.h) a.a (p w)) =
    ((fiber l p a).length : Rat) + total l (fun w => cell (a.u+1) (flag a.h) a.a (p w)) := by
  rw [fiber,← total_count,← total_add]
  apply total_congr
  intro w _
  simp only [cell_eq,flag,decide_eq_true_eq]
  have v : a=p w ↔ a.a=(p w).a ∧ a.u=(p w).u ∧ a.h=(p w).h := by
    cases a; cases p w; simp
  grind

theorem six_eq (e : jointAt l r p q) (a : Six) :
    (fiber l p a).length = (fiber r q a).length := by
  apply Rat.natCast_inj.mp
  have h := at_cell e a.u (flag a.h) a.a
  rw [translate,translate,at_cell e] at h
  grind only
end LF
