import ParityProof.PaletteCross

namespace ParityPalettes

theorem sig_congr {α : Type} (f g : α → Bool) (xs : List α)
    (h : ∀ x ∈ xs, f x = g x) : sig f xs = sig g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [sig]
    rw [h x (by simp),ih (fun t ht => h t (by simp [ht]))]

def eqMask (n w : Nat) (side : Bool) : Nat := sig (sameAt n w side) (crossRows n)

theorem eqMask_rename (p : Fin 4 → Fin 4) (hp : Function.Injective p)
    (n w : Nat) (side : Bool) :
    eqMask n (rename p ((n+1-side.toNat)/2) w) side = eqMask n w side :=
  sig_congr _ _ _ (same_rename p hp n w side)

def incompatible37 : Bool :=
  let left := (layer 15).map (fun w => eqMask 37 w false)
  let right := (layer 14).map (fun w => eqMask 37 w true)
  left.all fun l => right.all fun r => l &&& r != 0

end ParityPalettes
