import ParityProof.SharpParity

namespace ParityPalettes

def hasShared (n w : Nat) (side : Bool) (c : Fin 4) (both : Bool) (r : CrossRow) : Bool :=
  let length := (n+1-side.toNat)/2
  let a := parPos r side / 2
  let x := endDigit length w a == c.val
  let y := endDigit length w (a+r.2) == c.val
  if both then x && y else x || y

theorem hasShared_rename (p : Fin 4 → Fin 4) (hp : Function.Injective p)
    (n w : Nat) (side : Bool) (c : Fin 4) (both : Bool) (r : CrossRow) (hr : r ∈ crossRows n) :
    hasShared n (rename p ((n+1-side.toNat)/2) w) side (p c) both r =
      hasShared n w side c both r := by
  obtain ⟨_,ho,hb⟩ := crossBounds hr
  have hidx : (parPos r side)/2+r.2 < (n+1-side.toNat)/2 := by
    cases side <;> simp [parPos] <;> split <;> omega
  have hc : (p c).val = permDigit p c.val := by simp [permDigit, Nat.mod_eq_of_lt c.isLt]
  simp only [hasShared,endDigit,hc]
  rw [rename_digit,rename_digit,perm_eq _ hp _ _ (digit_lt _ _) c.isLt,
    perm_eq _ hp _ _ (digit_lt _ _) c.isLt] <;> omega

def marks (n w : Nat) (side : Bool) (c : Fin 4) : Nat × Nat :=
  (sig (hasShared n w side c true) (crossRows n),sig (hasShared n w side c false) (crossRows n))

theorem marks_rename (p : Fin 4 → Fin 4) (hp : Function.Injective p)
    (n w : Nat) (side : Bool) (c : Fin 4) :
    marks n (rename p ((n+1-side.toNat)/2) w) side (p c) = marks n w side c := by
  exact Prod.ext (sig_congr _ _ _ (hasShared_rename p hp n w side c true))
    (sig_congr _ _ _ (hasShared_rename p hp n w side c false))

def info (n w : Nat) (side : Bool) : Nat × List (Nat × Nat) :=
  (eqMask n w side, (List.finRange 4).map (marks n w side))

def incompatible35 : Bool :=
  let left := (layer 14).map (fun w => info 35 w false)
  let right := (layer 13).map (fun w => info 35 w true)
  left.all fun l => right.all fun r =>
    (l.1 &&& r.1 != 0) || l.2.all (fun a => r.2.all fun b => a.1 &&& b.2 != 0 || a.2 &&& b.1 != 0)

theorem overlap_of_ne_zero {α : Type} (f g : α → Bool) (xs : List α)
    (h : sig f xs &&& sig g xs ≠ 0) : ∃ t ∈ xs, f t = true ∧ g t = true := by
  by_contra! h'
  exact h (and_zero_of_avoids _ _ _ (by simpa using h'))

end ParityPalettes
