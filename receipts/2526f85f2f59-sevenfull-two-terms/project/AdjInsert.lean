import AdjDefs

/-! Deleting any position and its rank, and the inverse insertion.
Here up r skips rank r while down r closes the gap. -/

noncomputable section
namespace Blockwise.Adj

def val {n : ℕ} (π : P n) (i : ℕ) := if h : i<n then (π ⟨i,h⟩).val else 0

theorem val_lt {n : ℕ} (π : P n) {i : ℕ} (hi : i < n) : val π i < n := by
  rw [val,dif_pos hi]
  exact Fin.isLt _

theorem val_inj {n : ℕ} (π : P n) {i j : ℕ} (hi : i < n) (hj : j < n)
    (h : val π i = val π j) : i=j := by
  rw [val,dif_pos hi,val,dif_pos hj] at h
  exact congrArg Fin.val (π.injective (Fin.ext h))

theorem val_ext {n : ℕ} {π τ : P n} (h : ∀ i < n, val π i = val τ i) : π=τ := by
  apply Equiv.ext
  intro i
  apply Fin.ext
  simpa [val,i.isLt] using h i i.isLt

theorem hit_iff {n : ℕ} (π : P n) {i : ℕ} (hi : i+1<n) :
    Hit π i ↔ val π i+1 = val π (i+1) ∨ val π (i+1)+1 = val π i := by
  have hi' : i<n := by omega
  rw [val,dif_pos hi',val,dif_pos hi]
  constructor
  · rintro ⟨a,b,ha,hb,he⟩
    rw [show (⟨i,hi'⟩:Fin n)=a from Fin.ext ha.symm,
      show (⟨i+1,hi⟩:Fin n)=b from Fin.ext hb.symm]
    exact he
  · exact fun h => ⟨⟨i,hi'⟩,⟨i+1,hi⟩,rfl,rfl,h⟩

def make {n : ℕ} (f : ℕ → ℕ) (hb : ∀ i<n, f i<n)
    (hi : ∀ i<n, ∀ j<n, f i=f j → i=j) : P n :=
  let g : Fin n → Fin n := fun x => ⟨f x,(hb x x.isLt)⟩
  have hg : Function.Injective g := fun x y h =>
    Fin.ext (hi x x.isLt y y.isLt (congrArg Fin.val h))
  Equiv.ofBijective g ⟨hg,Finite.surjective_of_injective hg⟩

theorem val_make {n : ℕ} (f : ℕ → ℕ) (hb : ∀ i<n, f i<n)
    (hi : ∀ i<n, ∀ j<n, f i=f j → i=j) {i : ℕ} (h : i<n) :
    val (make f hb hi) i = f i := by rw [val,dif_pos h]; rfl

def up (r x : ℕ) := if x<r then x else x+1
def down (r x : ℕ) := if x<r then x else x-1

theorem up_lt {n x : ℕ} (r : ℕ) (hx : x<n) : up r x < n+1 := by
  unfold up; split <;> omega

theorem up_ne (r x : ℕ) : up r x ≠ r := by unfold up; split <;> omega

theorem down_lt {n x r : ℕ} (hx : x<n+1) (hne : x ≠ r) (hr : r≤n) : down r x < n := by
  unfold down; split <;> omega

theorem down_up (r x : ℕ) : down r (up r x) = x := by
  unfold down up; split_ifs <;> omega

theorem up_down {r x : ℕ} (hne : x ≠ r) : up r (down r x) = x := by
  unfold up down; split_ifs <;> omega

theorem up_inj {r x y : ℕ} (h : up r x=up r y) : x=y := by
  exact (down_up r x).symm.trans ((congrArg (down r) h).trans (down_up r y))

theorem down_inj {r x y : ℕ} (hx : x≠r) (hy : y≠r) (h : down r x=down r y) : x=y := by
  exact (up_down hx).symm.trans ((congrArg (up r) h).trans (up_down hy))

def addAt {n j r : ℕ} (π : P n) (hj : j ≤ n) (hr : r ≤ n) : P (n+1) := by
  refine make (fun x => if x=j then r else up r (val π (down j x))) ?_ ?_
  · intro x hx
    dsimp only
    split
    · omega
    · next h => exact up_lt r (val_lt π (down_lt hx h hj))
  · intro x hx y hy h
    dsimp only at h
    split_ifs at h with h₁ h₂ h₃
    · omega
    · exact False.elim (up_ne _ _ h.symm)
    · exact False.elim (up_ne _ _ h)
    · exact down_inj h₁ h₃ (val_inj π (down_lt hx h₁ hj) (down_lt hy h₃ hj) (up_inj h))

theorem val_addAt {n j r x : ℕ} (π : P n) (hj : j ≤ n) (hr : r ≤ n) (hx : x<n+1) :
    val (addAt π hj hr) x = if x=j then r else up r (val π (down j x)) := by
  unfold addAt
  exact val_make _ _ _ hx

theorem val_add_here {n j r : ℕ} (π : P n) (hj : j ≤ n) (hr : r ≤ n) :
    val (addAt π hj hr) j = r := by rw [val_addAt π hj hr (by omega),if_pos rfl]

theorem val_add_up {n j r x : ℕ} (π : P n) (hj : j ≤ n) (hr : r ≤ n) (hx : x<n) :
    val (addAt π hj hr) (up j x) = up r (val π x) := by
  rw [val_addAt π hj hr (up_lt _ hx),if_neg (up_ne _ _),down_up]

theorem val_add_early {n j r x : ℕ} (π : P n) (hj : j ≤ n) (hr : r ≤ n) (hx : x<j) :
    val (addAt π hj hr) x = up r (val π x) := by
  rw [val_addAt π hj hr (by omega),if_neg hx.ne,down,if_pos hx]

theorem elsewhere {n j x : ℕ} (σ : P (n+1)) (hj : j≤n) (hx : x<n) :
    val σ (up j x) ≠ val σ j :=
  fun h => up_ne _ _ (val_inj σ (up_lt _ hx) (by omega) h)

def dropAt {n j : ℕ} (σ : P (n+1)) (hj : j ≤ n) : P n := by
  refine make (fun x => down (val σ j) (val σ (up j x))) ?_ ?_
  · intro x hx
    exact down_lt (val_lt σ (up_lt j hx)) (elsewhere σ hj hx)
      (Nat.le_of_lt_succ (val_lt σ (by omega)))
  · intro x hx y hy h
    exact up_inj (val_inj σ (up_lt j hx) (up_lt j hy)
      (down_inj (elsewhere σ hj hx) (elsewhere σ hj hy) h))

theorem val_dropAt {n j x : ℕ} (σ : P (n+1)) (hj : j ≤ n) (hx : x<n) :
    val (dropAt σ hj) x = down (val σ j) (val σ (up j x)) := by
  unfold dropAt
  exact val_make _ _ _ hx

theorem drop_add {n j r : ℕ} (π : P n) (hj : j ≤ n) (hr : r ≤ n) :
    dropAt (addAt π hj hr) hj = π := by
  apply val_ext
  intro x hx
  rw [val_dropAt _ hj hx,val_add_here,val_add_up π hj hr hx,down_up]

theorem add_drop {n j : ℕ} (σ : P (n+1)) (hj : j≤n) :
    addAt (dropAt σ hj) hj (Nat.le_of_lt_succ (val_lt σ (by omega : j<n+1))) = σ := by
  apply val_ext
  intro x hx
  rw [val_addAt _ _ _ hx]
  split
  · next he => rw [he]
  · next hn =>
    have hv : val σ x ≠ val σ j := fun h => hn (val_inj σ hx (by omega) h)
    rw [val_dropAt _ hj (down_lt hx hn hj),up_down hn,up_down hv]

end Blockwise.Adj
end
#print axioms Blockwise.Adj.add_drop
#print axioms Blockwise.Adj.drop_add

