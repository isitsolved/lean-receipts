import Words
import Grammar
set_option autoImplicit false
namespace Trip.A486
def Top (i j : Start) (w : W) :=
  ∀ i' j' w', size i' j' w' = size i j w → val i' j' w' ≤ val i j w
def Attains (n : Nat) (i j : Start) (w : W) :=
    size i j w = n ∧ val i j w = (M f n : Int)
theorem bound {n : Nat} (hn : 53 ≤ n) (i j : Start) (w : W) (h : size i j w = n) :
    val i j w ≤ (M f n : Int) := by
  have t := (characterization (n-10) (M f n) (by omega)).mp
    (by rw [Nat.sub_add_cancel (by omega)]; exact Nat.le_refl _)
  have h1 : w ≠ [] := by
    intro e
    have u : age i ≤ 7 := by cases i <;> decide
    have v : age j ≤ 7 := by cases j <;> decide
    rw [size,e,wt] at h; omega
  obtain ⟨p,k,rfl⟩ : ∃ p k, w = p ++ [k] := by
    cases e : w.reverse with
    | nil => simp at e; contradiction
    | cons k p => exact ⟨p.reverse,k,by rw [← List.reverse_reverse w,e,List.reverse_cons]⟩
  rw [← wordScore]
  exact Int.ofNat_le.mpr (t (i,p,k,j) (by have := wordSize i p k j; omega))
theorem top {n : Nat} {i j : Start} {w : W} (hn : 53 ≤ n) (a : Attains n i j w) :
    Top i j w := by
  intro u v q h
  rw [a.2]
  exact bound hn _ _ _ (h.trans a.1)
theorem attained (n : Nat) (hn : 53 ≤ n) : ∃ i j w, Attains n i j w := by
  have nz : 0 < M f n := by
    have h := (M_le f n (M f n)).mp (Nat.le_refl _) (List.replicate n true) (by simp)
    have h' (m : Nat) : (walk (step f) (List.replicate m true)).1 = 1 := by
      induction m with
      | zero => rfl
      | succ m ih => rw [List.replicate_succ,walk]; exact ih
    unfold peak at h; have := h' n; omega
  apply Classical.byContradiction
  intro neg
  have e : M f (n-10+10) ≤ M f n - 1 := by
    apply (characterization _ _ (by omega)).mpr
    rintro ⟨i,p,k,j⟩ h
    have s := wordSize i p k j
    have hs : size i j (p++[k]) = n := by omega
    have u := bound hn i j (p++[k]) hs
    have lo : val i j (p++[k]) ≠ (M f n : Int) :=
      fun q => neg ⟨i,j,p++[k],hs,q⟩
    rw [← wordScore] at u lo
    omega
  rw [Nat.sub_add_cancel (by omega)] at e; omega
theorem revAttain {n : Nat} {i j : Start} {w : W} (a : Attains n i j w) :
    Attains n j i w.reverse := ⟨(reverseSize _ _ _).symm.trans a.1,(reverseVal _ _ _).symm.trans a.2⟩
def Bad (w : W) := ∃ v, wt v = wt w ∧
  ∀ x y, Context x → Context y → pair (play w x) y < pair (play v x) y
theorem exclude {i j : Start} {p q w : W} (h : Top i j (p++w++q)) (e : Bad w) : False := by
  obtain ⟨v,hv,b⟩ := e
  have t := h i j (p++v++q) (by simp only [size,wt_cat,hv])
  unfold val at t
  rw [play_cat,play_cat p v,play_cat _ q,play_cat p w,back q,back q] at t
  exact Int.not_le.mpr (b _ _ (ctx i p) (ctx j q.reverse)) t
end Trip.A486
