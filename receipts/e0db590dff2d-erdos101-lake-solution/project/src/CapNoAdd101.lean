import CapDisplay101
import CapCurveTail101

noncomputable section
namespace CapNoAdd101
open Classical CapCub101 CapVal101 CapChart101 CapDiagonal101 CapNet101
open CapAD101 (Quad pop proper doubleZero)
open CapBall101 (Four Reorder convert)
set_option maxHeartbeats 1400000
variable {V : Type} {S : List V} {E : List (Quad V)} {Y : V → Pt}
  {q : Quad V → Four V} {role : V → Role} {label : V → ℂ × ℂ}
  {e f : Quad V} {i j : V}

def coeff (a : Fin 10 → ℝ) (i : ℕ) : ℝ := if h : i < 10 then a ⟨i,h⟩ else 0

theorem cols : (plane 3).cols = [0,1,2,3,4,5,6,7,8,9] := rfl

theorem cubic (a : Fin 10 → ℝ) (x : Pt) : poly101 3 (coeff a) x = cube a x := by
  simp only [poly101,fs,cols,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  rw [show (plane 3).mon 0 = [0,0,0] from rfl, show coeff a 0 = a 0 from rfl]
  rw [show (plane 3).mon 1 = [0,0,1] from rfl, show coeff a 1 = a 1 from rfl]
  rw [show (plane 3).mon 2 = [0,0,2] from rfl, show coeff a 2 = a 2 from rfl]
  rw [show (plane 3).mon 3 = [0,1,1] from rfl, show coeff a 3 = a 3 from rfl]
  rw [show (plane 3).mon 4 = [0,1,2] from rfl, show coeff a 4 = a 4 from rfl]
  rw [show (plane 3).mon 5 = [0,2,2] from rfl, show coeff a 5 = a 5 from rfl]
  rw [show (plane 3).mon 6 = [1,1,1] from rfl, show coeff a 6 = a 6 from rfl]
  rw [show (plane 3).mon 7 = [1,1,2] from rfl, show coeff a 7 = a 7 from rfl]
  rw [show (plane 3).mon 8 = [1,2,2] from rfl, show coeff a 8 = a 8 from rfl]
  rw [show (plane 3).mon 9 = [2,2,2] from rfl, show coeff a 9 = a 9 from rfl]
  simp only [word,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cube]
  ring

theorem curve {p : Form} (hp : p ∈ C) (np : p ≠ 0) :
    ∃ c : ℕ → ℝ, (∃ j ∈ (plane 3).cols, c j ≠ 0) ∧ ∀ x, poly101 3 c x = p x := by
  obtain ⟨a,rfl⟩ := hp
  refine ⟨coeff a,?_,cubic a⟩
  by_contra! bad
  have h : a = 0 := by
    ext i
    have hi : i.val ∈ (plane 3).cols := by
      apply List.mem_range.mpr
      exact i.isLt
    simpa [coeff,i.isLt] using bad _ hi
  exact np (by rw [h,map_zero])

theorem noDense (V : Type) : NoDenseAdd V := by
  intro J
  obtain ⟨B,M,_,hh⟩ := many (V:=V) J
  let D := B^2+3
  obtain ⟨N,tail⟩ := CapCurveTail101.tail (ι:=V) D (by unfold D; omega)
  refine ⟨M+N+1,?_⟩
  intro S E Y q role label hs h thin ord roles add
  by_contra! bad
  obtain ⟨p,hp,np,size⟩ := hh (Y:=Y) (q:=q) ⟨h,thin,ord,roles⟩ add (by omega) bad
  obtain ⟨c,hc,hc'⟩ := curve hp np
  have cap := tail S E Y h thin (by omega) 3 (by decide) (by unfold D; omega) c hc
  simp only [hc'] at cap
  let m := pop E (doubleZero (fun i => p (Y i) = 0))
  have hm : 0 < m := by
    by_contra! he
    change S.length^2 ≤ B^2 * m at size
    have hp' : 0 < S.length^2 := pow_pos (by omega) _
    rw [Nat.eq_zero_of_le_zero he,mul_zero] at size
    exact hp'.not_ge size
  have hD : B^2 < D^5 := lt_of_lt_of_le (show B^2 < D by unfold D; omega)
    (Nat.le_self_pow (by decide : (5:ℕ) ≠ 0) D)
  have strict := Nat.mul_lt_mul_of_pos_right hD hm
  exact strict.not_ge ((Nat.mul_le_mul_left (D^5) cap).trans
    ((Nat.mul_div_le _ _).trans size))

end CapNoAdd101

