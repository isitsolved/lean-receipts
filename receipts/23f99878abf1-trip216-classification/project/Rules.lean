import Compare
import Optimal
set_option autoImplicit false
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192
namespace Trip.A486
theorem mix (a : Nat) : Bad ([.z] ++ ys a ++ [.b]) := by
  refine ⟨[.a] ++ [.a] ++ ys a,?_,?_⟩
  · simp only [wt_cat,wt_ys,wt,cost]; omega
  intro x y hx hy
  have h := sw [(B4,I)] [a] (A) (Y ⬝ Y) (by rfl) (by decide +kernel) x y hx hy
  simp only [wins,evalsM,evmm,evI] at h
  simp only [play_cat,play_ys,play,mat]
  exact h
theorem mixR (a : Nat) : Bad ([.b] ++ ys a ++ [.z]) := by
  refine ⟨[.a] ++ [.a] ++ ys a,?_,?_⟩
  · simp only [wt_cat,wt_ys,wt,cost]; omega
  intro x y hx hy
  have h := sw [(A,I)] [a] (B4) (Y ⬝ Y) (by rfl) (by decide +kernel) x y hx hy
  simp only [wins,evalsM,evmm,evI] at h
  simp only [play_cat,play_ys,play,mat]
  exact h
theorem longB (a b c : Nat) : Bad ([.b] ++ ys a ++ [.b] ++ ys b ++ [.b] ++ ys c ++ [.b]) := by
  refine ⟨[.z] ++ [.z] ++ [.z] ++ [.a] ++ [.a] ++ [.a] ++ ys a ++ ys b ++ ys c,?_,?_⟩
  · simp only [wt_cat,wt_ys,wt,cost]; omega
  intro x y hx hy
  have h := sw [(B4,I),(B4,I),(B4,I)] [a,b,c] (B4) (Y ⬝ Y ⬝ Y ⬝ A ⬝ A ⬝ A) (by rfl) (by decide +kernel) x y hx hy
  simp only [wins,evalsM,evmm,evI] at h
  simp only [play_cat,play_ys,play,mat]
  exact h
theorem longA (a b c d : Nat) : Bad ([.z] ++ ys a ++ [.z] ++ ys b ++ [.z] ++ ys c ++ [.z] ++ ys d ++ [.z]) := by
  refine ⟨[.b] ++ [.b] ++ [.a] ++ ys a ++ ys b ++ ys c ++ ys d,?_,?_⟩
  · simp only [wt_cat,wt_ys,wt,cost]; omega
  intro x y hx hy
  have h := sw [(A,I),(A,I),(A,I),(A,I)] [a,b,c,d] (A) (Y ⬝ B4 ⬝ B4) (by rfl) (by decide +kernel) x y hx hy
  simp only [wins,evalsM,evmm,evI] at h
  simp only [play_cat,play_ys,play,mat]
  exact h
theorem fourA0 (a b c : Nat) : Bad ([.a] ++ [.z] ++ ys a ++ [.z] ++ ys b ++ [.z] ++ ys c ++ [.z]) := by
  refine ⟨[.b] ++ [.b] ++ [.b] ++ ys a ++ ys b ++ ys c,?_,?_⟩
  · simp only [wt_cat,wt_ys,wt,cost]; omega
  intro x y hx hy
  have h := sw [(A,I),(A,I),(A,I)] [a,b,c] (A ⬝ Y) (B4 ⬝ B4 ⬝ B4) (by rfl) (by decide +kernel) x y hx hy
  simp only [wins,evalsM,evmm,evI] at h
  simp only [play_cat,play_ys,play,mat]
  exact h
theorem fourA1 (a b c : Nat) : Bad ([.z] ++ ys a ++ [.a] ++ [.z] ++ ys b ++ [.z] ++ ys c ++ [.z]) := by
  refine ⟨[.b] ++ [.b] ++ [.b] ++ ys a ++ ys b ++ ys c,?_,?_⟩
  · simp only [wt_cat,wt_ys,wt,cost]; omega
  intro x y hx hy
  have h := sw [(A ⬝ Y,I),(A,I),(A,I)] [a,b,c] (A) (B4 ⬝ B4 ⬝ B4) (by rfl) (by decide +kernel) x y hx hy
  simp only [wins,evalsM,evmm,evI] at h
  simp only [play_cat,play_ys,play,mat]
  exact h
theorem fourA2 (a b c : Nat) : Bad ([.z] ++ ys a ++ [.z] ++ ys b ++ [.a] ++ [.z] ++ ys c ++ [.z]) := by
  refine ⟨[.b] ++ [.b] ++ [.b] ++ ys a ++ ys b ++ ys c,?_,?_⟩
  · simp only [wt_cat,wt_ys,wt,cost]; omega
  intro x y hx hy
  have h := sw [(A,I),(A ⬝ Y,I),(A,I)] [a,b,c] (A) (B4 ⬝ B4 ⬝ B4) (by rfl) (by decide +kernel) x y hx hy
  simp only [wins,evalsM,evmm,evI] at h
  simp only [play_cat,play_ys,play,mat]
  exact h
theorem fourA3 (a b c : Nat) : Bad ([.z] ++ ys a ++ [.z] ++ ys b ++ [.z] ++ ys c ++ [.a] ++ [.z]) := by
  refine ⟨[.b] ++ [.b] ++ [.b] ++ ys a ++ ys b ++ ys c,?_,?_⟩
  · simp only [wt_cat,wt_ys,wt,cost]; omega
  intro x y hx hy
  have h := sw [(A,I),(A,I),(A ⬝ Y,I)] [a,b,c] (A) (B4 ⬝ B4 ⬝ B4) (by rfl) (by decide +kernel) x y hx hy
  simp only [wins,evalsM,evmm,evI] at h
  simp only [play_cat,play_ys,play,mat]
  exact h
theorem fourA4 (a b c : Nat) : Bad ([.z] ++ ys a ++ [.z] ++ ys b ++ [.z] ++ ys c ++ [.z] ++ [.a]) := by
  refine ⟨[.b] ++ [.b] ++ [.b] ++ ys a ++ ys b ++ ys c,?_,?_⟩
  · simp only [wt_cat,wt_ys,wt,cost]; omega
  intro x y hx hy
  have h := sw [(A,I),(A,I),(Y ⬝ A,I)] [a,b,c] (A) (B4 ⬝ B4 ⬝ B4) (by rfl) (by decide +kernel) x y hx hy
  simp only [wins,evalsM,evmm,evI] at h
  simp only [play_cat,play_ys,play,mat]
  exact h
end Trip.A486
