import TanSmooth
import TanRecip

noncomputable section
open Real Set
namespace TanTail

theorem expansion_signs (F : ℝ → ℝ) (R : ℝ) (u : ℕ → ℝ) (hu : ∀ k, 0 < u k)
    (h : Expansion u (fun k => 2*k+2) R ((fun _ => (1:ℝ)) - F))
    (hp : ∀ x : ℝ, |x| < R → 0 < F x) :
    StrictConcaveOn ℝ (Ioo (-R) R) F ∧
    (∀ m : ℕ, 0 < m → ∀ x : ℝ, 0 < x → x < R → iteratedDeriv m F x < 0) ∧
    (∀ m : ℕ, ∀ x : ℝ, 0 < x → x < R → 0 < iteratedDeriv m (fun t => (F t)⁻¹) x) := by
  have he : (fun _ => (1:ℝ)) - ((fun _ => (1:ℝ)) - F) = F := sub_sub_cancel _ _
  have hd (m : ℕ) : ContDiffOn ℝ m F (Ioo (-R) R) := by
    rw [← he]
    exact contDiffOn_const.sub (h.smooth m)
  have hjet (m : ℕ) (hm : 0 < m) (x : ℝ) (hx : |x| < R) :
      iteratedDeriv m ((fun _ => (1:ℝ)) - F) x = -iteratedDeriv m F x := by
    rw [iteratedDeriv_sub contDiffAt_const
      ((hd m).contDiffAt (isOpen_Ioo.mem_nhds (abs_lt.mp hx))),
      iteratedDeriv_const, if_neg hm.ne', zero_sub]
  have hn : ∀ m : ℕ, 0 < m → ∀ x : ℝ, 0 < x → x < R → iteratedDeriv m F x < 0 := by
    intro m hm x hx hx'
    have ha := h.positive hu m hx hx'
    rw [hjet m hm x (by rwa [abs_of_pos hx])] at ha
    exact neg_pos.mp ha
  refine ⟨?_, hn, recip_positive _ _ hd hp hn⟩
  apply strictConcaveOn_of_deriv2_neg' (convex_Ioo _ _) (hd 0).continuousOn
  intro x hx
  have ha := h.second hu (abs_lt.mpr hx)
  rw [hjet 2 (by decide) x (abs_lt.mpr hx), iteratedDeriv_eq_iterate] at ha
  exact neg_pos.mp ha

end TanTail

