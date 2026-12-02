import PolySeedOrbit

namespace CubeCells.Seeds

def rep : Fin 16 → Pt := ![pt 1 0 0, pt 1 1 0, pt 1 2 0, pt 1 2 1, pt 1 2 2, pt 1 2 3,
  pt 0 0 0, pt 1 1 1, pt 2 2 2, pt 2 0 0, pt 3 0 0, pt 4 0 0, pt 5 0 0, pt 6 0 0, pt 7 0 0, pt 8 0 0]

def weights : Fin 16 → ℕ := ![6,12,24,24,24,48,1,8,8,6,6,6,6,6,6,6]

theorem orbit_weights (i : Fin 16) : (images (rep i)).card=weights i := by
  fin_cases i <;> decide +kernel

private def key (x : Pt) : ℚ×ℚ := (∑ i, |x i|, ∑ i, (x i)^2)

private theorem key_act (g : Sym) (x : Pt) : key (act g x)=key x := by
  apply Prod.ext
  · change (∑ i, |sign (g.2 i)*x (g.1 i)|)=_
    calc
      _ = ∑ i, |x (g.1 i)| := Finset.sum_congr rfl fun i _ => by cases g.2 i <;> simp [sign]
      _ = ∑ i, |x i| := Equiv.sum_comp g.1 (fun i => |x i|)
  · change (∑ i, (sign (g.2 i)*x (g.1 i))^2)=_
    calc
      _ = ∑ i, (x (g.1 i))^2 := Finset.sum_congr rfl fun i _ => by cases g.2 i <;> simp [sign]
      _ = ∑ i, (x i)^2 := Equiv.sum_comp g.1 (fun i => (x i)^2)

theorem disjoint_images {i j : Fin 16} (h : i≠j) : Disjoint (images (rep i)) (images (rep j)) := by
  have inj : Function.Injective (fun t => key (rep t)) := by
    unfold Function.Injective
    decide +kernel
  apply Finset.disjoint_left.mpr
  intro x hx hy
  rw [images_orbit] at hx hy
  obtain ⟨g,hg⟩ := mem_orbit.mp hx
  obtain ⟨k,hk⟩ := mem_orbit.mp hy
  exact h (inj ((key_act g _).symm.trans ((congrArg key (hg.trans hk.symm)).trans (key_act k _))))

theorem free123 : Free (rep 5) := by
  have c : (orbit (rep 5)).card = Fintype.card Sym := by
    rw [←images_orbit,orbit_weights,sym_card]; rfl
  have inj := (Finset.card_image_iff (s:=Finset.univ) (f:=fun g : Sym => act g (rep 5))).mp
    (by simpa only [Finset.card_univ,orbit] using c)
  exact fun _ _ e => inj (Finset.mem_univ _) (Finset.mem_univ _) e

end CubeCells.Seeds
