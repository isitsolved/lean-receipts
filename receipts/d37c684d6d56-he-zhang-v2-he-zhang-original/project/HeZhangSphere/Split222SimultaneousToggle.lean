import HeZhangSphere.Split222SimultaneousCore
import HeZhangSphere.Branch222Toggle

namespace HeZhang.FacialMap.Sphere.Branch222
open Matrix Site Fold Branch600
open scoped BigOperators Matrix
open private sum_toggle pair_on_path pair_unique path_mass path_face_mass path_flux
  oriented_step initial_flux side_load from HeZhangSphere.Branch222Toggle
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- Swapping the two lower and two upper half-deficit walks gives a
binary potential of unchanged budget. The four walks attach different
color pairs at each of the two saddles. -/
theorem square_half_repair_toggle_walks
    (c : Face G → ZMod 3) (proper : ∀ e, c (left G e) ≠ c (right G e))
    {q t g : Face G} (root : c r = 0) (q0 : c q = 0) (t0 : c t = 0) (g0 : c g = 0)
    {v₁ v₂ v₃ v₄ : List (Face G)} {e₁ e₂ e₃ e₄ : List (Edge G)}
    (w₁ : RelayWalk P r c 0 1 r q v₁ e₁) (n₁ : v₁.Nodup)
    (w₂ : RelayWalk P r c 0 1 g t v₂ e₂) (n₂ : v₂.Nodup)
    (w₃ : RelayWalk P r c 0 2 r t v₃ e₃) (n₃ : v₃.Nodup)
    (w₄ : RelayWalk P r c 0 2 g q v₄ e₄) (n₄ : v₄.Nodup)
    (disjB : List.Disjoint e₁ e₂) (disjC : List.Disjoint e₃ e₄) :
    ∃ f : Fin n → ℚ, Binary P f ∧ (support P f).card = (support P (initial P r)).card ∧
      (∀ x, occupancyQ P f x = occupancyQ P (initial P r) x +
        (if x = r then 1 else 0) + (if x = g then 1 else 0) -
        (if x = q then 1 else 0) - (if x = t then 1 else 0)) ∧
      ∀ e, load P f e = load P (initial P r) e +
        toggle P r e₁ e + toggle P r e₂ e + toggle P r e₃ e + toggle P r e₄ e := by
  classical
  have nd₁ := RelayWalk.edge_nodup P r c 0 1 w₁ n₁
  have nd₂ := RelayWalk.edge_nodup P r c 0 1 w₂ n₂
  have nd₃ := RelayWalk.edge_nodup P r c 0 2 w₃ n₃
  have nd₄ := RelayWalk.edge_nodup P r c 0 2 w₄ n₄
  obtain ⟨s,ss,order⟩ := cyclic_order P c proper
  let eps : ℚ := if s = (0 : ZMod 3)-1 then 1 else -1
  have signs : (if s = (0 : ZMod 3)-2 then (1 : ℚ) else -1) = -eps := by
    have hs : s = (0 : ZMod 3)-1 ∨ s = (0 : ZMod 3)-2 :=
      (by decide : ∀ s : ZMod 3, s ≠ 0 → s = 0-1 ∨ s = 0-2) s ss
    rcases hs with h|h
    · simp only [eps,h,if_true,eq_self,if_pos rfl,if_neg (show (0 : ZMod 3)-1 ≠ 0-2 by decide)]
    · simp only [eps,h,if_true,eq_self,if_pos rfl,if_neg (show (0 : ZMod 3)-2 ≠ 0-1 by decide),neg_neg]
  let F (e : Edge G) := load P (initial P r) e +
    toggle P r e₁ e + toggle P r e₂ e + toggle P r e₃ e + toggle P r e₄ e
  have flowB (e) (a b : Face G) (ac : c a = 0) (bc : c b = 1) (ab : sides e = {a,b}) (x) :
      incidence (tail P) (head P) e x = eps*((if a = x then 1 else 0)-(if b = x then 1 else 0)) :=
    oriented_step P order (by decide : (0 : ZMod 3)-1 ≠ 1-0) e a b ac bc ab x
  have flowC (e) (a b : Face G) (ac : c a = 0) (bc : c b = 2) (ab : sides e = {a,b}) (x) :
      incidence (tail P) (head P) e x = -eps*((if a = x then 1 else 0)-(if b = x then 1 else 0)) := by
    rw [oriented_step P order (by decide : (0 : ZMod 3)-2 ≠ 2-0) e a b ac bc ab x,signs]
  have flat (x : Face G) : (∑ e : Edge G, incidence (tail P) (head P) e x * F e) = 0 := by
    have f₁ := path_flux P r eps w₁ x (fun e a b ac bc ab => flowB e a b ac bc ab x)
    have f₂ := path_flux P r eps w₂ x (fun e a b ac bc ab => flowB e a b ac bc ab x)
    have f₃ := path_flux P r (-eps) w₃ x (fun e a b ac bc ab => flowC e a b ac bc ab x)
    have f₄ := path_flux P r (-eps) w₄ x (fun e a b ac bc ab => flowC e a b ac bc ab x)
    simp_rw [F,mul_add,Finset.sum_add_distrib,initial_flux P r x,
      sum_toggle P r e₁ nd₁,sum_toggle P r e₂ nd₂,sum_toggle P r e₃ nd₃,sum_toggle P r e₄ nd₄,
      f₁,f₂,f₃,f₄]
    ring
  obtain ⟨f,val⟩ := integrate_load P F flat
  have old := initial_binary P r
  have cross {e : Edge G}
      (ab : ∃ a b, c a = 0 ∧ c b = 1 ∧ sides e = {a,b})
      (ac : ∃ a b, c a = 0 ∧ c b = 2 ∧ sides e = {a,b}) : False := by
    apply pair_unique (by decide : (1 : ZMod 3) ≠ 2) (by decide : (0 : ZMod 3) ≠ 2) (two := ac)
    obtain ⟨a,b,ai,bj,eq⟩ := ab
    exact ⟨b,a,bj,ai,by simpa [Finset.pair_comm] using eq⟩
  have bin : Binary P f := by
    intro e
    rw [val]
    by_cases a : e ∈ e₁
    · have b : e ∉ e₂ := fun h => List.disjoint_left.mp disjB a h
      have c' : e ∉ e₃ := fun h => cross (pair_on_path P r w₁ a) (pair_on_path P r w₃ h)
      have d : e ∉ e₄ := fun h => cross (pair_on_path P r w₁ a) (pair_on_path P r w₄ h)
      unfold F initial
      rw [height_load]
      by_cases sel : selected P r e <;> simp [toggle,toggleWeight,a,b,c',d,sel]
    by_cases b : e ∈ e₂
    · have c' : e ∉ e₃ := fun h => cross (pair_on_path P r w₂ b) (pair_on_path P r w₃ h)
      have d : e ∉ e₄ := fun h => cross (pair_on_path P r w₂ b) (pair_on_path P r w₄ h)
      unfold F initial
      rw [height_load]
      by_cases sel : selected P r e <;> simp [toggle,toggleWeight,a,b,c',d,sel]
    by_cases c' : e ∈ e₃
    · have d : e ∉ e₄ := fun h => List.disjoint_left.mp disjC c' h
      unfold F initial
      rw [height_load]
      by_cases sel : selected P r e <;> simp [toggle,toggleWeight,a,b,c',d,sel]
    by_cases d : e ∈ e₄
    · unfold F initial
      rw [height_load]
      by_cases sel : selected P r e <;> simp [toggle,toggleWeight,a,b,c',d,sel]
    simpa [F,toggle,a,b,c',d] using old e
  have s₁ : (∑ e : Edge G, toggle P r e₁ e) = 0 := by
    simpa [path_mass P r (by decide : (0 : ZMod 3) ≠ 1) w₁,root,q0] using
      sum_toggle P r e₁ nd₁ (fun _ => 1)
  have s₂ : (∑ e : Edge G, toggle P r e₂ e) = 0 := by
    simpa [path_mass P r (by decide : (0 : ZMod 3) ≠ 1) w₂,g0,t0] using
      sum_toggle P r e₂ nd₂ (fun _ => 1)
  have s₃ : (∑ e : Edge G, toggle P r e₃ e) = 0 := by
    simpa [path_mass P r (by decide : (0 : ZMod 3) ≠ 2) w₃,root,t0] using
      sum_toggle P r e₃ nd₃ (fun _ => 1)
  have s₄ : (∑ e : Edge G, toggle P r e₄ e) = 0 := by
    simpa [path_mass P r (by decide : (0 : ZMod 3) ≠ 2) w₄,g0,q0] using
      sum_toggle P r e₄ nd₄ (fun _ => 1)
  have total := congrArg (fun z : Edge G → ℚ => ∑ e, z e) (funext val)
  dsimp only at total
  simp only [F,Finset.sum_add_distrib,s₁,s₂,s₃,s₄,add_zero,mass_eq_card P bin,mass_eq_card P old] at total
  have occMass {j : ZMod 3} (jne : (0 : ZMod 3) ≠ j) {x y : Face G}
      {vs : List (Face G)} {es : List (Edge G)} (walk : RelayWalk P r c 0 j x y vs es)
      (nd : es.Nodup) (x0 : c x = 0) (y0 : c y = 0) (a : Face G) :
      (∑ e : Edge G, (if a ∈ sides e then (1 : ℚ) else 0) * toggle P r es e) =
        (if a = x then 1 else 0)-(if a = y then 1 else 0) := by
    rw [sum_toggle P r es nd,path_face_mass P r jne walk a]
    by_cases ax : a = x
    · subst a; simp [x0,eq_comm]
    by_cases ay : a = y
    · subst a; simp [y0,ax,Ne.symm ax]
    simp [ax,ay,Ne.symm ax,Ne.symm ay]
  refine ⟨f,bin,by exact_mod_cast total,?_,val⟩
  intro x
  have newMass := side_load P f x
  have h (e : Edge G) : (if x ∈ sides e then load P f e else 0) =
      (if x ∈ sides e then (1 : ℚ) else 0) * F e := by
    rw [val]; split <;> simp
  have original (e : Edge G) : (if x ∈ sides e then (1 : ℚ) else 0)*load P (initial P r) e =
      if x ∈ sides e then load P (initial P r) e else 0 := by split <;> simp
  simp_rw [h,F,mul_add,Finset.sum_add_distrib,original,side_load,
    occMass (by decide : (0 : ZMod 3) ≠ 1) w₁ nd₁ root q0 x,
    occMass (by decide : (0 : ZMod 3) ≠ 1) w₂ nd₂ g0 t0 x,
    occMass (by decide : (0 : ZMod 3) ≠ 2) w₃ nd₃ root t0 x,
    occMass (by decide : (0 : ZMod 3) ≠ 2) w₄ nd₄ g0 q0 x] at newMass
  linarith

#print axioms square_half_repair_toggle_walks
end HeZhang.FacialMap.Sphere.Branch222
