import Solution.Jacobi

/-!
# The congruences, from three classical q-series identities

Everything here is proved from the generating function (`Solution.GenFun`) and the three
classical identities `gauss_phi`, `gauss_psi`, `gauss_cube`, proved in `Solution.Jacobi`.
-/

open PowerSeries
open scoped PowerSeries.WithPiTopology

namespace Solution

noncomputable section

/-! ## Small facts -/

theorem two_eq_C : (2 : ℤ⟦X⟧) = C 2 := by simp
theorem four_eq_C : (4 : ℤ⟦X⟧) = C 4 := by simp
theorem eight_eq_C : (8 : ℤ⟦X⟧) = C 8 := by simp

theorem dv2 (T : ℤ⟦X⟧) : DivBy 2 (2 * T) := by rw [two_eq_C]; exact DivBy.C_mul_self _ _
theorem dv4 (T : ℤ⟦X⟧) : DivBy 4 (4 * T) := by rw [four_eq_C]; exact DivBy.C_mul_self _ _
theorem dv8 (T : ℤ⟦X⟧) : DivBy 8 (8 * T) := by rw [eight_eq_C]; exact DivBy.C_mul_self _ _

theorem DivBy.Cmul' {m : ℤ} {S : ℤ⟦X⟧} (c k : ℤ) (hk : k = c * m) (h : DivBy m S) :
    DivBy k (C c * S) := by subst hk; exact h.C_mul c

theorem DivBy.two_mul' {S : ℤ⟦X⟧} (h : DivBy 2 S) : DivBy 4 (2 * S) := by
  rw [two_eq_C]; exact h.Cmul' 2 4 (by norm_num)

theorem DivBy.four_mul' {S : ℤ⟦X⟧} (h : DivBy 2 S) : DivBy 8 (4 * S) := by
  rw [four_eq_C]; exact h.Cmul' 4 8 (by norm_num)

theorem DivBy.of_four_mul {S : ℤ⟦X⟧} (h : DivBy 8 (4 * S)) : DivBy 2 S := by
  intro n
  have h1 := h n
  rw [four_eq_C, coeff_C_mul] at h1
  exact Int.dvd_of_mul_dvd_mul_left (a := 4) (by norm_num)
    (by rw [show (4 : ℤ) * 2 = 8 by norm_num]; exact h1)

theorem constantCoeff_ser {e : ℕ → ℕ} (he : ∀ j, 0 < e j) (g : ℕ → ℤ) :
    constantCoeff (ser e g) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  exact coeff_ser_of_ne g fun j h => by have := he j; omega

theorem constantCoeff_V : constantCoeff V = 0 :=
  constantCoeff_ser (fun j => by unfold sqe; positivity) _

theorem constantCoeff_F : constantCoeff F = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  have h := coeff_pentagonalSeries_pentagonal ℤ 0
  rw [show pentagonal 0 = 0 by simp [pentagonal]] at h
  simpa using h

theorem constantCoeff_e2 (S : ℤ⟦X⟧) : constantCoeff (e2 S) = constantCoeff S := by
  rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply,
    show (0 : ℕ) = 2 * 0 from rfl, coeff_e2_two_mul]

theorem e2F_ne_zero : e2 F ≠ 0 := by
  intro h
  have := congrArg constantCoeff h
  rw [constantCoeff_e2, constantCoeff_F] at this
  simp at this

/-! ## Dissection facts -/

theorem ev_V : ev V = e2 V := by
  conv_lhs => rw [V_dissect]
  simp
theorem od_V : od V = e2 (e2 psi) := by
  conv_lhs => rw [V_dissect]
  simp

theorem e2_phi : e2 phi = 1 + 2 * e2 V := by
  rw [phi]; simp only [map_add, map_one, map_mul, map_ofNat]

theorem ev_phi : ev phi = e2 phi := by
  rw [e2_phi, phi, two_eq_C, ev_add, ev_one, ev_C_mul, ev_V]
theorem od_phi : od phi = 2 * e2 (e2 psi) := by
  rw [phi, two_eq_C, od_add, od_one, od_C_mul, od_V, zero_add]

/-- `e2 VM = e2 V - 2 e2(X ψ(q⁸))`. -/
theorem e2_VM : e2 VM = e2 V - 2 * e2 (X * e2 (e2 (e2 psi))) := by
  have hVV : VM = V - 2 * (X * e2 (e2 (e2 psi))) := by
    linear_combination VM_dissect - V_dissect
  rw [hVV]; simp only [map_sub, map_mul, map_ofNat]

/-- `Zq(q²) = φ(q) φ(-q)` where `Zq = φ(q²)² - 4qψ(q⁴)²`. -/
def Zq : ℤ⟦X⟧ := e2 phi ^ 2 - 4 * X * e2 (e2 psi) ^ 2

theorem phi_mul_phiM : phi * phiM = e2 Zq := by
  have hz : e2 Zq = (1 + 2 * e2 (e2 V)) ^ 2 - 4 * (X * e2 (e2 (e2 psi))) ^ 2 := by
    rw [Zq, e2_phi]
    simp only [map_sub, map_pow, map_mul, map_add, map_one, map_ofNat, expand_X]
    ring
  rw [hz, phi, phiM]
  linear_combination 2 * (1 + 2 * V) * VM_dissect +
    2 * (1 + 2 * (e2 (e2 V) - X * e2 (e2 (e2 psi)))) * V_dissect

theorem constantCoeff_Zq : constantCoeff Zq = 1 := by
  have h : constantCoeff (e2 V) = 0 := by rw [constantCoeff_e2, constantCoeff_V]
  rw [Zq, e2_phi]
  simp [h]

theorem divBy_Zq_sub_one : DivBy 4 (Zq - 1) := by
  have : Zq - 1 = 4 * (e2 V + e2 V ^ 2 - X * e2 (e2 psi) ^ 2) := by
    rw [Zq, e2_phi]; ring
  rw [this]; exact dv4 _

theorem divBy_e2phi_sq_sub_one : DivBy 4 (e2 phi ^ 2 - 1) := by
  have : e2 phi ^ 2 - 1 = 4 * (e2 V + e2 V ^ 2) := by rw [e2_phi]; ring
  rw [this]; exact dv4 _

theorem two_ne_zero' : (2 : ℤ⟦X⟧) ≠ 0 := by
  intro h; have := congrArg constantCoeff h; rw [map_ofNat, map_zero] at this; norm_num at this

theorem four_ne_zero' : (4 : ℤ⟦X⟧) ≠ 0 := by
  intro h; have := congrArg constantCoeff h; rw [map_ofNat, map_zero] at this; norm_num at this

/-- `u = (1 + φ(-q)²)/2`. -/
def u : ℤ⟦X⟧ := 1 + 2 * VM + 2 * VM ^ 2

/-- `D = A / (Zq · F)`. -/
def D : ℤ⟦X⟧ := aser * invOfUnit (Zq * F) 1

theorem D_mul : D * (Zq * F) = aser := by
  rw [D, mul_assoc, mul_comm (invOfUnit _ _), mul_invOfUnit _ _ (by
    simp [constantCoeff_Zq, constantCoeff_F]), mul_one]

/-! ## Consequences of the three classical identities -/

section Cl


theorem psi_phiM_sq : F ^ 3 = psi * phiM ^ 2 := by
  apply mul_left_cancel₀ F_ne_zero
  calc F * F ^ 3 = (F ^ 2) ^ 2 := by ring
    _ = (phiM * e2 F) ^ 2 := by rw [gauss_phi]
    _ = phiM ^ 2 * e2 F ^ 2 := by ring
    _ = phiM ^ 2 * (psi * F) := by rw [gauss_psi]
    _ = F * (psi * phiM ^ 2) := by ring

theorem aser_eq : aser = psi * u := by
  apply mul_left_cancel₀ two_ne_zero'
  rw [two_aser, ← gauss_cube, psi_phiM_sq, phiM, u]
  ring

theorem hser_eq : psi * (1 + VM + VM ^ 2) = hser := by
  apply mul_left_cancel₀ four_ne_zero'
  rw [four_hser, ← gauss_cube, psi_phiM_sq, phiM]
  ring

/-! ## The series `D`, with `G = φ(q) · D(q²)` -/

theorem G_eq : Gser = phi * e2 D := by
  apply mul_right_cancel₀ (pow_ne_zero 2 F_ne_zero)
  rw [genfun_sigma, ← gauss_phi]
  calc e2 aser = e2 (D * (Zq * F)) := by rw [D_mul]
    _ = phi * phiM * e2 D * e2 F := by
        rw [map_mul, map_mul, ← phi_mul_phiM]; ring
    _ = phi * e2 D * (phiM * e2 F) := by ring

theorem D_Zq_phiM : D * Zq * phiM = e2 F * u := by
  apply mul_right_cancel₀ e2F_ne_zero
  have hA := D_mul
  rw [aser_eq] at hA
  calc D * Zq * phiM * e2 F = D * Zq * F ^ 2 := by rw [← gauss_phi]; ring
    _ = (D * (Zq * F)) * F := by ring
    _ = psi * F * u := by rw [hA]; ring
    _ = e2 F * u * e2 F := by rw [gauss_psi]; ring

/-! ### Modulo 4 -/

theorem D_mod4 : DivBy 4 (D - e2 F * e2 phi) := by
  have hT : DivBy 4 (D * phiM - e2 F * u) := by
    have : D * phiM - e2 F * u = D * phiM * -(Zq - 1) := by
      rw [← D_Zq_phiM]; ring
    rw [this]
    exact (divBy_Zq_sub_one.neg).mul_left _
  have hz : DivBy 4 (e2 Zq - 1) := by
    have := divBy_Zq_sub_one.e2'; rwa [map_sub, map_one] at this
  have hS : DivBy 4 (D - e2 F * u * phi) := by
    have : D - e2 F * u * phi = phi * (D * phiM - e2 F * u) - D * (e2 Zq - 1) := by
      rw [← phi_mul_phiM]; ring
    rw [this]
    exact (hT.mul_left _).sub (hz.mul_left D)
  have hU : DivBy 4 (u * phi - e2 phi) := by
    have key : u * phi - e2 phi = 4 * (VM * V + VM ^ 2 * V + e2 (e2 V) -
        e2 (X * e2 (e2 (e2 psi)))) + 2 * (VM ^ 2 - e2 VM) := by
      rw [e2_phi, u, phi]
      linear_combination 2 * V_dissect + 2 * VM_dissect + 2 * e2_VM
    rw [key]
    exact (dv4 _).add (frob VM).two_mul'
  have : D - e2 F * e2 phi = (D - e2 F * u * phi) + e2 F * (u * phi - e2 phi) := by ring
  rw [this]
  exact hS.add (hU.mul_left _)

theorem ev_Gser : ev Gser = D * e2 phi := by
  rw [G_eq, mul_comm, ev_e2_mul, ev_phi]

theorem od_Gser : od Gser = D * (2 * e2 (e2 psi)) := by
  rw [G_eq, mul_comm, od_e2_mul, od_phi]

theorem evG_mod4 : DivBy 4 (ev Gser - e2 F) := by
  have : ev Gser - e2 F = e2 phi * (D - e2 F * e2 phi) + e2 F * (e2 phi ^ 2 - 1) := by
    rw [ev_Gser]; ring
  rw [this]
  exact (D_mod4.mul_left _).add (divBy_e2phi_sq_sub_one.mul_left _)

end Cl

/-! ### Modulo 8 -/

/-- `Zq ≡ φ(-q)² (mod 8)`. -/
theorem Zq_mod8 : DivBy 8 (phiM ^ 2 - Zq) := by
  have hB : phiM ^ 2 - Zq = 4 * ((VM ^ 2 - e2 VM) - (e2 V ^ 2 - e2 (e2 V)) +
      X * (e2 (e2 psi) ^ 2 - e2 (e2 (e2 psi))) - 2 * e2 (X * e2 (e2 (e2 psi)))) := by
    rw [phiM, Zq, e2_phi]
    linear_combination 4 * VM_dissect + 4 * e2_VM
  rw [hB]
  apply DivBy.four_mul'
  exact (((frob VM).sub (frob (e2 V))).add ((frob _).mul_left X)).sub (dv2 _)

/-- The polynomial `Wo(w, s)`: the odd part of `u φ³` is `ψ(q⁴) · Wo(V(q²), qψ(q⁴)²)`. -/
def Wo (x s : ℤ⟦X⟧) : ℤ⟦X⟧ :=
  4 - 4 * s + 16 * s ^ 2 + 20 * x - 32 * x * s + 36 * x ^ 2 - 32 * x ^ 2 * s + 32 * x ^ 3 +
    16 * x ^ 4

/-- The polynomial `Qo` with `Wo = 4 (1 + x + x² + s) + 8 Qo`. -/
def Qo (x s : ℤ⟦X⟧) : ℤ⟦X⟧ :=
  -s + 2 * s ^ 2 + 2 * x - 4 * x * s + 4 * x ^ 2 - 4 * x ^ 2 * s + 4 * x ^ 3 + 2 * x ^ 4

theorem Wo_eq (x s : ℤ⟦X⟧) : Wo x s = 4 * (1 + x + x ^ 2 + s) + 8 * Qo x s := by
  simp only [Wo, Qo]; ring

/-- The polynomial `We(w, s)`: the even part of `u φ³` is `We(V(q²), qψ(q⁴)²)`. -/
def We (x s : ℤ⟦X⟧) : ℤ⟦X⟧ :=
  1 + 2 * s + 8 * s ^ 2 + 8 * x - 12 * x * s + 16 * x * s ^ 2 + 26 * x ^ 2 - 48 * x ^ 2 * s +
    44 * x ^ 3 - 32 * x ^ 3 * s + 40 * x ^ 4 + 16 * x ^ 5

theorem uphi3_poly (w P : ℤ⟦X⟧) :
    (1 + 2 * (w - X * P) + 2 * (w - X * P) ^ 2) * (1 + 2 * (w + X * P)) ^ 3 =
      We w (X ^ 2 * P ^ 2) + X * (P * Wo w (X ^ 2 * P ^ 2)) := by
  simp only [We, Wo]; ring

theorem od_u_phi3 : od (u * phi ^ 3) =
    e2 (e2 psi) * Wo (e2 V) (X * e2 (e2 psi) ^ 2) := by
  have hE : e2 (We (e2 V) (X * e2 (e2 psi) ^ 2)) =
      We (e2 (e2 V)) (X ^ 2 * e2 (e2 (e2 psi)) ^ 2) := by
    simp only [We, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, expand_X]
  have hO : e2 (e2 (e2 psi) * Wo (e2 V) (X * e2 (e2 psi) ^ 2)) =
      e2 (e2 (e2 psi)) * Wo (e2 (e2 V)) (X ^ 2 * e2 (e2 (e2 psi)) ^ 2) := by
    simp only [Wo, map_add, map_sub, map_mul, map_pow, map_ofNat, expand_X]
  have hW : u * phi ^ 3 = e2 (We (e2 V) (X * e2 (e2 psi) ^ 2)) +
      X * e2 (e2 (e2 psi) * Wo (e2 V) (X * e2 (e2 psi) ^ 2)) := by
    rw [hE, hO]
    have k := uphi3_poly (e2 (e2 V)) (e2 (e2 (e2 psi)))
    rw [← V_dissect, ← VM_dissect] at k
    rw [u, phi, k]
  rw [hW, od_decomp]

section Cl3


theorem od_D_mod8 : DivBy 8 (Zq ^ 3 * od D - 4 * (F * e2 (e2 psi) *
    (1 + e2 V + e2 V ^ 2 + X * e2 (e2 psi) ^ 2))) := by
  have hT : DivBy 8 (D * phiM ^ 3 - e2 F * u) := by
    have : D * phiM ^ 3 - e2 F * u = D * phiM * (phiM ^ 2 - Zq) := by
      rw [← D_Zq_phiM]; ring
    rw [this]; exact Zq_mod8.mul_left _
  have hT2 : DivBy 8 (e2 (Zq ^ 3) * D - e2 F * (u * phi ^ 3)) := by
    have : e2 (Zq ^ 3) * D - e2 F * (u * phi ^ 3) = phi ^ 3 * (D * phiM ^ 3 - e2 F * u) := by
      rw [map_pow, ← phi_mul_phiM]; ring
    rw [this]; exact hT.mul_left _
  have hod := hT2.od'
  rw [od_sub, od_e2_mul, od_e2_mul, od_u_phi3] at hod
  have hQ : Zq ^ 3 * od D - 4 * (F * e2 (e2 psi) *
      (1 + e2 V + e2 V ^ 2 + X * e2 (e2 psi) ^ 2)) =
      (Zq ^ 3 * od D - F * (e2 (e2 psi) * Wo (e2 V) (X * e2 (e2 psi) ^ 2))) +
      8 * (F * e2 (e2 psi) * Qo (e2 V) (X * e2 (e2 psi) ^ 2)) := by
    rw [Wo_eq]; ring
  rw [hQ]
  exact hod.add (dv8 _)

theorem od_D_mod4 : DivBy 4 (od D) := by
  have h := od_D_mod8.of_dvd (show (4:ℤ) ∣ 8 by norm_num)
  have h' : DivBy 4 (Zq ^ 3 * od D) := by
    have := h.add (dv4 (F * e2 (e2 psi) * (1 + e2 V + e2 V ^ 2 + X * e2 (e2 psi) ^ 2)))
    rwa [sub_add_cancel] at this
  exact DivBy.of_mul_unit (by simp [constantCoeff_Zq]) h'

/-- The mod-2 core: the odd part of `F · (1 + V + V(q²))` has even coefficients. -/
theorem od_FR : DivBy 2 (od (F * (1 + V + e2 V))) := by
  have hA : DivBy 2 (e2 F ^ 2 * (F * (1 + VM + VM ^ 2)) - e2 F * hser) := by
    have : e2 F ^ 2 * (F * (1 + VM + VM ^ 2)) - e2 F * hser =
        (F ^ 2 - e2 F) * hser := by
      rw [← gauss_psi, ← hser_eq]; ring
    rw [this]; exact (frob F).mul_right _
  have hB := hA.od'
  rw [od_sub, ← map_pow, od_e2_mul, od_e2_mul] at hB
  have hC : DivBy 2 (F ^ 2 * od (F * (1 + VM + VM ^ 2))) := by
    have := hB.add (divBy_od_hser.mul_left F)
    rwa [sub_add_cancel] at this
  have hD : DivBy 2 (od (F * (1 + VM + VM ^ 2))) :=
    DivBy.of_mul_unit (by simp [constantCoeff_F]) hC
  have hR : DivBy 2 (1 + V + e2 V - (1 + VM + VM ^ 2)) := by
    have : 1 + V + e2 V - (1 + VM + VM ^ 2) = 2 * (X * e2 (e2 (e2 psi))) +
        2 * e2 (X * e2 (e2 (e2 psi))) - (VM ^ 2 - e2 VM) := by
      linear_combination V_dissect - VM_dissect - e2_VM
    rw [this]
    exact ((dv2 _).add (dv2 _)).sub (frob VM)
  have : od (F * (1 + V + e2 V)) = od (F * (1 + VM + VM ^ 2)) +
      od (F * (1 + V + e2 V - (1 + VM + VM ^ 2))) := by
    rw [← od_add]; congr 1; ring
  rw [this]
  exact hD.add ((hR.mul_left F).od')

theorem od_od_D_mod8 : DivBy 8 (od (od D)) := by
  obtain ⟨Y, hY⟩ := od_D_mod4.exists_eq
  have h8 := od_D_mod8
  rw [hY] at h8
  have h2' : DivBy 2 (Zq ^ 3 * Y - F * e2 (e2 psi) *
      (1 + e2 V + e2 V ^ 2 + X * e2 (e2 psi) ^ 2)) := by
    apply DivBy.of_four_mul
    have : (4 : ℤ⟦X⟧) * (Zq ^ 3 * Y - F * e2 (e2 psi) *
        (1 + e2 V + e2 V ^ 2 + X * e2 (e2 psi) ^ 2)) =
        Zq ^ 3 * (C 4 * Y) - 4 * (F * e2 (e2 psi) *
          (1 + e2 V + e2 V ^ 2 + X * e2 (e2 psi) ^ 2)) := by
      rw [four_eq_C]; ring
    rw [this]; exact h8
  have hZ : DivBy 2 (Zq ^ 3 - 1) := by
    have : Zq ^ 3 - 1 = (Zq - 1) * (Zq ^ 2 + Zq + 1) := by ring
    rw [this]
    exact (divBy_Zq_sub_one.of_dvd (by norm_num)).mul_right _
  have h3' : DivBy 2 (Y - F * e2 (e2 psi) * (1 + e2 V + e2 V ^ 2 + X * e2 (e2 psi) ^ 2)) := by
    have : Y - F * e2 (e2 psi) * (1 + e2 V + e2 V ^ 2 + X * e2 (e2 psi) ^ 2) =
        (Zq ^ 3 * Y - F * e2 (e2 psi) * (1 + e2 V + e2 V ^ 2 + X * e2 (e2 psi) ^ 2)) -
          (Zq ^ 3 - 1) * Y := by ring
    rw [this]; exact h2'.sub (hZ.mul_right _)
  have hK : od (F * e2 (e2 psi) * (1 + e2 V + e2 V ^ 2 + X * e2 (e2 psi) ^ 2)) =
      e2 psi * ((1 + V + V ^ 2) * od F + e2 psi ^ 2 * ev F) := by
    have hK' : F * e2 (e2 psi) * (1 + e2 V + e2 V ^ 2 + X * e2 (e2 psi) ^ 2) =
        e2 (e2 psi) * (e2 (1 + V + V ^ 2) * F + X * (e2 (e2 psi ^ 2) * F)) := by
      simp only [map_add, map_one, map_pow]; ring
    rw [hK', od_e2_mul, od_add, od_e2_mul, od_X_mul, ev_e2_mul]
  have hFR : od (F * (1 + V + e2 V)) = (1 + e2 V + V) * od F + e2 (e2 psi) * ev F := by
    rw [od_mul]
    simp only [od_add, ev_add, od_one, ev_one, ev_e2, od_e2, ev_V, od_V]
    ring
  have hcmp : DivBy 2 (((1 + V + V ^ 2) * od F + e2 psi ^ 2 * ev F) -
      od (F * (1 + V + e2 V))) := by
    rw [hFR]
    have : ((1 + V + V ^ 2) * od F + e2 psi ^ 2 * ev F) -
        ((1 + e2 V + V) * od F + e2 (e2 psi) * ev F) =
        (V ^ 2 - e2 V) * od F + (e2 psi ^ 2 - e2 (e2 psi)) * ev F := by ring
    rw [this]
    exact ((frob V).mul_right _).add ((frob _).mul_right _)
  have hodd : DivBy 2 (od (F * e2 (e2 psi) * (1 + e2 V + e2 V ^ 2 + X * e2 (e2 psi) ^ 2))) := by
    rw [hK]
    have := hcmp.add od_FR
    rw [sub_add_cancel] at this
    exact this.mul_left _
  have hY2 : DivBy 2 (od Y) := by
    have := h3'.od'
    rw [od_sub] at this
    have := this.add hodd
    rwa [sub_add_cancel] at this
  rw [hY, od_C_mul]
  exact hY2.Cmul' 4 8 (by norm_num)

end Cl3

/-! ## Coefficient extraction -/

theorem coeff_ev_ev (S : ℤ⟦X⟧) (n : ℕ) : coeff n (ev (ev S)) = coeff (4 * n) S := by
  simp only [coeff_ev]; ring_nf
theorem coeff_od_ev (S : ℤ⟦X⟧) (n : ℕ) : coeff n (od (ev S)) = coeff (4 * n + 2) S := by
  simp only [coeff_ev, coeff_od]; ring_nf
theorem coeff_od_od_ev (S : ℤ⟦X⟧) (n : ℕ) :
    coeff n (od (od (ev S))) = coeff (8 * n + 6) S := by
  simp only [coeff_ev, coeff_od]; ring_nf
theorem coeff_od_od_od (S : ℤ⟦X⟧) (n : ℕ) :
    coeff n (od (od (od S))) = coeff (8 * n + 7) S := by
  simp only [coeff_od]; ring_nf

theorem coeff_Gser (n : ℕ) : coeff n Gser = (sigmaMexTwoOdd n : ℤ) := by
  simp [Gser]

/-! ## Pentagonal numbers modulo 5 and 7 -/

theorem pent_mod7 (k : ℤ) : pentagonal k % 7 ≠ 3 ∧ pentagonal k % 7 ≠ 4 ∧
    pentagonal k % 7 ≠ 6 := by
  have h := two_mul_natCast_pentagonal k
  have hz : ((2 * (pentagonal k : ℤ) : ℤ) : ZMod 7) = ((k * (3 * k - 1) : ℤ) : ZMod 7) := by
    rw [h]
  push_cast at hz
  have key : ∀ x y : ZMod 7, 2 * y = x * (3 * x - 1) → y ≠ 3 ∧ y ≠ 4 ∧ y ≠ 6 := by decide
  obtain ⟨a, b, c⟩ := key _ _ hz
  refine ⟨fun h3 => a ?_, fun h4 => b ?_, fun h6 => c ?_⟩
  · rw [← ZMod.natCast_mod, h3]; rfl
  · rw [← ZMod.natCast_mod, h4]; rfl
  · rw [← ZMod.natCast_mod, h6]; rfl

theorem pent_mod5 (k : ℤ) : pentagonal k % 5 ≠ 3 ∧ pentagonal k % 5 ≠ 4 := by
  have h := two_mul_natCast_pentagonal k
  have hz : ((2 * (pentagonal k : ℤ) : ℤ) : ZMod 5) = ((k * (3 * k - 1) : ℤ) : ZMod 5) := by
    rw [h]
  push_cast at hz
  have key : ∀ x y : ZMod 5, 2 * y = x * (3 * x - 1) → y ≠ 3 ∧ y ≠ 4 := by decide
  obtain ⟨a, b⟩ := key _ _ hz
  refine ⟨fun h3 => a ?_, fun h4 => b ?_⟩
  · rw [← ZMod.natCast_mod, h3]; rfl
  · rw [← ZMod.natCast_mod, h4]; rfl

theorem coeff_F_eq_zero (m : ℕ) (hm : m % 7 = 3 ∨ m % 7 = 4 ∨ m % 7 = 6 ∨ m % 5 = 3 ∨
    m % 5 = 4) : coeff m F = 0 := by
  apply coeff_pentagonalSeries_eq_zero
  rintro ⟨k, rfl⟩
  have h7 := pent_mod7 k
  have h5 := pent_mod5 k
  omega

end

end Solution
