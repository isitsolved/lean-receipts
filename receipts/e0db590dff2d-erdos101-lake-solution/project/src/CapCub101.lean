import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

noncomputable section
namespace CapCub101
open Classical Module
set_option maxHeartbeats 1600000

abbrev Pt := Fin 3 → ℝ
abbrev Form := Pt → ℝ
abbrev Space := Submodule ℝ Form

theorem vec2 (x y z : ℝ) : ![x,y,z] (2 : Fin 3) = z := rfl

def line (a : Fin 3 → ℝ) (x : Pt) : ℝ :=
  a 0 * x 0 +
  a 1 * x 1 +
  a 2 * x 2

def lineMap : (Fin 3 → ℝ) →ₗ[ℝ] Form where
  toFun := line
  map_add' := by intros; ext; simp only [line, Pi.add_apply]; ring
  map_smul' := by intros; ext; simp only [line, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]; ring

def L : Space := lineMap.range
instance : FiniteDimensional ℝ L := Module.Finite.range lineMap

theorem lineInj : Function.Injective lineMap := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro a h
  have h0 : line a ![1,0,0] = 0 := congrFun h ![1,0,0]
  have h1 : line a ![1,1,0] = 0 := congrFun h ![1,1,0]
  have h2 : line a ![1,0,1] = 0 := congrFun h ![1,0,1]
  norm_num [line, vec2] at h0 h1 h2
  ext j
  fin_cases j
  · change a 0 = 0; linarith
  · change a 1 = 0; linarith
  · change a 2 = 0; linarith

theorem dimL : finrank ℝ L = 3 := by
  unfold L
  rw [LinearMap.finrank_range_of_inj lineInj, finrank_pi, Fintype.card_fin]

def quad (a : Fin 6 → ℝ) (x : Pt) : ℝ :=
  a 0 * x 0 * x 0 +
  a 1 * x 0 * x 1 +
  a 2 * x 0 * x 2 +
  a 3 * x 1 * x 1 +
  a 4 * x 1 * x 2 +
  a 5 * x 2 * x 2

def quadMap : (Fin 6 → ℝ) →ₗ[ℝ] Form where
  toFun := quad
  map_add' := by intros; ext; simp only [quad, Pi.add_apply]; ring
  map_smul' := by intros; ext; simp only [quad, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]; ring

def Q : Space := quadMap.range
instance : FiniteDimensional ℝ Q := Module.Finite.range quadMap

theorem quadInj : Function.Injective quadMap := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro a h
  have h0 : quad a ![1,0,0] = 0 := congrFun h ![1,0,0]
  have h1 : quad a ![1,1,0] = 0 := congrFun h ![1,1,0]
  have h2 : quad a ![1,0,1] = 0 := congrFun h ![1,0,1]
  have h3 : quad a ![1,2,0] = 0 := congrFun h ![1,2,0]
  have h4 : quad a ![1,1,1] = 0 := congrFun h ![1,1,1]
  have h5 : quad a ![1,0,2] = 0 := congrFun h ![1,0,2]
  norm_num [quad, vec2] at h0 h1 h2 h3 h4 h5
  ext j
  fin_cases j
  · change a 0 = 0; linarith
  · change a 1 = 0; linarith
  · change a 2 = 0; linarith
  · change a 3 = 0; linarith
  · change a 4 = 0; linarith
  · change a 5 = 0; linarith

theorem dimQ : finrank ℝ Q = 6 := by
  unfold Q
  rw [LinearMap.finrank_range_of_inj quadInj, finrank_pi, Fintype.card_fin]

def cube (a : Fin 10 → ℝ) (x : Pt) : ℝ :=
  a 0 * x 0 * x 0 * x 0 +
  a 1 * x 0 * x 0 * x 1 +
  a 2 * x 0 * x 0 * x 2 +
  a 3 * x 0 * x 1 * x 1 +
  a 4 * x 0 * x 1 * x 2 +
  a 5 * x 0 * x 2 * x 2 +
  a 6 * x 1 * x 1 * x 1 +
  a 7 * x 1 * x 1 * x 2 +
  a 8 * x 1 * x 2 * x 2 +
  a 9 * x 2 * x 2 * x 2

def cubeMap : (Fin 10 → ℝ) →ₗ[ℝ] Form where
  toFun := cube
  map_add' := by intros; ext; simp only [cube, Pi.add_apply]; ring
  map_smul' := by intros; ext; simp only [cube, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]; ring

def C : Space := cubeMap.range
instance : FiniteDimensional ℝ C := Module.Finite.range cubeMap

theorem cubeInj : Function.Injective cubeMap := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro a h
  have h0 : cube a ![1,0,0] = 0 := congrFun h ![1,0,0]
  have h1 : cube a ![1,1,0] = 0 := congrFun h ![1,1,0]
  have h2 : cube a ![1,0,1] = 0 := congrFun h ![1,0,1]
  have h3 : cube a ![1,2,0] = 0 := congrFun h ![1,2,0]
  have h4 : cube a ![1,1,1] = 0 := congrFun h ![1,1,1]
  have h5 : cube a ![1,0,2] = 0 := congrFun h ![1,0,2]
  have h6 : cube a ![1,3,0] = 0 := congrFun h ![1,3,0]
  have h7 : cube a ![1,2,1] = 0 := congrFun h ![1,2,1]
  have h8 : cube a ![1,1,2] = 0 := congrFun h ![1,1,2]
  have h9 : cube a ![1,0,3] = 0 := congrFun h ![1,0,3]
  norm_num [cube, vec2] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  ext j
  fin_cases j
  · change a 0 = 0; linarith
  · change a 1 = 0; linarith
  · change a 2 = 0; linarith
  · change a 3 = 0; linarith
  · change a 4 = 0; linarith
  · change a 5 = 0; linarith
  · change a 6 = 0; linarith
  · change a 7 = 0; linarith
  · change a 8 = 0; linarith
  · change a 9 = 0; linarith

theorem dimC : finrank ℝ C = 10 := by
  unfold C
  rw [LinearMap.finrank_range_of_inj cubeInj, finrank_pi, Fintype.card_fin]

theorem mulL {p l : Form} (hp : p ∈ L) (hl : l ∈ L) : p * l ∈ Q := by
  obtain ⟨a,rfl⟩ := hp
  obtain ⟨b,rfl⟩ := hl
  refine ⟨![a 0 * b 0,
    a 0 * b 1 + a 1 * b 0,
    a 0 * b 2 + a 2 * b 0,
    a 1 * b 1,
    a 1 * b 2 + a 2 * b 1,
    a 2 * b 2],?_⟩
  funext x
  change (a 0 * b 0) * x 0 * x 0 +
    (a 0 * b 1 + a 1 * b 0) * x 0 * x 1 +
    (a 0 * b 2 + a 2 * b 0) * x 0 * x 2 +
    (a 1 * b 1) * x 1 * x 1 +
    (a 1 * b 2 + a 2 * b 1) * x 1 * x 2 +
    (a 2 * b 2) * x 2 * x 2 = line a x * line b x
  unfold line
  ring

theorem mulQ {p l : Form} (hp : p ∈ Q) (hl : l ∈ L) : p * l ∈ C := by
  obtain ⟨a,rfl⟩ := hp
  obtain ⟨b,rfl⟩ := hl
  refine ⟨![a 0 * b 0,
    a 0 * b 1 + a 1 * b 0,
    a 0 * b 2 + a 2 * b 0,
    a 1 * b 1 + a 3 * b 0,
    a 1 * b 2 + a 2 * b 1 + a 4 * b 0,
    a 2 * b 2 + a 5 * b 0,
    a 3 * b 1,
    a 3 * b 2 + a 4 * b 1,
    a 4 * b 2 + a 5 * b 1,
    a 5 * b 2],?_⟩
  funext x
  change (a 0 * b 0) * x 0 * x 0 * x 0 +
    (a 0 * b 1 + a 1 * b 0) * x 0 * x 0 * x 1 +
    (a 0 * b 2 + a 2 * b 0) * x 0 * x 0 * x 2 +
    (a 1 * b 1 + a 3 * b 0) * x 0 * x 1 * x 1 +
    (a 1 * b 2 + a 2 * b 1 + a 4 * b 0) * x 0 * x 1 * x 2 +
    (a 2 * b 2 + a 5 * b 0) * x 0 * x 2 * x 2 +
    (a 3 * b 1) * x 1 * x 1 * x 1 +
    (a 3 * b 2 + a 4 * b 1) * x 1 * x 1 * x 2 +
    (a 4 * b 2 + a 5 * b 1) * x 1 * x 2 * x 2 +
    (a 5 * b 2) * x 2 * x 2 * x 2 = quad a x * line b x
  unfold quad line
  ring


theorem addL {l : Form} (hl : l ∈ L) (x y : Pt) : l (x+y) = l x + l y := by
  obtain ⟨a, rfl⟩ := hl
  change line a (x+y) = line a x + line a y
  simp only [line, Pi.add_apply]
  ring

theorem subL {l : Form} (hl : l ∈ L) (x y : Pt) : l (x-y) = l x - l y := by
  obtain ⟨a, rfl⟩ := hl
  change line a (x-y) = line a x - line a y
  simp only [line, Pi.sub_apply]
  ring

theorem paraQ {q : Form} (hq : q ∈ Q) (x y : Pt) :
    q (x+y) + q (x-y) = 2*q x + 2*q y := by
  obtain ⟨a, rfl⟩ := hq
  change quad a (x+y) + quad a (x-y) = 2*quad a x + 2*quad a y
  simp only [quad, Pi.add_apply, Pi.sub_apply]
  ring

theorem nzPoint {P : Form} (hn : P ≠ 0) : ∃ x, P x ≠ 0 := by
  by_contra! h
  exact hn (funext h)

theorem noZeroQ {q l : Form} (hq : q ∈ Q) (hl : l ∈ L) (hn : q ≠ 0) (hn' : l ≠ 0) :
    q*l ≠ 0 := by
  intro hz
  obtain ⟨x,hx⟩ := nzPoint hn
  obtain ⟨y,hy⟩ := nzPoint hn'
  have h (z) : q z = 0 ∨ l z = 0 := mul_eq_zero.mp (congrFun hz z)
  have he := (h x).resolve_left hx
  have h₁ := (h (x+y)).resolve_right (by rw [addL hl, he, zero_add]; exact hy)
  have h₂ := (h (x-y)).resolve_right (by rw [subL hl, he, zero_sub]; exact neg_ne_zero.mpr hy)
  exact hx (by linarith [paraQ hq x y, (h y).resolve_right hy])

theorem noZeroL {p l : Form} (hp : p ∈ L) (hl : l ∈ L) (hn : p ≠ 0) (hn' : l ≠ 0) :
    p*l ≠ 0 := by
  intro hz
  obtain ⟨x,hx⟩ := nzPoint hn
  obtain ⟨y,hy⟩ := nzPoint hn'
  have h (z) : p z = 0 ∨ l z = 0 := mul_eq_zero.mp (congrFun hz z)
  have he := (h x).resolve_left hx
  have h' := (h y).resolve_right hy
  have h₁ := (h (x+y)).resolve_right (by rw [addL hl, he, zero_add]; exact hy)
  rw [addL hp, h', add_zero] at h₁
  exact hx h₁

end CapCub101

