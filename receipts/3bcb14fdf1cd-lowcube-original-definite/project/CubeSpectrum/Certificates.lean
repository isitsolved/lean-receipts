import CubeSpectrum.Walsh
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace CubeSpectrum
noncomputable section

def denom (u : ℝ) : ℕ → ℝ
  | 0 => 28 * (1-u)^2
  | 1 => 21 * (1-u)^2 + 7 * ((1-u)*(1+u))
  | 2 => 15 * (1-u)^2 + 12 * ((1-u)*(1+u)) + 1 * (1+u)^2
  | 3 => 10 * (1-u)^2 + 15 * ((1-u)*(1+u)) + 3 * (1+u)^2
  | 4 => 6 * (1-u)^2 + 16 * ((1-u)*(1+u)) + 6 * (1+u)^2
  | 5 => 3 * (1-u)^2 + 15 * ((1-u)*(1+u)) + 10 * (1+u)^2
  | 6 => 1 * (1-u)^2 + 12 * ((1-u)*(1+u)) + 15 * (1+u)^2
  | 7 => 7 * ((1-u)*(1+u)) + 21 * (1+u)^2
  | _ => 28 * (1+u)^2

def kernel (u : ℝ) (j : ℕ) := 1 / denom u j
def cubic (z : ℝ) := 4*z^3-190*z^2+791*z-245
def common (u : ℝ) := denom u 0 * denom u 1 * denom u 2 * denom u 3 * denom u 4 * denom u 5 * denom u 6 * denom u 7 * denom u 8

lemma denom_pos {u : ℝ} (lo : 0 < u) (hi : u < 1) (j : ℕ) : 0 < denom u j := by
  have : 0 < 1-u := sub_pos.mpr hi
  rcases j with _|_|_|_|_|_|_|_|j <;> simp only [denom] <;> positivity

lemma common_pos {u : ℝ} (lo : 0 < u) (hi : u < 1) : 0 < common u := by
  have h := denom_pos lo hi
  unfold common
  exact (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (h 0) (h 1)) (h 2)) (h 3)) (h 4)) (h 5)) (h 6)) (h 7)) (h 8))

private lemma layer0 (f : ℕ → ℝ) : layer 8 0 f 0 = (1) * f 0 + (8) * f 1 + (28) * f 2 + (56) * f 3 + (70) * f 4 + (56) * f 5 + (28) * f 6 + (8) * f 7 + (1) * f 8 := by
  simp [layer, Function.iterate_succ_apply', plus, minus, Nat.reduceAdd] <;> ring

lemma cleared0 {u : ℝ} (lo : 0 < u) (hi : u < 1) :
    common u * layer 8 0 (kernel u) 0 = u^0 * (1-u^2) * (96717311574016 * (u^2)^0 * (1-u^2)^7 + 386869246296064 * (u^2)^1 * (1-u^2)^6 + 616572861284352 * (u^2)^2 * (1-u^2)^5 + 494019620634624 * (u^2)^3 * (1-u^2)^4 + 205254349848576 * (u^2)^4 * (1-u^2)^3 + 40716836536320 * (u^2)^5 * (1-u^2)^2 + 3245552271360 * (u^2)^6 * (1-u^2)^1 + 182078668800 * (u^2)^7 * (1-u^2)^0) := by
  rw [layer0]
  unfold common kernel
  field_simp [fun j => (denom_pos lo hi j).ne']
  simp only [denom, cubic]
  ring

lemma positive0 {u : ℝ} (lo : 0 < u) (hi : u < 1) : 0 < layer 8 0 (kernel u) 0 := by
  apply pos_of_mul_pos_right _ (common_pos lo hi).le
  rw [cleared0 lo hi]
  have : 0 < 1-u^2 := by nlinarith [mul_pos lo (sub_pos.mpr hi)]
  positivity

private lemma layer1 (f : ℕ → ℝ) : layer 7 1 f 0 = (1) * f 0 + (6) * f 1 + (14) * f 2 + (14) * f 3 + (-14) * f 5 + (-14) * f 6 + (-6) * f 7 + (-1) * f 8 := by
  simp [layer, Function.iterate_succ_apply', plus, minus, Nat.reduceAdd] <;> ring

lemma cleared1 {u : ℝ} (lo : 0 < u) (hi : u < 1) :
    common u * layer 7 1 (kernel u) 0 = u^1 * (1-u^2) * (24179327893504 * (u^2)^0 * (1-u^2)^6 + 81605231640576 * (u^2)^1 * (1-u^2)^5 + 106216333246464 * (u^2)^2 * (1-u^2)^4 + 66400904134656 * (u^2)^3 * (1-u^2)^3 + 20224641024000 * (u^2)^4 * (1-u^2)^2 + 2790355599360 * (u^2)^5 * (1-u^2)^1 + 182078668800 * (u^2)^6 * (1-u^2)^0) := by
  rw [layer1]
  unfold common kernel
  field_simp [fun j => (denom_pos lo hi j).ne']
  simp only [denom, cubic]
  ring

lemma positive1 {u : ℝ} (lo : 0 < u) (hi : u < 1) : 0 < layer 7 1 (kernel u) 0 := by
  apply pos_of_mul_pos_right _ (common_pos lo hi).le
  rw [cleared1 lo hi]
  have : 0 < 1-u^2 := by nlinarith [mul_pos lo (sub_pos.mpr hi)]
  positivity

private lemma layer2 (f : ℕ → ℝ) : layer 6 2 f 0 = (1) * f 0 + (4) * f 1 + (4) * f 2 + (-4) * f 3 + (-10) * f 4 + (-4) * f 5 + (4) * f 6 + (4) * f 7 + (1) * f 8 := by
  simp [layer, Function.iterate_succ_apply', plus, minus, Nat.reduceAdd] <;> ring

lemma cleared2 {u : ℝ} (lo : 0 < u) (hi : u < 1) :
    common u * layer 6 2 (kernel u) 0 = u^2 * (1-u^2) * (8635474247680 * (u^2)^0 * (1-u^2)^6 + 32568074305536 * (u^2)^1 * (1-u^2)^5 + 48491932876800 * (u^2)^2 * (1-u^2)^4 + 35944453472256 * (u^2)^3 * (1-u^2)^3 + 13720639242240 * (u^2)^4 * (1-u^2)^2 + 2517237596160 * (u^2)^5 * (1-u^2)^1 + 182078668800 * (u^2)^6 * (1-u^2)^0) := by
  rw [layer2]
  unfold common kernel
  field_simp [fun j => (denom_pos lo hi j).ne']
  simp only [denom, cubic]
  ring

lemma positive2 {u : ℝ} (lo : 0 < u) (hi : u < 1) : 0 < layer 6 2 (kernel u) 0 := by
  apply pos_of_mul_pos_right _ (common_pos lo hi).le
  rw [cleared2 lo hi]
  have : 0 < 1-u^2 := by nlinarith [mul_pos lo (sub_pos.mpr hi)]
  positivity

private lemma layer3 (f : ℕ → ℝ) : layer 5 3 f 0 = (1) * f 0 + (2) * f 1 + (-2) * f 2 + (-6) * f 3 + (6) * f 5 + (2) * f 6 + (-2) * f 7 + (-1) * f 8 := by
  simp [layer, Function.iterate_succ_apply', plus, minus, Nat.reduceAdd] <;> ring

lemma cleared3 {u : ℝ} (lo : 0 < u) (hi : u < 1) :
    common u * layer 5 3 (kernel u) 0 = u^3 * (1-u^2) * (3885963411456 * (u^2)^0 * (1-u^2)^5 + 12259289333760 * (u^2)^1 * (1-u^2)^4 + 14654146461696 * (u^2)^2 * (1-u^2)^3 + 8158894571520 * (u^2)^3 * (1-u^2)^2 + 2062040924160 * (u^2)^4 * (1-u^2)^1 + 182078668800 * (u^2)^5 * (1-u^2)^0) := by
  rw [layer3]
  unfold common kernel
  field_simp [fun j => (denom_pos lo hi j).ne']
  simp only [denom, cubic]
  ring

lemma positive3 {u : ℝ} (lo : 0 < u) (hi : u < 1) : 0 < layer 5 3 (kernel u) 0 := by
  apply pos_of_mul_pos_right _ (common_pos lo hi).le
  rw [cleared3 lo hi]
  have : 0 < 1-u^2 := by nlinarith [mul_pos lo (sub_pos.mpr hi)]
  positivity

private lemma layer4 (f : ℕ → ℝ) : layer 4 4 f 0 = (1) * f 0 + (-4) * f 2 + (6) * f 4 + (-4) * f 6 + (1) * f 8 := by
  simp [layer, Function.iterate_succ_apply', plus, minus, Nat.reduceAdd] <;> ring

lemma cleared4 {u : ℝ} (lo : 0 < u) (hi : u < 1) :
    common u * layer 4 4 (kernel u) 0 = u^4 * (1-u^2) * (2035504644096 * (u^2)^0 * (1-u^2)^5 + 7124266254336 * (u^2)^1 * (1-u^2)^4 + 9579664539648 * (u^2)^2 * (1-u^2)^3 + 6097612308480 * (u^2)^3 * (1-u^2)^2 + 1788922920960 * (u^2)^4 * (1-u^2)^1 + 182078668800 * (u^2)^5 * (1-u^2)^0) := by
  rw [layer4]
  unfold common kernel
  field_simp [fun j => (denom_pos lo hi j).ne']
  simp only [denom, cubic]
  ring

lemma positive4 {u : ℝ} (lo : 0 < u) (hi : u < 1) : 0 < layer 4 4 (kernel u) 0 := by
  apply pos_of_mul_pos_right _ (common_pos lo hi).le
  rw [cleared4 lo hi]
  have : 0 < 1-u^2 := by nlinarith [mul_pos lo (sub_pos.mpr hi)]
  positivity

private lemma layer5 (f : ℕ → ℝ) : layer 3 5 f 0 = (1) * f 0 + (-2) * f 1 + (-2) * f 2 + (6) * f 3 + (-6) * f 5 + (2) * f 6 + (2) * f 7 + (-1) * f 8 := by
  simp [layer, Function.iterate_succ_apply', plus, minus, Nat.reduceAdd] <;> ring

lemma cleared5 {u : ℝ} (lo : 0 < u) (hi : u < 1) :
    common u * layer 3 5 (kernel u) 0 = u^5 * (1-u^2) * (1156536729600 * (u^2)^0 * (1-u^2)^4 + 3234172354560 * (u^2)^1 * (1-u^2)^3 + 3230631936000 * (u^2)^2 * (1-u^2)^2 + 1333726248960 * (u^2)^3 * (1-u^2)^1 + 182078668800 * (u^2)^4 * (1-u^2)^0) := by
  rw [layer5]
  unfold common kernel
  field_simp [fun j => (denom_pos lo hi j).ne']
  simp only [denom, cubic]
  ring

lemma positive5 {u : ℝ} (lo : 0 < u) (hi : u < 1) : 0 < layer 3 5 (kernel u) 0 := by
  apply pos_of_mul_pos_right _ (common_pos lo hi).le
  rw [cleared5 lo hi]
  have : 0 < 1-u^2 := by nlinarith [mul_pos lo (sub_pos.mpr hi)]
  positivity

private lemma layer6 (f : ℕ → ℝ) : layer 2 6 f 0 = (1) * f 0 + (-4) * f 1 + (4) * f 2 + (4) * f 3 + (-10) * f 4 + (4) * f 5 + (4) * f 6 + (-4) * f 7 + (1) * f 8 := by
  simp [layer, Function.iterate_succ_apply', plus, minus, Nat.reduceAdd] <;> ring

lemma cleared6 {u : ℝ} (lo : 0 < u) (hi : u < 1) :
    common u * layer 2 6 (kernel u) 0 = u^6 * (1-u^2) * (644356177920 * (u^2)^0 * (1-u^2)^3 + 1334737797120 * (u^2)^1 * (1-u^2)^2 + 878529576960 * (u^2)^2 * (1-u^2)^1 + 182078668800 * (u^2)^3 * (1-u^2)^0) := by
  rw [layer6]
  unfold common kernel
  field_simp [fun j => (denom_pos lo hi j).ne']
  simp only [denom, cubic]
  ring

lemma positive6 {u : ℝ} (lo : 0 < u) (hi : u < 1) : 0 < layer 2 6 (kernel u) 0 := by
  apply pos_of_mul_pos_right _ (common_pos lo hi).le
  rw [cleared6 lo hi]
  have : 0 < 1-u^2 := by nlinarith [mul_pos lo (sub_pos.mpr hi)]
  positivity

private lemma layer7 (f : ℕ → ℝ) : layer 1 7 f 0 = (1) * f 0 + (-6) * f 1 + (14) * f 2 + (-14) * f 3 + (14) * f 5 + (-14) * f 6 + (6) * f 7 + (-1) * f 8 := by
  simp [layer, Function.iterate_succ_apply', plus, minus, Nat.reduceAdd] <;> ring

lemma cleared7 {u : ℝ} (lo : 0 < u) (hi : u < 1) :
    common u * layer 1 7 (kernel u) 0 = u^7 * (1-u^2) * (260220764160 * (u^2)^0 * (1-u^2)^3 + 681530572800 * (u^2)^1 * (1-u^2)^2 + 605411573760 * (u^2)^2 * (1-u^2)^1 + 182078668800 * (u^2)^3 * (1-u^2)^0) := by
  rw [layer7]
  unfold common kernel
  field_simp [fun j => (denom_pos lo hi j).ne']
  simp only [denom, cubic]
  ring

lemma positive7 {u : ℝ} (lo : 0 < u) (hi : u < 1) : 0 < layer 1 7 (kernel u) 0 := by
  apply pos_of_mul_pos_right _ (common_pos lo hi).le
  rw [cleared7 lo hi]
  have : 0 < 1-u^2 := by nlinarith [mul_pos lo (sub_pos.mpr hi)]
  positivity

private lemma layer8 (f : ℕ → ℝ) : layer 0 8 f 0 = (1) * f 0 + (-8) * f 1 + (28) * f 2 + (-56) * f 3 + (70) * f 4 + (-56) * f 5 + (28) * f 6 + (-8) * f 7 + (1) * f 8 := by
  simp [layer, Function.iterate_succ_apply', plus, minus, Nat.reduceAdd] <;> ring

lemma cleared8 {u : ℝ} (lo : 0 < u) (hi : u < 1) :
    common u * layer 0 8 (kernel u) 0 = 505774080 * u^8 * (1-u^2) * cubic (u^2) := by
  rw [layer8]
  unfold common kernel
  field_simp [fun j => (denom_pos lo hi j).ne']
  simp only [denom, cubic]
  ring

end
end CubeSpectrum
