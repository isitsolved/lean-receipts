"""B1, part 5: write BealLocal.lean (rules learned by the logic network, proved in Lean).

The header (TableD, tableN, the bridge, Fermat-little lemmas) is taken from b1_lean.py; the learned rules come from
b1_formula.json (the Boolean function of the exact circuits, identical for all 10 seeds at l = 5 and l = 7).

Usage: python b1_lean2.py OUT.lean
"""
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import b1_lean  # noqa: E402

HEADER = b1_lean.HEADER.split("/-! ## Gates")[0]
HEADER = HEADER.replace(
    "A logic network (gates as in Petersen et al. 2022, the E35/E36\n"
    "code of this project) learned the rule \"TableD holds\" from the divisibility bits `[d ∣ e]`, `d ∣ p - 1`; its circuits\n"
    "for `p = 5` and `p = 7` are written below, and `decide` checks that they agree with `TableD` on every residue triple.",
    "A logic network (gates as in Petersen et al. 2022, the E35/E36\n"
    "code of this project) learned the rule \"TableD holds\" from the divisibility bits `[d ∣ e]`, `d ∣ p - 1`. For\n"
    "`p = 5` and `p = 7` all 10 trained circuits compute the same Boolean function (checked in Python on every input);\n"
    "`rule5` and `rule7` below are that function, and `decide` proves it equal to `TableD` on every residue triple.")


def main():
    fm = json.loads((HERE / "b1_formula.json").read_text(encoding="utf-8"))
    parts = [HEADER]
    for l in (5, 7):
        n = l - 1
        expr = fm[str(l)]["lean"]
        parts.append(f"/-! ## p = {l}: the rule learned by the logic network -/\n\n")
        parts.append(f"/-- The Boolean function of the learned circuits for p = {l} (`{fm[str(l)]['distinct_formulas'][0]}`,\n"
                     f"where `x{n}` means `{n} ∣ x`, etc.). -/\n")
        parts.append(f"def rule{l} (ex ey ez : ℕ) : Bool :=\n  {expr}\n\n")
        parts.append(f"/-- The learned rule says \"TableD\" exactly where it holds. -/\n"
                     f"theorem rule{l}_exact : ∀ ex < {n}, ∀ ey < {n}, ∀ ez < {n},\n"
                     f"    rule{l} ex ey ez = tableN {l} ex ey ez := by decide +kernel\n\n")
        parts.append(f"/-- Where the learned rule says yes, every solution of `A^x + B^y = C^z` has {l} ∣ A·B·C. -/\n"
                     f"theorem rule{l}_sound {{A B C x y z : ℕ}} (hr : rule{l} (x % {n}) (y % {n}) (z % {n}) = true)\n"
                     f"    (h : A ^ x + B ^ y = C ^ z) : {l} ∣ A * B * C := by\n"
                     f"  have : Fact (Nat.Prime {l}) := ⟨by norm_num⟩\n"
                     f"  have hT : TableD {l} (x % {n}) (y % {n}) (z % {n}) := by\n"
                     f"    have := rule{l}_exact (x % {n}) (Nat.mod_lt _ (by norm_num)) (y % {n}) (Nat.mod_lt _ (by norm_num))\n"
                     f"      (z % {n}) (Nat.mod_lt _ (by norm_num))\n"
                     f"    rw [hr] at this\n"
                     f"    exact tableD_of_tableN this.symm\n"
                     f"  exact dvd_of_tableD hT rfl rfl rfl h\n\n")
    parts.append(r'''/-! ## Consequences stated with divisibility -/

/-- All three exponents even: 5 divides `A·B·C` (squares of units mod 5 are ±1). -/
theorem five_dvd_of_even {A B C x y z : ℕ} (hx : 2 ∣ x) (hy : 2 ∣ y) (hz : 2 ∣ z)
    (h : A ^ x + B ^ y = C ^ z) : 5 ∣ A * B * C := by
  apply rule5_sound _ h
  have h1 : x % 4 % 2 = 0 := by omega
  have h2 : y % 4 % 2 = 0 := by omega
  have h3 : z % 4 % 2 = 0 := by omega
  simp [rule5, h1, h2, h3]

/-- All three exponents divisible by 3: 7 divides `A·B·C` (cubes of units mod 7 are ±1). -/
theorem seven_dvd_of_three_dvd {A B C x y z : ℕ} (hx : 3 ∣ x) (hy : 3 ∣ y) (hz : 3 ∣ z)
    (h : A ^ x + B ^ y = C ^ z) : 7 ∣ A * B * C := by
  apply rule7_sound _ h
  have h1 : x % 6 % 3 = 0 := by omega
  have h2 : y % 6 % 3 = 0 := by omega
  have h3 : z % 6 % 3 = 0 := by omega
  simp [rule7, h1, h2, h3]

/-- `2 ∣ x`, `6 ∣ y`, `3 ∣ z`: 7 divides `A·B·C` (squares + 1 never hit ±1 mod 7). -/
theorem seven_dvd_of_two_six_three {A B C x y z : ℕ} (hx : 2 ∣ x) (hy : 6 ∣ y) (hz : 3 ∣ z)
    (h : A ^ x + B ^ y = C ^ z) : 7 ∣ A * B * C := by
  apply rule7_sound _ h
  have h1 : x % 6 % 2 = 0 := by omega
  have h2 : y % 6 % 6 = 0 := by omega
  have h3 : z % 6 % 3 = 0 := by omega
  simp [rule7, h1, h2, h3]

/-! ## Instances: Sophie Germain type divisors found by the scan -/

theorem tableD_7_333 : TableD 7 3 3 3 := tableD_of_tableN (by decide +kernel)
theorem tableD_13_333 : TableD 13 3 3 3 := tableD_of_tableN (by decide +kernel)
theorem tableD_11_555 : TableD 11 5 5 5 := tableD_of_tableN (by decide +kernel)

/-- In any solution of `A^4 + B^y = C^4` with `y ≥ 1`, both 3 and 5 divide `A·B·C` (`p - 1` divides 4). -/
theorem fifteen_dvd_of_four_y_four {A B C y : ℕ} (hy : y ≠ 0) (h : A ^ 4 + B ^ y = C ^ 4) :
    3 ∣ A * B * C ∧ 5 ∣ A * B * C := by
  have h' : B ^ y + A ^ 4 = C ^ 4 := by rw [add_comm]; exact h
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have h3 := dvd_of_card_sub_one_dvd_yz (p := 3) hy (by norm_num) (by norm_num) h'
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have h5 := dvd_of_card_sub_one_dvd_yz (p := 5) hy (by norm_num) (by norm_num) h'
  have e : B * A * C = A * B * C := by ring
  exact ⟨e ▸ h3, e ▸ h5⟩

end BealLocal

#print axioms BealLocal.dvd_of_tableD
#print axioms BealLocal.dvd_of_card_sub_one_dvd_yz
#print axioms BealLocal.tableD_of_tableN
#print axioms BealLocal.rule5_exact
#print axioms BealLocal.rule7_exact
#print axioms BealLocal.rule5_sound
#print axioms BealLocal.rule7_sound
#print axioms BealLocal.five_dvd_of_even
#print axioms BealLocal.seven_dvd_of_three_dvd
#print axioms BealLocal.seven_dvd_of_two_six_three
#print axioms BealLocal.tableD_11_555
#print axioms BealLocal.fifteen_dvd_of_four_y_four
''')
    Path(sys.argv[1]).write_text("".join(parts), encoding="utf-8")
    print("written", sys.argv[1])


if __name__ == "__main__":
    main()
