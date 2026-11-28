"""T3 (second version): generate BealCongr.lean from t1_profile.json, without Mathlib.

One unconditional theorem per local obstruction: for an order A^x + B^y = C^z, a prime l and a set S of residues of
one variable V, every solution in natural numbers has V mod l outside S.

Proof scheme (two-stage tables, so that no table has l^2 entries):
  1. `mod_eq` reduces the equation mod l (core lemmas Nat.pow_mod, Nat.add_mod).
  2. For each free variable, `decide` checks that its power residue lies in an explicit list P (l cases).
  3. `decide` checks the small table over S x P x P'.
Only core Lean is used, so the file compiles with the bare toolchain in a few hundred MB.
"""
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
prof = json.load(open(HERE / "t1_profile.json"))


def powres(e, l):
    return sorted({pow(a, e, l) for a in range(l)})


def lst(xs):
    return "[" + ", ".join(map(str, xs)) + "]"


DEC = "decide +kernel"
out = ['/-!',
       '# Round 5 (T1, T3): local obstructions in the remaining Beal signatures',
       '',
       'Each theorem is unconditional: for every solution of the stated equation in natural numbers, one variable',
       'avoids a set of residues modulo a prime `l`. Together with the Jacobi-sum bound (paper §12.1) this is the',
       'complete list of one-variable local obstructions for these signatures: above the bound every residue is',
       'attained, and below it every prime was tested.',
       '',
       'Only core Lean is used (no Mathlib). The proofs check finite tables with `decide +kernel`, which is evaluated',
       'by the kernel and adds no axioms (unlike `native_decide`).',
       '-/', '', 'set_option maxRecDepth 100000', '', 'namespace BealCongr', '',
       '/-- Reduction of `A^x + B^y = C^z` modulo `l`. -/',
       'theorem mod_eq {A B C x y z l : Nat} (h : A ^ x + B ^ y = C ^ z) :',
       '    ((A % l) ^ x % l + (B % l) ^ y % l) % l = (C % l) ^ z % l := by',
       '  rw [← Nat.pow_mod, ← Nat.pow_mod, ← Nat.pow_mod, ← Nat.add_mod, h]', '']
names = []
maxcase = 0
for key, items in prof.items():
    x, y, z = map(int, key.split(','))
    for item in items:
        V = item["fixed"]
        for l, S in item["forbidden"]:
            nm = f"cong_{x}_{y}_{z}_{V}_mod{l}"
            names.append(nm)
            P1, P2, P3 = powres(x, l), powres(y, l), powres(z, l)
            Sl = lst(S)
            lt = "(Nat.mod_lt _ (by decide))"
            lines = [f"/-- `A^{x} + B^{y} = C^{z}` forces `{V} mod {l}` outside `{Sl}`. -/",
                     f"theorem {nm} {{A B C : Nat}} (h : A ^ {x} + B ^ {y} = C ^ {z}) : {V} % {l} ∉ {Sl} := by"]
            if V == "C":
                lines += [f"  have hA : ∀ a, a < {l} → a ^ {x} % {l} ∈ {lst(P1)} := by {DEC}",
                          f"  have hB : ∀ b, b < {l} → b ^ {y} % {l} ∈ {lst(P2)} := by {DEC}",
                          f"  have tab : ∀ u, u ∈ {lst(P1)} → ∀ v, v ∈ {lst(P2)} → ∀ c, c ∈ {Sl} →",
                          f"      (u + v) % {l} ≠ c ^ {z} % {l} := by {DEC}",
                          "  intro hm",
                          f"  exact tab ((A % {l}) ^ {x} % {l}) (hA (A % {l}) {lt}) ((B % {l}) ^ {y} % {l})",
                          f"    (hB (B % {l}) {lt}) (C % {l}) hm (mod_eq h)"]
                maxcase = max(maxcase, len(P1) * len(P2) * len(S))
            elif V == "A":
                lines += [f"  have hB : ∀ b, b < {l} → b ^ {y} % {l} ∈ {lst(P2)} := by {DEC}",
                          f"  have hC : ∀ c, c < {l} → c ^ {z} % {l} ∈ {lst(P3)} := by {DEC}",
                          f"  have tab : ∀ a, a ∈ {Sl} → ∀ v, v ∈ {lst(P2)} → ∀ w, w ∈ {lst(P3)} →",
                          f"      (a ^ {x} % {l} + v) % {l} ≠ w := by {DEC}",
                          "  intro hm",
                          f"  exact tab (A % {l}) hm ((B % {l}) ^ {y} % {l}) (hB (B % {l}) {lt})",
                          f"    ((C % {l}) ^ {z} % {l}) (hC (C % {l}) {lt}) (mod_eq h)"]
                maxcase = max(maxcase, len(S) * len(P2) * len(P3))
            else:
                lines += [f"  have hA : ∀ a, a < {l} → a ^ {x} % {l} ∈ {lst(P1)} := by {DEC}",
                          f"  have hC : ∀ c, c < {l} → c ^ {z} % {l} ∈ {lst(P3)} := by {DEC}",
                          f"  have tab : ∀ u, u ∈ {lst(P1)} → ∀ b, b ∈ {Sl} → ∀ w, w ∈ {lst(P3)} →",
                          f"      (u + b ^ {y} % {l}) % {l} ≠ w := by {DEC}",
                          "  intro hm",
                          f"  exact tab ((A % {l}) ^ {x} % {l}) (hA (A % {l}) {lt}) (B % {l}) hm",
                          f"    ((C % {l}) ^ {z} % {l}) (hC (C % {l}) {lt}) (mod_eq h)"]
                maxcase = max(maxcase, len(P1) * len(S) * len(P3))
            # the table itself, checked here in Python as well
            if V == "C":
                okt = all((u + v) % l != pow(c, z, l) for u in P1 for v in P2 for c in S)
            elif V == "A":
                okt = all((pow(a, x, l) + v) % l != w for a in S for v in P2 for w in P3)
            else:
                okt = all((u + pow(b, y, l)) % l != w for u in P1 for b in S for w in P3)
            assert okt, nm
            out += lines + [""]
out += ['end BealCongr', '']
out += [f"#print axioms BealCongr.{n}" for n in (names[0], names[len(names) // 2], names[-1])]
(HERE / "BealCongr.lean").write_text("\n".join(out) + "\n", encoding="utf-8")
json.dump(names, open(HERE / "t3_names.json", "w"), indent=0)
print(len(names), "theorems written; largest final table", maxcase, "cases")
