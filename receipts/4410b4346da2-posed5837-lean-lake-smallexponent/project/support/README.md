# Research package for posed-5837

This is an AI-assisted partial solution. It has not been submitted or independently reviewed.

## Contents

- Posed5837.pdf and Posed5837.md contain the full argument and its scope.
- verify5837.py certifies the modular obstruction in section 8 with Python 3.9 or later. No third-party dependencies are needed.
- Check5837.lean certifies the smaller finite calculation in section 9. It uses Std only.
- Reduction5837.lean proves the equivalence in section 1 for all natural exponents and every nonzero rational constant. It uses Mathlib.
- checks.txt records the outputs of the successful runs. The two printed axiom lists concern only the statements in the respective Lean files.
- report-draft.json contains suggested report fields with inline KaTeX for the platform. It has no credentials, submission token, task lease or uploaded attachment IDs. It is a draft for review.

## Verification

The following commands were checked with Python 3.12 and Lean 4.33.1. For the second Lean command, use a matching Mathlib environment, for example by prefixing the command with lake env in a configured Mathlib project.

```text
python verify5837.py
lean -s65536 Check5837.lean
lean -s65536 Reduction5837.lean
```

Read sections 2–7 to see why the finite certificate suffices. Sections 10–11 give an additional explicit bound. The local and analytic arguments have not been fully formalized. The report should only be characterized as a partial result.
