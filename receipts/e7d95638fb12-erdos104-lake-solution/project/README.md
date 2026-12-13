# Erdős problem #104 — Unit circles through at least three points

We give a Lean proof of Erdős problem #104: among n points in the Euclidean plane, the maximum number of distinct unit circles containing at least three of the points is o(n²).

The formal statement is `Erdos104.erdos_104` in Google DeepMind's Formal Conjectures.
Problem and references: https://www.erdosproblems.com/104
Atlas entry: https://isitsolved.com/erdos/104

## Reproduction

Use Lean v4.33.1 and the dependencies pinned in lake-manifest.json.
Run `lake build` in the extracted project directory. The entry module is
`Proof104`. It uses the site's declaration `Erdos104.solution` and the
provided proof `OMA.solution`, which in turn uses `Erdos104.candidate104`.
The original 554 proof modules are included without changes. These include
273 general modules shared with an earlier project on Erdős problem #101.

The statement imports Formal Conjectures at 9097e2f90e66d2f6244209cb1c07f7120d17ec53.
The #104 file has the same Git blob ID, 8e9e218bbccbe5a82f798e101f8bbeacf739320d,
as the site's template revision d824babbad769d5dfaf05b19bed6958b6649987b.
The proof uses the definitions in that file. It does not use the upstream
placeholder theorem. Both proof endpoints were checked locally against
the exact Lean type of that theorem. Their only axiom dependencies are
propext, Classical.choice and Quot.sound.

This is an AI-assisted proof submission. The proof package was supplied
by the contributor and repaired and checked with Codex. No claim of priority
is made. The registry also lists a separate submission as IIS-C-4510.
