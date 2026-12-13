# Credits and contribution disclosure

## Contributions

The human contributor selected the problem and directed the project. OpenAI AI agents developed the mathematical argument, wrote the Lean formalization and performed local checks. These checks do not constitute independent human peer review.

## Problem and formal statement

- Paul Erdős, [On some metric and combinatorial geometric problems](https://users.renyi.hu/~p_erdos/1986-09.pdf#page=6), Discrete Mathematics 60 (1986), 147–153, p. 152. The numbering follows Thomas F. Bloom’s [Erdős Problems, #101](https://www.erdosproblems.com/101).
- The Formal Conjectures authors, [Erdős problem 101 and its extremal definition](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/101.lean). The solution uses their definition `Erdos101.numLinesWithFourPointMax`.

## Mathematical influences

- Pandelis Dodos, Vassilis Kanellopoulos and Konstantinos Tyros, [A simple proof of the density Hales–Jewett theorem](https://arxiv.org/abs/1209.4986), IMRN 2014(12), 3340–3352, informed the finite density argument. See also D. H. J. Polymath, [A new proof of the density Hales–Jewett theorem](https://arxiv.org/abs/0910.3926). The original density theorem is due to Furstenberg and Katznelson. The density form is proved in the project.
- Ben Green and Terence Tao, [On sets defining few ordinary lines](https://arxiv.org/pdf/1208.4714#page=27), §4, especially Lemmas 4.3–4.4, provided a model for hexagon completion and cubic propagation.
- Zeev Dvir and Guangda Hu, [Sylvester–Gallai for Arrangements of Subspaces](https://arxiv.org/abs/1412.0795), and Zeev Dvir, Shubhangi Saraf and Avi Wigderson, [Improved rank bounds for design matrices and a new proof of Kelly’s theorem](https://arxiv.org/abs/1211.0330), provided background for the subspace and design-rank arguments.

## Further context

József Solymosi and Miloš Stojaković’s [Many collinear k-tuples with no k+1 collinear points](https://arxiv.org/abs/1107.0327) provides a near-quadratic lower bound. Related work on incidence geometry includes [Elekes and Szabó](https://arxiv.org/abs/1302.5777), [Raz, Sharir and de Zeeuw](https://arxiv.org/abs/1504.05012), and [Chazelle](https://www.cs.princeton.edu/~chazelle/pubs/CuttingHyperplanes.pdf). These references give context, not extra hypotheses for the Lean theorem.

## Lean and Mathlib

We thank the Lean and Mathlib contributors. Relevant Mathlib files include [HalesJewett](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Combinatorics/HalesJewett.lean) by David Wärn, [Prokhorov](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Measure/Prokhorov.lean) by Sébastien Gouëzel, and [Height.NumberField](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/Height/NumberField.lean) by Michael Stoll and Ralf Stephan.
