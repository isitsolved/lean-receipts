# Minimal harmonic blocks and the Fibonacci sequence

Rob van den Tillaart proposed two conjectures about grouping the harmonic series. Starting just after the preceding block, take the shortest block whose sum reaches a fixed real threshold R > 0. The ratio of consecutive block lengths tends to exp(R). When R = log φ, the block lengths are exactly 1, 1, 2, 3, 5, …, where φ = (1 + √5)/2. [Catalogue listing](https://isitsolved.com/longlist/IIS-L-12361) · [OEIS A245800](https://oeis.org/A245800)

Write Hₘ for the m-th harmonic number and sₙ for the last index of the n-th block, with s₀ = 0. Minimality gives

    R ≤ H(sₙ₊₁) − H(sₙ) < R + 1/sₙ₊₁.

Since sₙ ≥ n, the overshoot tends to zero. Using convergence of Hₘ − log m to Euler’s constant gives log(sₙ₊₁/sₙ) → R. Thus the endpoint ratio tends to exp(R). The block length sₙ₊₁ − sₙ divided by sₙ tends to exp(R) − 1 > 0. Writing the ratio of consecutive lengths as the endpoint ratio times the ratio of these last two normalized lengths proves the first conjecture.

For the Fibonacci claim put F₀ = 0 and F₁ = 1. We prove that the block starting at a = Fₖ ends at b − 1, with b = Fₖ₊₁, for every k ≥ 2. This means the sum from a to b − 1 reaches log φ while deleting the last summand brings the sum strictly below log φ. The cases k = 2, 3 reduce to 0 < log φ ≤ 1/2.

For every integer x ≥ 1, the exponential bound exp(1/x) ≥ 1 + 1/x + 1/(2x²) gives

    log((x + 1 − 1/4)/(x − 1/4)) ≤ 1/x.

For x > 1 the estimate log t ≤ t − 1 at t = (x − 1)/x gives 1/x ≤ log(x/(x−1)). Summing the first inequality from a to b − 1 bounds the full sum below by log((b−1/4)/(a−1/4)). Summing the second through b − 2 bounds the shortened sum above by log((b−2)/(a−1)).

Set ψ = (1 − √5)/2. The Fibonacci identity b − φa = ψᵏ and |ψ| < 0.619 give |b − φa| ≤ 3/20 for k ≥ 4. Since (φ − 1)/4 > 3/20 and 2 − φ > 3/20, we obtain (b−1/4)/(a−1/4) ≥ φ and (b−2)/(a−1) < φ. The two bounds prove minimality, and the block length b − a = Fₖ₋₁ gives the claimed sequence at every index.

The combined Lean theorem is `HarmonicGroups.A245800`. The formal construction uses the least endpoint meeting the threshold and proves uniqueness.
