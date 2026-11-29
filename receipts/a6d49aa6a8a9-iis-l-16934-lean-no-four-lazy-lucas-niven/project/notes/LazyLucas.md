# Four consecutive lazy-Lucas-Niven numbers are impossible

Amiram Eldar’s sequence records the starts of runs of three positive integers, each divisible by the number of terms in its maximal Lucas representation. Eldar conjectured that a run of four is impossible and reported a check through three billion. We prove the conjecture for every positive integer. [Question](https://isitsolved.com/longlist/IIS-L-16934) · [Lucas digit system](https://oeis.org/A130311) · [Digit counts](https://oeis.org/A131343) · [Niven sequence](https://oeis.org/A351719)

Let the Lucas weights be L₀ = 2, L₁ = 1 and Lₖ₊₂ = Lₖ + Lₖ₊₁. Write Cₖ for the sum of the first k weights, so Cₖ + 1 = Lₖ₊₁. Among all binary words of weight n, minimize the ordinary binary mask and let s(n) be the number of ones in this word. The formal proof verifies that the resulting word, stripped of leading zeroes, satisfies the original OEIS search rule. It also verifies that the word attains the maximum number of summands over all binary Lucas representations. These verifications matter because two words representing the same number can have different digit counts.

For k ≥ 2, all numbers from 0 to Cₖ have a representation with the first k weights. For k = 2 the counts are 0, 1, 1, 2. When a weight Lₖ is added, the minimum mask keeps the new top bit zero wherever possible. On Cₖ < n ≤ Cₖ₊₁ it therefore satisfies

    s(n) = 1 + s(n − Lₖ).

The available prefix covers the entire indicated range because Lₖ ≤ Cₖ. This recurrence gives s(n) ≥ 1 for n ≥ 1 and s(n) ≥ 2 for n ≥ 3. In the upper portion the remainder n − Lₖ is positive.

Two equalities control the ends of each prefix. First, s(Cₖ − 2) = s(Cₖ − 1) for k ≥ 3. Check k = 3 directly. At each subsequent step both arguments belong to the upper portion, and subtracting its top weight gives the pair from the preceding step. Second, s(Cₖ + 1) = s(Cₖ + 2) for k ≥ 2. Check k = 2 and 3 directly. For k ≥ 4 both arguments belong to the upper portion, and subtracting Lₖ gives Cₖ₋₂ + 1 and Cₖ₋₂ + 2.

We claim every four consecutive digit counts include an equal adjacent pair. Verify the windows in [0,C₃] directly. In extending [0,Cₖ] to [0,Cₖ₊₁], any window contained in the upper portion is a translate of an earlier window, with 1 added to each count. A window crossing the boundary can start only at Cₖ − 2, Cₖ − 1, or Cₖ. The first contains the equal pair immediately before Cₖ. Each of the other two contains the equal pair immediately after Cₖ. Induction proves the claim.

A common digit count of at least two cannot divide two consecutive integers, since it would divide their difference. This rules out every run of four starting at n ≥ 3. Each of the remaining positive windows contains 3, whose digit count is 2. Runs of three do occur, for example at 607068, 607069 and 607070, with digit counts 18, 19 and 17.

The top-level theorem is `LazyLucas.no_four_lazy_lucas_niven`. The encoding theorems are `LazyLucas.source_word` and `LazyLucas.maximum_count`. An independent subset-sum computation checks every four-term window up to 607071. [Independent checker](../checks/check_lazy_lucas.py)
