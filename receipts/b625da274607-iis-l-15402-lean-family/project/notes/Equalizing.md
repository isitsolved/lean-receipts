# The smallest diagonal endpoint can require a longer walk

Peter Kagey defines T(n,k) by taking all shortest walks from (n,k) until the coordinates agree, then choosing the smallest endpoint among those walks. He asks whether this is also the smallest endpoint reachable by a walk of any length. [OEIS A316232](https://oeis.org/A316232) · [Catalogue](../evidence/IIS-L-15402.json)

Write L(x,y) = (x+1,2y) and R(x,y) = (2x,y+1). For each integer t ≥ 1 let b = 4t, K = 2^(b−2) and N = 5K−t−1. Starting at (N,0), the word RLLR followed by b copies of L reaches (20K,20K) in b+4 steps. In contrast, take 3K−t copies of L, one R, and b+2 copies of L. This reaches (16K,16K).

We show that every shortest walk ends at least 12t−4 above 16K. Its length is at most b+4. With no R, the positive first coordinate can never meet the zero second coordinate. With one R the word has the form LⁱRLᶜ, with i+1+c ≤ b+4. Equality of the coordinates would give 2ᶜ = 2N+2i+c. Since 2N > 8K = 2^(b+1), this forces c ≥ b+2. Consequently i ≤ 1 and 2i+c ≤ b+4. But 2N+b+4 < 16K ≤ 2ᶜ, a contradiction. The displayed elementary bounds follow from K ≥ 4t.

Thus every shortest walk uses at least two R's. Each doubles the first coordinate and L increases it, giving an endpoint at least 4N. Finally 4N−16K = 4K−4t−4 ≥ 12t−4. The gaps are unbounded. For example, the first diagonal reachable from (18,0) is (80,80), after eight steps. A route of eighteen steps reaches (64,64).

The Lean theorem quantifies over all walks, proves that a shortest one exists, and handles the table's tie-breaking rule. Its parameter is t−1 in the notation above. The independent checker searches backwards from every candidate diagonal up to the short route’s endpoint bound in the first example, and verifies both explicit routes for subsequent parameters. [Lean source](../Equalizing.lean) · [Independent checker](../checks/check_equalizing.py)
