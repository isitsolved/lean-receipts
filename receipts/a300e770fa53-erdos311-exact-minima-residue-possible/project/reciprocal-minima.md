Let $\delta(N)$ be the least positive distance from $1$ to a sum of reciprocals of distinct denominators between $1$ and $N$. Erdős and Graham asked whether $-\log\delta(N)/N$ has a limit strictly between zero and one. Vjekoslav Kovač tabulated the first 25 values in 2025, and Arhan Canli published independently computed exact values through 60. We reproduce all 60 and give exact values and attaining sets for the next 82 integers. The limiting question remains open.

**Theorem 1.** The values of $\delta(N)$ for $61\le N\le142$ are given in the table below. An interval in the first column means the value holds at each integer in it. The machine-readable attachment includes all 142 values, the signed error and a set of denominators attaining each one.

| $N$ | $\delta(N)$ |
|---|---|
| 61–66 | $1/65852004707580$ |
| 67 | $6276527/771558483897277876800$ |
| 68 | $433/63599701839073400$ |
| 69–72 | $1/290694048765120$ |
| 73 | $7700450083/14798905238725810094692800$ |
| 74–75 | $11119/69693503236301355840$ |
| 76–80 | $6076717/97954516323576121809600$ |
| 81 | $131/3634157376878988960$ |
| 82–86 | $11278873/1246651258762419449075136$ |
| 87–88 | $7667466383/2715265594085987317531899600$ |
| 89–96 | $4044431099/15218411008149075801648974400$ |
| 97 | $1034090275/4605792596110180259961832656$ |
| 98–100 | $13914972457/1415221188454793086396836206400$ |
| 101–102 | $8168997785/4463848004017054638597956777664$ |
| 103–108 | $6960444071879/9657127194130819525887851241355200$ |
| 109–112 | $84256139497/148233940800853873114056453245280$ |
| 113–115 | $2554872500269/36817771328718308906159246085321300$ |
| 116–120 | $2919029054063/57196733046487656181382091118449600$ |
| 121 | $80197244937040213/16367164016697194054619618553867381915200$ |
| 122–126 | $122041227453433/44404134626210219249770319208841771200$ |
| 127 | $18041423/57344120788912583901323069498400$ |
| 128–130 | $1495999/15155211514755782996372621174400$ |
| 131–140 | $338377532369/48175661697768042925278312091684713600$ |
| 141–142 | $28992092025013171/10847563524608496852825563001312330683568000$ |

**A short certificate for the first new value.** The reciprocals of $4,5,6,14,17,21,29,34,39,46,47,49,53,58,61$ sum to $1+1/65852004707580$. Put $L=\operatorname{lcm}(1,\ldots,61)=591133442051411133755680800$ and $B=L/65852004707580=8976696224760$. For a subset $A$, its signed numerator is $e=\sum_{a\in A}L/a-L$. For every prime $11\le p\le61$, $e\bmod p$ is a subset sum of the residues $L/(jp)$ with $1\le j\le61/p$. These restrictions alone leave precisely $0$ and $B$ in $[-B,B]$. To reproduce this small certificate, combine the local choices by the Chinese remainder theorem in descending prime order. At $p=31$ the product of the processed primes first exceeds $2B$. Reduce each residue to its signed representative in $[-B,B]$ and discard residues outside the interval. From $p=31$ down through $29,23,19,17,13,11$, the surviving counts are respectively $254,39,5,2,2,2,2$. Hence the exhibited error is minimal. The attached Lean proof implements the same argument with the offset $e+B$ and derives the real infimum in the Formal Conjectures definition at $N=61$.

**The finite calculation.** Fix $N\le142$, write $L=\operatorname{lcm}(1,\ldots,N)$, and put $w_d=L/d$. Every $d$ belongs to exactly one of the following classes. Either all prime factors of $d$ are at most seven (including $d=1$), or $d$ is a multiple of exactly one prime $p\ge11$. This follows from $11\cdot13=143$. Write $m_p$ for the largest power of $p$ at most $N$. In particular $m_{11}=121$ when $N\ge121$. The weight of every denominator outside the $p$-class is divisible by $m_p$. Consequently the residue of $e$ modulo $m_p$ must lie in the set
$$R_p=\left\{\sum_{d\in D}w_d\bmod m_p : D\subseteq\{p,2p,\ldots,\lfloor N/p\rfloor p\}\right\}.$$
Here $L$ is divisible by $m_p$, so subtracting $L$ does not change the residue. An attaining set from $N-1$ gives a nonzero error at $N$ and therefore an upper bound $B$ on the minimum absolute numerator. The archived table supplies a witness for each $N$ individually, so each claimed value can also be audited on its own.

The generator enumerates the permitted residues over a selection of pairwise coprime moduli by successive Chinese remaindering. It enumerates every nonzero representative in $(-B,B)$, also testing the residues for each remaining prime. For each survivor it tries every actual subset of each prime class with the required residue. After fixing these subsets, the unassigned denominators are seven-smooth. Put $D$ equal to their least common multiple. The remaining target must be a multiple of $L/D$. After dividing by this factor, a bit set with bit zero initially set is updated for each smooth denominator $d$ by taking the union with its shift by $D/d$. Induction on the processed denominators shows its set bits are exactly the attainable totals. Predecessor bit sets recover an attaining subset. Processing feasible errors in increasing absolute value yields the exact minimum.

**Independent check.** The second implementation reads only $N$, the claimed fraction, and its witness. It checks the witness by rational addition. It splits selected prime-power moduli into two lists and computes the projected sums in the full product modulus using CRT idempotents. Sorting the two lists and intersecting their possible pair sums with the intervals surrounding multiples of the product enumerates every potentially smaller signed error. For any residual candidate it assigns denominators by *largest prime factor*, down to 2 and the separate denominator 1. At each step it tries every distinct block sum compatible with the greatest common divisor of the remaining weights and with their possible total range. The last block is checked by exact membership. This replaces both the incremental Chinese-remainder enumeration and the smooth-denominator bit set in the generator. Both programs use integers of arbitrary precision. As controls they recover all 60 previously tabulated values, direct subset enumeration agrees through 14, and inserting the old $N=60$ value as a proposed minimum at 61 causes the independent verifier to reject it.

**Original admissibility condition.** Erdős and Graham exclude a set containing a subsum exactly equal to one. As Kovač observed, if such a set has total different from one, it exceeds one by at least $1/N$. On the extended range the verified minima are all smaller than $1/142$, so their witnesses also establish the same values with the original condition.

**Replay.** Unpack the archive and run `python3 verify_rows.py minima-1-142.jsonl` for all 142 exact checks. To regenerate the extension from Canli’s last witness run `python3 reciprocal_min.py 60 142`. The archive contains the Lean project and its pinned dependency versions. The formal theorem at 61 is `ReciprocalMinimum.delta_61`. For 62 through 142 the certificates are the exhaustive integer computations above.
