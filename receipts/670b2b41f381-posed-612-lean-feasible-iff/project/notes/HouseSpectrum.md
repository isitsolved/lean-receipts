# A gap in the proper edge-color spectrum of the house

Halfpap, Lidický, and Masařík ask whether the numbers of colors used by proper edge-colorings of a finite graph G avoiding a rainbow copy of H always form an interval. Every color in the palette must occur. Copies are ordinary subgraphs. [Problem 4.2, arXiv version](https://arxiv.org/html/2403.15602#S4.Thmthm2) · [Journal article](https://doi.org/10.1016/j.disc.2026.115053)

**Theorem.** For G = K₅ and H the house graph (a square with a triangle on one side), the spectrum is exactly {5, 7}.

## Two attainable sizes

Label the vertices 0, 1, 2, 3, 4, and list the ten edges in lexicographic order. A proper five-coloring is

`(0, 1, 2, 3, 4, 3, 1, 0, 2, 4)`.

The house has six edges, so it cannot be rainbow.

For seven colors, give each edge at vertex 0 a private color. Color the remaining K₄ with its three perfect matchings, each in a new color. Any four edges of this K₄ repeat a color. A house using three edges at vertex 0 leaves a three-edge path after deleting 0, because removing either degree-three vertex of the house leaves such a path. The first and last edges of that path form a perfect matching of K₄, so they repeat a color. In every other house at least four edges lie in K₄.

## Why six is impossible

The complement of the house in K₅ is a spanning path. Each color class is a matching of size at most two. A proper six-coloring therefore consists of four doubletons and two singletons. A spanning path meeting every doubleton leaves a rainbow house in its complement.

Up to relabeling, the singleton edges are either 01 and 02 or 01 and 23. In the first case 34 can pair only with 12. The disjointness graph on the remaining six edges is the cycle 03–14–23–04–13–24–03, so its two perfect matchings exhaust the choices. In the second case each of the four remaining edges at vertex 4 must pair with one of the other four remaining edges. The possible partners give the cycle 04–12–34–02–14–03–24–13–04. Again there are just two perfect matchings. The final column gives the needed path in each of the four cases. The slash joins the two edges in one color class.

| Singletons | Four doubletons | Vertex order of a path meeting all four |
|---|---|---|
| 01, 02 | 03/14, 04/23, 12/34, 13/24 | 1, 2, 4, 0, 3 |
| 01, 02 | 03/24, 04/13, 12/34, 14/23 | 1, 2, 3, 0, 4 |
| 01, 23 | 02/14, 03/24, 04/13, 12/34 | 0, 2, 4, 3, 1 |
| 01, 23 | 02/34, 03/14, 04/12, 13/24 | 0, 3, 4, 2, 1 |

## All other sizes

The ten edges require at least five matching color classes. With at least eight colors there are at most two doubletons. Pick one edge from each doubleton. Any set of at most two edges in K₅ extends to a spanning path, whether the selected edges share a vertex or are disjoint. The complementary house is rainbow. This proves the exact spectrum.

## Registry and related work

The public registry listed `posed-612` as open with zero holders and zero reports on 28 November 2026. The arXiv record has a single version, dated 22 March 2024. Searches using the authors, exact problem wording, “house graph,” “spectrum,” and “proper rainbow saturation” did not locate a prior resolution. General mixed hypergraphs can have gapped feasible sets, but that result does not identify a pair of graphs with these constraints. OpenAlex listed two citing articles. Searches of the three arXiv manuscripts linked to those articles found no occurrences of “interval,” “using all,” “house graph,” or “spectrum.” The priority check covers these public sources. [Registry API, open records](https://isitsolved.com/api/posed?status=open&limit=200&offset=1800) · [arXiv record](https://arxiv.org/abs/2403.15602) · [Jiang, Mubayi, Tuza, Voloshin, and West on mixed hypergraphs](https://dwest.web.illinois.edu/pubs/gaps.pdf) · [OpenAlex citation records](https://api.openalex.org/works?filter=cites:W4393212467)


## Formal proof

`HouseSpectrum.lean` encodes an arbitrary coloring as a function from the ten edges to natural-number labels. Its palette size is the cardinality of the image. Every proper coloring has a canonical representative obtained by replacing each label with the least edge of that color. The four edges at vertex 0 represent themselves. The three choices for each of the next three edges and the four choices for each of the last three edges give 1,728 candidates. Each candidate has a certificate giving an incident equal-colored pair, the correct palette size, or an explicit rainbow house. Lean checks each witness and proves that these cases cover every coloring. The two endpoints of the gap are checked against every vertex order. The auxiliary Python script regenerates the witness table independently of the Lean kernel.
