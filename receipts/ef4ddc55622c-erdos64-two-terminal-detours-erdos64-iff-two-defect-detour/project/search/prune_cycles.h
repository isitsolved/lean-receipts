/* geng extends a labelled representative by its last vertex. Every parent
   is an induced subgraph and has already passed PRUNE. */
static int returns_to_root(const graph *g, int vertex, setword used,
                           setword root, int edges_left)
{
    if (edges_left == 1) return (g[vertex] & root) != 0;
    setword next = g[vertex] & ~used;
    while (next) {
        int v;
        TAKEBIT(v,next);
        if (returns_to_root(g,v,used | bit[v],root,edges_left-1)) return 1;
    }
    return 0;
}

int prune_dyadic(graph *g, int n, int maxn)
{
    (void)maxn;
    for (int length=8; length<=n; length*=2) {
        if (returns_to_root(g,n-1,bit[n-1],bit[n-1],length)) return 1;
    }
    return 0;
}
