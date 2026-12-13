"""Cross-check via direct numbered cycles and block-count refinement on the union."""


def cycle_graph(n, crossed):
    h, L = divmod(n-69,6)
    L += 1
    m = 6*h+2
    g = [[] for _ in range(n)]

    def edge(x,y):
        assert 0<=x<n and 0<=y<n and x!=y and y not in g[x]
        g[x].append(y)
        g[y].append(x)

    def cycle(seq):
        for i,x in enumerate(seq):
            edge(x,seq[i-1])

    for x in range(m-2):
        edge(x,x+2)
    for x in range(0,m,2):
        if x not in (0,2*h-2,2*h,4*h-2,4*h+2):
            edge(x,x+1)
    for x,y in [(0,4*h-2),(1,4*h+2)]:
        edge(x,y)
        edge(x,y+1)
    k = m
    for x in range(2*h-2,2*h+2):
        cycle([x]+list(range(k,k+2*L)))
        k += 2*L
    if crossed:
        cycle([m-2]+list(range(k,k+2*L))+[m-1]+list(range(k+2*L,k+4*L)))
    else:
        for x in (m-2,m-1):
            cycle([x]+list(range(k,k+2*L)))
            k += 2*L
    return g


def first_separation(n):
    g = cycle_graph(n,False) + [[y+n for y in z] for z in cycle_graph(n,True)]
    partition = [range(2*n)]
    for t in range(2*n):
        if any(sum(1 if x < n else -1 for x in block) != 0 for block in partition):
            return t
        labels = [0]*(2*n)
        for j,block in enumerate(partition):
            for x in block:
                labels[x]=j
        pieces = []
        for block in partition:
            types={}
            for x in block:
                code=0
                for y in g[x]:
                    code+=1 << (3*labels[y])   # base 8 digits: all degrees <= 4
                types.setdefault(code,[]).append(x)
            pieces.extend(types.values())
        if len(pieces)==len(partition):
            return None
        partition = pieces
    raise AssertionError('too many proper refinements')


if __name__ == '__main__':
    for n in range(81,201):
        assert first_separation(n)==n-66
    print('PASS: n=81..200, 120 independent cycle/partition checks; first difference n-66')
