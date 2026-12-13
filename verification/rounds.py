"""Independent integer-only tests for the tied-tip pair, using simultaneous 1-WL."""
from collections import Counter
from itertools import product


def dims(n):
    assert n >= 81
    h, L = 2 + (n - 81) // 6, 1 + (n - 81) % 6
    p = 66 - 11 * L
    assert (6*h+2) + 12*L + p == n
    return h, L, p


def build(h, L, p, twist):
    """Rails, rungs, spokes; then two private paths per deficient core vertex."""
    assert h >= 2 and L >= 0 and p >= 0
    pairs = ([('A', i) for i in range(1, h+1)]
          + [('B', i) for i in range(h, 0, -1)] + [('D', 0)]
          + [('C', i) for i in range(1, h+1)])
    g = {(r, i, b): set() for (r,i), b in product(pairs, (0,1))}

    def add(x, y):
        assert x != y and y not in g[x] and x not in g[y]
        g[x].add(y)
        g[y].add(x)

    for x, y in zip(pairs, pairs[1:]):
        for b in (0, 1):
            add((*x,b), (*y,b))
    for r, i in pairs:
        if (r,i) not in [('A',1),('A',h),('B',h),('B',1),('C',1)]:
            add((r,i,0),(r,i,1))
    for b in (0,1):
        add(('A',1,0),('B',1,b))
        add(('A',1,1),('C',1,b))
    end = {(r,h,b) for r in 'ABC' for b in (0,1)}
    assert {v for v in g if len(g[v]) == 2} == end
    assert Counter(map(len,g.values())) == {2:6, 3:6*h-4}
    if L:
        for v, a in product(sorted(end), (0,1)):
            u = v
            for j in range(1,L+1):
                z = (*v,a,j)
                g[z] = set()
                add(u,z)
                u = z
        for r,i,b in sorted(end):
            add((r,i,b,0,L),(r,i,b ^ int(twist and r == 'C'),1,L))
        assert Counter(map(len,g.values())) == {2:12*L, 3:6*h-4, 4:6}
    g.update({('I',i): set() for i in range(p)})
    return g


def base_class(v,h,t):
    r, i, b = v
    j = {'A': i, 'B': 2*h+1-i, 'D': 2*h+1, 'C': 2*h+1+i}[r]
    if t <= h:
        return max(i,h-t)
    if t <= 2*h:
        return (i,r == 'A' and i <= t-h)
    if t <= 3*h:
        return (i,r if r!='B' or i>3*h-t else 'C')
    return (i,r,b if j <= t-3*h else 0)


def step(gs, cs):
    palette = {}
    return [{v: palette.setdefault((c[v], tuple(sorted(c[u] for u in g[v]))),
                                   len(palette)) for v in g} for g,c in zip(gs,cs)]


def check_base(h):
    g = build(h,0,0,False)
    c = {v:0 for v in g}
    for t in range(6*h+2):
        by_rule, by_colour = {}, {}
        for v in g:
            z = base_class(v,h,t)
            assert by_rule.setdefault(z,c[v]) == c[v]
            assert by_colour.setdefault(c[v],z) == z
        assert len(by_rule) == t+1
        c, = step([g],[c])


def check(n):
    h,L,p = dims(n)
    T = 6*h+1
    assert T+L+1 == n-66
    graphs = [build(h,L,p,kind) for kind in (False,True)]
    assert all(len(g) == n for g in graphs)
    front = {('C',h,b,a,L) for b,a in product((0,1), repeat=2)}
    assert {v for v in graphs[0] if graphs[0][v]!=graphs[1][v]} == front
    cs = [{v:0 for v in g} for g in graphs]
    for t in range(T+L+2):
        x,y = cs
        assert (x==y) == (t<=T+L)
        assert (Counter(x.values()) == Counter(y.values())) == (t<=T+L)
        assert (x['C',h,0] != x['C',h,1]) == (t>=T)
        for j in range(1,L+1):
            S = {x['C',h,b,a,j] for a,b in product((0,1),repeat=2)}
            assert len(S)==1+(t>=T+j)
        if t == T+L+1:
            assert {v for v in x if x[v]!=y[v]} == front
            assert sum((Counter(x.values()) - Counter(y.values())).values()) == 4
            break
        cs = step(graphs,cs)


if __name__ == '__main__':
    for h in range(2,22):
        check_base(h)
    print('PASS: 20 full base schedules, h=2..21')
    for n in range(81,201):
        check(n)
    print('PASS: n=81..200, 120 simultaneous comparisons; first difference n-66')
