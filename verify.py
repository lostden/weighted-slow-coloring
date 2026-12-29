"""Independent checks of the weighted game. Python 3.10+, standard library.

Default: every labeled graph through five vertices with binary weights,
plus the canonical weighting and one nonuniform test per graph.
Optional --atlas adds graph atlas checks through seven vertices (python-igraph).
"""
from itertools import combinations, product
from argparse import ArgumentParser


def subsets(a):
    current = a
    while current:
        yield current
        current = (current-1) & a


def bits(s):
    while s:
        t = s & -s
        yield t.bit_length()-1
        s -= t


def sums(w, count):
    a = [0]*count
    for i in range(1, count):
        j = i & -i
        a[i] = a[i-j]+w[j.bit_length()-1]
    return a


def full_table(n, edges):
    neighborhoods = [0]*n
    for i, j in edges:
        neighborhoods[i] |= 1 << j
        neighborhoods[j] |= 1 << i
    count = 1 << n
    subsets_of = [tuple(subsets(x)) for x in range(count)]
    free = [all(not neighborhoods[i] & x for i in bits(x)) for x in range(count)]
    choices = [tuple(y for y in subsets_of[x] if free[y]) for x in range(count)]
    # For each vertex record all nonempty independent sets in its neighborhood.
    stars = [choices[m] for m in neighborhoods]
    rule = tuple(max([1]+[a.bit_count()-1 for a in fam]) for fam in stars)

    # Separately detect the three forbidden configurations. Pick a center and
    # independent triple, then try each possible fifth vertex.
    good = True
    for v, adj in enumerate(neighborhoods):
        for triple in combinations(bits(adj), 3):
            T = sum(1 << i for i in triple)
            if not free[T]:
                continue
            for u in range(n):
                if u != v and (adj >> u) & 1 == 0 and (neighborhoods[u] & T):
                    good = False
    return count, subsets_of, choices, stars, rule, good


def solve(info, weights):
    count, subsets_of, choices, stars, rule, good = info
    W = sums(weights, count)
    # Maximum cost of a set of leaves with one vertex omitted.
    d = tuple(max([weights[v]] + [W[L] - min(weights[i] for i in bits(L))
                                    for L in stars[v]]) for v in range(len(weights)))
    D = sums(d, count)
    game = [0]*count
    offline = [0]*count
    budget = [0]*count
    for S in range(1, count):
        game[S] = max(min(W[M ^ I] + game[S ^ I] for I in choices[M])
                      for M in subsets_of[S])
        offline[S] = min(W[S ^ I]+offline[S ^ I] for I in choices[S])
        budget[S] = min(D[S ^ I]+budget[S ^ I] for I in choices[S])
        if not offline[S] <= game[S] <= budget[S]:
            raise AssertionError((S, weights, offline[S], game[S], budget[S]))
    hereditary = game == offline
    if hereditary != (d == weights):
        raise AssertionError(('star test', weights, d, game, offline))
    if weights == rule and good != hereditary:
        raise AssertionError(('existence', weights, good, hereditary))
    if hereditary and (not good or any(x < y for x, y in zip(weights, rule))):
        raise AssertionError(('least weights', weights, rule, good))


def check(n, edges, binary):
    info = full_table(n, edges)
    cases = {info[-2], (1,)*n, tuple(range(1, n+1))}
    if binary:
        cases.update(product((1, 2), repeat=n))
    for w in sorted(cases):
        try:
            solve(info, w)
        except AssertionError as exc:
            raise AssertionError((n, edges, w, str(exc))) from exc
    return int(info[-1]), len(cases)


def run(atlas):
    print('vertices | graphs | feasible graphs | tests')
    totals = [0, 0, 0]
    for n in range(6):
        pairs = list(combinations(range(n), 2))
        a = b = c = 0
        for code in range(1 << len(pairs)):
            e = [pairs[i] for i in bits(code)]
            good, runs = check(n, e, True)
            a += 1
            b += good
            c += runs
        print(n, a, b, c, sep=' | ', flush=True)
        totals = [x+y for x, y in zip(totals, (a, b, c))]
    print('labeled totals', *totals, sep=' | ', flush=True)
    if atlas:
        import igraph as ig
        print('Checking the graph atlas with igraph', ig.__version__)
        totals = [0, 0, 0]
        for i in range(1253):
            g = ig.Graph.Atlas(i)
            good, runs = check(g.vcount(), g.get_edgelist(), False)
            totals = [x+y for x, y in zip(totals, (1, good, runs))]
        print('atlas totals', *totals, sep=' | ', flush=True)


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--atlas', action='store_true')
    run(parser.parse_args().atlas)
