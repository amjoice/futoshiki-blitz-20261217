import os
import sys

# Futoshiki solver: bitmask domains, queue-driven propagation
# (singleton elimination, inequality bounds, hidden singles), MRV branching.

_STRUCT = {}
_POP = [bin(i).count("1") for i in range(256)]
_LO = [0] * 256
_HI = [0] * 256
for _i in range(1, 256):
    _LO[_i] = (_i & -_i).bit_length()
    _HI[_i] = _i.bit_length()
_KEEP_GT = [0xFF ^ ((1 << v) - 1) for v in range(9)]
_KEEP_LT = [(1 << (v - 1)) - 1 if v else 0 for v in range(9)]
_STR = [""] * 256
for _v in range(1, 9):
    _STR[1 << (_v - 1)] = str(_v)


def structures(n):
    s = _STRUCT.get(n)
    if s is not None:
        return s
    peers = []
    for r in range(n):
        for c in range(n):
            p = [r * n + cc for cc in range(n) if cc != c]
            p += [rr * n + c for rr in range(n) if rr != r]
            peers.append(tuple(p))
    units = []
    for r in range(n):
        units.append(tuple(r * n + c for c in range(n)))
    for c in range(n):
        units.append(tuple(r * n + c for r in range(n)))
    cell_units = tuple((r, n + c) for r in range(n) for c in range(n))
    s = (tuple(peers), tuple(units), cell_units)
    _STRUCT[n] = s
    return s


def solve(n, givens, ineqs):
    peers, units, cell_units = structures(n)
    m = n * n
    full = (1 << n) - 1
    greater = [[] for _ in range(m)]  # greater[a] = cells that must exceed a
    smaller = [[] for _ in range(m)]  # smaller[b] = cells that must be below b
    degree = [0] * m
    indeg = [0] * m
    for a, b in ineqs:
        greater[a].append(b)
        smaller[b].append(a)
        degree[a] += 1
        degree[b] += 1
        indeg[b] += 1
    greater = [tuple(x) for x in greater]
    smaller = [tuple(x) for x in smaller]

    # Longest inequality chains bound every cell before search starts:
    # a cell with a chain of L smaller cells below it is at least L+1, and
    # symmetrically from above. With those bounds baked in, only givens
    # (and cells the chains force) need to enter the initial queue.
    down = [0] * m
    up = [0] * m
    topo = [i for i in range(m) if indeg[i] == 0]
    for a in topo:
        da = down[a] + 1
        for b in greater[a]:
            if da > down[b]:
                down[b] = da
            indeg[b] -= 1
            if indeg[b] == 0:
                topo.append(b)
    for b in reversed(topo):
        ub = up[b] + 1
        for a in smaller[b]:
            if ub > up[a]:
                up[a] = ub
    dom0 = []
    for i in range(m):
        g = givens[i]
        if g:
            dom0.append(g)
        else:
            lo = down[i] + 1
            hi = n - up[i]
            dom0.append(((1 << hi) - 1) ^ ((1 << (lo - 1)) - 1))

    # Propagation state is passed around explicitly so branching can copy it.
    # prev[i] = domain of i before its first unprocessed shrink (0 = initial).
    def propagate(dom, prev, queue, inq, uqueue, uinq, peers=peers, units=units, cell_units=cell_units, greater=greater, smaller=smaller, n=n, full=full, lo_t=_LO, hi_t=_HI, keep_gt=_KEEP_GT, keep_lt=_KEEP_LT):
        while queue or uqueue:
            while queue:
                i = queue.pop()
                inq[i] = 0
                d = dom[i]
                old = prev[i]
                prev[i] = d
                if d == 0:
                    return False
                # Singleton: remove its value from row/column peers.
                if d & (d - 1) == 0 and old != d:
                    bit = d
                    for p in peers[i]:
                        pd = dom[p]
                        if pd & bit:
                            nd = pd ^ bit
                            if nd == 0:
                                return False
                            if not inq[p]:
                                prev[p] = pd
                                inq[p] = 1
                                queue.append(p)
                            dom[p] = nd
                            ru, cu = cell_units[p]
                            if not uinq[ru]:
                                uinq[ru] = 1
                                uqueue.append(ru)
                            if not uinq[cu]:
                                uinq[cu] = 1
                                uqueue.append(cu)
                # Inequality bounds from this cell's extremes.
                # min rose (or initial): greater neighbours must exceed min.
                if old == 0 or lo_t[old] != lo_t[d]:
                    keep = keep_gt[lo_t[d]] & full  # values > min
                    for p in greater[i]:
                        pd = dom[p]
                        nd = pd & keep
                        if nd != pd:
                            if nd == 0:
                                return False
                            if not inq[p]:
                                prev[p] = pd
                                inq[p] = 1
                                queue.append(p)
                            dom[p] = nd
                            ru, cu = cell_units[p]
                            if not uinq[ru]:
                                uinq[ru] = 1
                                uqueue.append(ru)
                            if not uinq[cu]:
                                uinq[cu] = 1
                                uqueue.append(cu)
                # max fell (or initial): smaller neighbours must be below max.
                if old == 0 or hi_t[old] != hi_t[d]:
                    keep = keep_lt[hi_t[d]]  # values < max
                    for p in smaller[i]:
                        pd = dom[p]
                        nd = pd & keep
                        if nd != pd:
                            if nd == 0:
                                return False
                            if not inq[p]:
                                prev[p] = pd
                                inq[p] = 1
                                queue.append(p)
                            dom[p] = nd
                            ru, cu = cell_units[p]
                            if not uinq[ru]:
                                uinq[ru] = 1
                                uqueue.append(ru)
                            if not uinq[cu]:
                                uinq[cu] = 1
                                uqueue.append(cu)
            if uqueue:
                u = uqueue.pop()
                uinq[u] = 0
                unit = units[u]
                once = 0
                twice = 0
                for i in unit:
                    d = dom[i]
                    twice |= once & d
                    once |= d
                if once != full:
                    return False
                hidden = once & ~twice
                if hidden:
                    for i in unit:
                        d = dom[i]
                        h = d & hidden
                        if h and h != d:
                            # A value that fits only here: this cell is it.
                            # (h is a single bit when the unit is consistent;
                            # two such values in one cell means contradiction.)
                            if h & (h - 1):
                                return False
                            if not inq[i]:
                                prev[i] = d
                                inq[i] = 1
                                queue.append(i)
                            dom[i] = h
        return True

    def search(dom, m=m, n=n, degree=degree, cell_units=cell_units, pop=_POP, peers=peers):
        # Pick the unresolved cell with fewest candidates (MRV),
        # breaking ties toward the most inequality-constrained cell.
        best = -1
        best_size = n + 1
        best_deg = -1
        for i in range(m):
            d = dom[i]
            sz = pop[d]
            if 1 < sz < best_size or (sz == best_size and degree[i] > best_deg):
                best = i
                best_size = sz
                best_deg = degree[i]
                if sz == 2 and degree[i] >= 3:
                    break
        if best < 0:
            return dom
        d = dom[best]
        ru, cu = cell_units[best]
        # Least-constraining value first: the candidate that appears in
        # fewest peer domains is tried before the others.
        vals = []
        dd = d
        while dd:
            bit = dd & -dd
            dd ^= bit
            cnt = 0
            for p in peers[best]:
                if dom[p] & bit:
                    cnt += 1
            vals.append((cnt, bit))
        vals.sort()
        for _, bit in vals:
            child = dom[:]
            child[best] = bit
            prev = dom[:]
            inq = bytearray(m)
            inq[best] = 1
            uinq = bytearray(2 * n)
            uinq[ru] = 1
            uinq[cu] = 1
            uqueue = [ru, cu]
            if propagate(child, prev, [best], inq, uqueue, uinq):
                got = search(child)
                if got is not None:
                    return got
        return None

    prev = [0] * m
    inq = bytearray(m)
    queue = [i for i in range(m)
             if givens[i] or dom0[i] & (dom0[i] - 1) == 0]
    for i in queue:
        inq[i] = 1
    uinq = bytearray(2 * n)
    uqueue = list(range(2 * n))
    for u in uqueue:
        uinq[u] = 1
    dom = dom0[:]
    if not propagate(dom, prev, queue, inq, uqueue, uinq):
        return None
    return search(dom)


def main():
    inp = os.environ.get("MAKEFUN_INPUT_DIR", "/input")
    outp = os.environ.get("MAKEFUN_OUTPUT_DIR", "/output")
    try:
        names = [x for x in os.listdir(inp) if x.endswith(".in")]
    except OSError:
        names = []
    if names:
        name = sorted(names)[0]
        with open(os.path.join(inp, name), "rb") as f:
            data = f.read()
    else:
        # Local use: read stdin, write stdout.
        data = sys.stdin.buffer.read()
        name = None
    nums = list(map(int, data.split()))
    if not nums:
        return
    t = nums[0]
    pos = 1
    out_lines = []
    for _ in range(t):
        n = nums[pos]
        k = nums[pos + 1]
        pos += 2
        givens = [1 << (v - 1) if v else 0
                  for v in nums[pos:pos + n * n]]
        pos += n * n
        ineqs = [(nums[i] * n + nums[i + 1], nums[i + 2] * n + nums[i + 3])
                 for i in range(pos, pos + 4 * k, 4)]
        pos += 4 * k
        sol = solve(n, givens, ineqs)
        for r in range(n):
            row = sol[r * n:(r + 1) * n]
            out_lines.append(" ".join(_STR[d] for d in row))
    text = "\n".join(out_lines) + "\n"
    if name is None:
        sys.stdout.write(text)
    else:
        os.makedirs(outp, exist_ok=True)
        with open(os.path.join(outp, name[:-3] + ".out"), "w") as f:
            f.write(text)


if __name__ == "__main__":
    main()
