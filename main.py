#!/usr/bin/env python3
"""Futoshiki Blitz solver.

Reads every /input/<id>.in batch and writes /output/<id>.out.
Falls back to stdin -> stdout when no /input/*.in files exist
(or when explicit input/output directories are given as argv[1], argv[2],
which is only used for local testing).

Solver: bitmask-domain CSP, run adaptively in two strengths.
Cheap mode (tried first, under a search-node budget):
  * singleton elimination across row/column peers,
  * arc-consistent bound propagation along the transitive closure of
    '<' inequality edges (longest-chain lower/upper bounds through
    empty cells),
  * hidden-single detection in every row and column,
  * minimum-remaining-values branching, degree tie-break, and
    least-constraining value ordering.
Strong mode (restart if the cheap budget is exhausted, and used
directly once a batch proves hard): additionally Regin all-different
pruning per row/column (maximum bipartite matching + strongly
connected components, cached by the unit's domain tuple).
Pure standard library.
"""

import os
import sys

_STRUCT_CACHE = {}
_ALLDIFF_CACHE = {}
_POPCOUNT = [bin(i).count("1") for i in range(256)]
# _RANGE_MASK[lo][hi]: bitmask of values lo..hi (1-indexed values).
_RANGE_MASK = [[0] * 10 for _ in range(10)]
for _lo in range(1, 10):
    _mask = 0
    for _hi in range(_lo, 10):
        _mask |= 1 << (_hi - 1)
        _RANGE_MASK[_lo][_hi] = _mask


class _BudgetExceeded(Exception):
    pass


def structures(n):
    """Precompute peers / units for an n x n grid (cached per n)."""
    got = _STRUCT_CACHE.get(n)
    if got is not None:
        return got
    m = n * n
    peers = []
    for r in range(n):
        for c in range(n):
            ps = []
            for cc in range(n):
                if cc != c:
                    ps.append(r * n + cc)
            for rr in range(n):
                if rr != r:
                    ps.append(rr * n + c)
            peers.append(tuple(ps))
    units = []
    for r in range(n):
        units.append(tuple(r * n + c for c in range(n)))
    for c in range(n):
        units.append(tuple(r * n + c for r in range(n)))
    got = (m, (1 << n) - 1, peers, units)
    _STRUCT_CACHE[n] = got
    return got


def alldiff_pruned(domains, n):
    """Regin pruning for one unit.

    domains: tuple of n bitmasks. Returns a tuple of pruned bitmasks,
    or None if no perfect matching exists (contradiction).
    """
    if domains in _ALLDIFF_CACHE:
        return _ALLDIFF_CACHE[domains]

    # Maximum bipartite matching cells -> values (Kuhn's algorithm).
    match_val = [-1] * n  # value index -> cell index

    def augment(cell, seen):
        d = domains[cell]
        while d:
            bit = d & -d
            d ^= bit
            v = bit.bit_length() - 1
            if seen[v]:
                continue
            seen[v] = True
            if match_val[v] < 0 or augment(match_val[v], seen):
                match_val[v] = cell
                return True
        return False

    for cell in range(n):
        if not augment(cell, [False] * n):
            _ALLDIFF_CACHE[domains] = None
            return None

    # Digraph on cells 0..n-1 and values n..2n-1: matched edges point
    # value -> cell, all other domain edges point cell -> value. An
    # unmatched edge survives iff its ends share an SCC.
    graph = [[] for _ in range(2 * n)]
    rgraph = [[] for _ in range(2 * n)]
    for cell in range(n):
        d = domains[cell]
        while d:
            bit = d & -d
            d ^= bit
            v = bit.bit_length() - 1
            if match_val[v] == cell:
                graph[n + v].append(cell)
                rgraph[cell].append(n + v)
            else:
                graph[cell].append(n + v)
                rgraph[n + v].append(cell)

    # Kosaraju, iterative.
    visited = [False] * (2 * n)
    order = []
    for start in range(2 * n):
        if visited[start]:
            continue
        stack = [(start, 0)]
        while stack:
            node, idx = stack[-1]
            if idx == 0:
                if visited[node]:
                    stack.pop()
                    continue
                visited[node] = True
            if idx < len(graph[node]):
                stack[-1] = (node, idx + 1)
                nxt = graph[node][idx]
                if not visited[nxt]:
                    stack.append((nxt, 0))
            else:
                order.append(node)
                stack.pop()
    comp = [-1] * (2 * n)
    label = 0
    for start in reversed(order):
        if comp[start] >= 0:
            continue
        stack = [start]
        comp[start] = label
        while stack:
            node = stack.pop()
            for nxt in rgraph[node]:
                if comp[nxt] < 0:
                    comp[nxt] = label
                    stack.append(nxt)
        label += 1

    pruned = []
    for cell in range(n):
        keep = 0
        d = domains[cell]
        while d:
            bit = d & -d
            d ^= bit
            v = bit.bit_length() - 1
            if match_val[v] == cell or comp[cell] == comp[n + v]:
                keep |= bit
        pruned.append(keep)
    result = tuple(pruned)
    if len(_ALLDIFF_CACHE) > 200000:
        _ALLDIFF_CACHE.clear()
    _ALLDIFF_CACHE[domains] = result
    return result


def propagate(dom, queue, n, full, peers, units, succ, pred, strong):
    """Propagate constraints in-place. Return False on contradiction."""
    in_queue = [False] * (n * n)
    stack = []
    for cell in queue:
        if not in_queue[cell]:
            in_queue[cell] = True
            stack.append(cell)

    while True:
        while stack:
            cell = stack.pop()
            in_queue[cell] = False
            d = dom[cell]
            if d == 0:
                return False

            # Singleton: remove the value from all row/column peers.
            if d & (d - 1) == 0:
                for p in peers[cell]:
                    if dom[p] & d:
                        if dom[p] == d:
                            return False
                        dom[p] &= ~d
                        if dom[p] == 0:
                            return False
                        if not in_queue[p]:
                            in_queue[p] = True
                            stack.append(p)

            # Inequality bounds (succ/pred are transitive closures).
            # cell < s  ->  s must exceed min(cell)
            if succ[cell]:
                low_bit = d & -d
                allowed_succ = full ^ ((low_bit << 1) - 1)
                for s in succ[cell]:
                    nd = dom[s] & allowed_succ
                    if nd != dom[s]:
                        if nd == 0:
                            return False
                        dom[s] = nd
                        if not in_queue[s]:
                            in_queue[s] = True
                            stack.append(s)
            # p < cell  ->  p must be below max(cell)
            if pred[cell]:
                max_bit = 1 << (d.bit_length() - 1)
                allowed_pred = max_bit - 1
                for p in pred[cell]:
                    nd = dom[p] & allowed_pred
                    if nd != dom[p]:
                        if nd == 0:
                            return False
                        dom[p] = nd
                        if not in_queue[p]:
                            in_queue[p] = True
                            stack.append(p)

        # Hidden singles in every row / column (cheap first pass).
        changed = False
        for unit in units:
            once = 0
            twice = 0
            for cell in unit:
                d = dom[cell]
                twice |= once & d
                once |= d
            if once != full:
                return False
            singles = once & ~twice
            if singles:
                for cell in unit:
                    d = dom[cell]
                    hit = d & singles
                    if hit and d != hit:
                        if hit & (hit - 1):
                            return False  # two forced values in one cell
                        dom[cell] = hit
                        changed = True
                        if not in_queue[cell]:
                            in_queue[cell] = True
                            stack.append(cell)
        if changed:
            continue
        if not strong:
            return True

        # Regin all-different pruning (strong mode only, once cheap
        # propagation stalls). Units with <3 open cells are already
        # exact under singleton + hidden-single rules.
        for unit in units:
            open_cells = 0
            for cell in unit:
                d = dom[cell]
                if d & (d - 1):
                    open_cells += 1
            if open_cells < 3:
                continue
            key = tuple(dom[cell] for cell in unit)
            pruned = alldiff_pruned(key, n)
            if pruned is None:
                return False
            for cell, nd in zip(unit, pruned):
                if nd != dom[cell]:
                    if nd == 0:
                        return False
                    dom[cell] = nd
                    changed = True
                    if not in_queue[cell]:
                        in_queue[cell] = True
                        stack.append(cell)
        if not changed:
            return True


def search(dom, queue, ctx):
    n, full, peers, units, succ, pred, degree, state = ctx
    state[0] += 1
    if state[0] > state[1]:
        raise _BudgetExceeded
    if not propagate(dom, queue, n, full, peers, units, succ, pred,
                     state[2]):
        return None
    # MRV with degree tie-break.
    best = -1
    best_key = None
    best_dom = 0
    popcount = _POPCOUNT
    for cell, d in enumerate(dom):
        size = popcount[d]
        if size > 1:
            key = (size, -degree[cell])
            if best_key is None or key < best_key:
                best_key = key
                best = cell
                best_dom = d
    if best < 0:
        return dom
    # Least-constraining value first: fewest peers still allowing it.
    bits = []
    d = best_dom
    while d:
        bit = d & -d
        d ^= bit
        score = 0
        for p in peers[best]:
            if dom[p] & bit:
                score += 1
        bits.append((score, bit))
    bits.sort()
    for _, bit in bits:
        child = dom[:]
        child[best] = bit
        solved = search(child, (best,), ctx)
        if solved is not None:
            return solved
    return None


def solve_puzzle(n, grid, ineqs, batch):
    m, full, peers, units = structures(n)
    succ_direct = [[] for _ in range(m)]
    pred_direct = [[] for _ in range(m)]
    for a, b in ineqs:  # a < b
        succ_direct[a].append(b)
        pred_direct[b].append(a)

    # Transitive closure of the inequality DAG (chains are at most
    # n-1 edges long in any satisfiable puzzle, so this stays small).
    def closure(adj):
        out = []
        for start in range(m):
            seen = set()
            stack = list(adj[start])
            while stack:
                node = stack.pop()
                if node not in seen:
                    seen.add(node)
                    stack.extend(adj[node])
            out.append(tuple(sorted(seen)))
        return out

    succ = closure(succ_direct)
    pred = closure(pred_direct)
    degree = [len(succ[c]) + len(pred[c]) for c in range(m)]

    # Static chain bounds: longest '<' chain ending / starting at a cell
    # gives a hard lower / upper bound even before any value is placed.
    lo = [1] * m
    hi = [n] * m
    for _ in range(m):
        moved = False
        for a, b in ineqs:
            if lo[b] < lo[a] + 1:
                lo[b] = lo[a] + 1
                moved = True
            if hi[a] > hi[b] - 1:
                hi[a] = hi[b] - 1
                moved = True
        if not moved:
            break

    # Values already given in each row / column, removed up front from
    # every empty cell's initial domain.
    row_given = [0] * n
    col_given = [0] * n
    for cell, v in enumerate(grid):
        if v:
            bit = 1 << (v - 1)
            row_given[cell // n] |= bit
            col_given[cell % n] |= bit
    base_dom = []
    for cell in range(m):
        v = grid[cell]
        if v:
            base_dom.append(1 << (v - 1))
        else:
            mask = _RANGE_MASK[lo[cell]][hi[cell]]
            mask &= ~row_given[cell // n]
            mask &= ~col_given[cell % n]
            base_dom.append(mask & full)

    # Adaptive strength: cheap mode under a node budget first; on
    # exhaustion restart strong. A batch that keeps exhausting the
    # budget goes straight to strong mode for its remaining puzzles.
    hits = batch[0]
    if hits >= 2:
        attempts = [(1 << 62, True)]
    elif hits == 1:
        attempts = [(60, False), (1 << 62, True)]
    else:
        attempts = [(300, False), (1 << 62, True)]
    solved = None
    for limit, strong in attempts:
        state = [0, limit, strong]  # nodes used, node limit, strong?
        ctx = (n, full, peers, units, succ, pred, degree, state)
        try:
            solved = search(base_dom[:], range(m), ctx)
            break
        except _BudgetExceeded:
            batch[0] += 1
            solved = None
    if solved is None:
        # Specification guarantees a unique solution; emit givens as-is
        # rather than crashing the whole batch if that ever breaks.
        return grid
    return [d.bit_length() for d in solved]


def solve_batch(data):
    nums = list(map(int, data.split()))
    if not nums:
        return ""
    pos = 1
    t = nums[0]
    batch = [0]  # cheap-mode budget exhaustions in this batch
    out_lines = []
    for _ in range(t):
        n = nums[pos]
        k = nums[pos + 1]
        pos += 2
        m = n * n
        grid = nums[pos:pos + m]
        pos += m
        ineqs = []
        for _ in range(k):
            r1, c1, r2, c2 = nums[pos:pos + 4]
            pos += 4
            ineqs.append((r1 * n + c1, r2 * n + c2))
        sol = solve_puzzle(n, grid, ineqs, batch)
        for r in range(n):
            out_lines.append(" ".join(map(str, sol[r * n:(r + 1) * n])))
    return "\n".join(out_lines) + ("\n" if out_lines else "")


def main(argv):
    if len(argv) >= 3:
        in_dir, out_dir = argv[1], argv[2]
    else:
        in_dir = os.environ.get("FUTOSHIKI_INPUT_DIR", "/input")
        out_dir = os.environ.get("FUTOSHIKI_OUTPUT_DIR", "/output")
    names = []
    try:
        names = sorted(f for f in os.listdir(in_dir) if f.endswith(".in"))
    except OSError:
        names = []
    if not names:
        sys.stdout.write(solve_batch(sys.stdin.buffer.read()))
        return 0
    os.makedirs(out_dir, exist_ok=True)
    for name in names:
        with open(os.path.join(in_dir, name), "rb") as fh:
            result = solve_batch(fh.read())
        out_path = os.path.join(out_dir, name[:-3] + ".out")
        fd = os.open(out_path, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o644)
        try:
            os.write(fd, result.encode())
        finally:
            os.close(fd)
        os.chmod(out_path, 0o644)
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
