#!/usr/bin/env python3
"""
Test whether a single interval [L, R] with R >= c*L (c > 2, or c = 2)
admits a 3-AP-free linear order satisfying the forced precedence edges
   2x - s  prec  x   for all s in S_small and x in [L, R] with 2x - s in [L, R].

If UNSAT for a fixed finite guard set S_small = {p, q} (ANY two elements p < q!),
then NO omega-permutable set S can contain arbitrarily large intervals [L_k, R_k]
with R_k / L_k >= c! (Wait: check R_k >= 2*L_k + delta, or even [L, 2L + M]!)
"""

import shutil, subprocess, tempfile, os

HAS_KISSAT = shutil.which("kissat") is not None
HAS_CADICAL = shutil.which("cadical") is not None
print(f"Solvers available: kissat={HAS_KISSAT}, cadical={HAS_CADICAL}")

def check_sat_backtrack(lo, hi, guards, max_nodes=200000, verbose=False):
    vals = list(range(lo, hi + 1))
    n = len(vals)
    idx_of = {v: i for i, v in enumerate(vals)}
    must_before = [set() for _ in range(n)]
    edges = []
    for p in guards:
        for i, x in enumerate(vals):
            z = 2 * x - p
            if z in idx_of and z > x:
                j = idx_of[z]
                if j not in must_before[i]:
                    must_before[i].add(j)
                    edges.append((vals[j], vals[i]))
    # Check cycles in must_before first!
    indeg = [len(s) for s in must_before]
    # Also compute transitive closure of must_before using bitmasks
    adj = [0] * n
    for i in range(n):
        for j in must_before[i]:
            adj[i] |= (1 << j)
    # Wait: if (a, b, c) is a 3-AP in vals with a < b < c:
    #   b cannot be strictly between a and c.
    #   If c is known to precede b (or b follows c), then a MUST precede b? No:
    #   (c -> b) forces (a -> b) OR (b -> a) is ok? Wait: if c < b < a is forbidden, then c -> b forces NOT (b -> a), i.e., a -> b!
    #   If a -> b, then c -> b is forced!
    #   Let's do unit propagation on the partial order (bitmask matrix prec[u] = set of v with u < v)!
    by_mid = [[] for _ in range(n)]
    aps = []
    for i in range(n):
        for j in range(i + 1, n):
            z = 2 * vals[j] - vals[i]
            if z in idx_of:
                k = idx_of[z]
                aps.append((i, j, k))
                by_mid[j].append((i, k))

    def propagate(gt):
        """gt[u] is bitmask of v such that v must precede u (v prec u).
        Returns False if contradiction (cycle), True otherwise."""
        changed = True
        while changed:
            changed = False
            # Transitivity
            for u in range(n):
                g = gt[u]
                if g & (1 << u):
                    return False
                # add gt[v] for all v in g
                tmp = g
                while tmp:
                    lsb = tmp & -tmp
                    v = lsb.bit_length() - 1
                    tmp ^= lsb
                    ng = g | gt[v]
                    if ng != g:
                        gt[u] = g = ng
                        changed = True
                        if g & (1 << u):
                            return False
            # AP propagation: for (a, b, c) with a < b < c:
            #   a prec b  =>  c prec b
            #   c prec b  =>  a prec b
            #   b prec a  =>  b prec c
            #   b prec c  =>  b prec a
            for a, b, c in aps:
                if (gt[b] >> a) & 1:
                    if not ((gt[b] >> c) & 1):
                        gt[b] |= (1 << c)
                        changed = True
                elif (gt[b] >> c) & 1:
                    gt[b] |= (1 << a)
                    changed = True
                if (gt[a] >> b) & 1:
                    if not ((gt[c] >> b) & 1):
                        gt[c] |= (1 << b)
                        changed = True
                elif (gt[c] >> b) & 1:
                    gt[a] |= (1 << b)
                    changed = True
                # Check direct contradiction
                if ((gt[b] >> a) & 1) and ((gt[a] >> b) & 1):
                    return False
                if ((gt[b] >> c) & 1) and ((gt[c] >> b) & 1):
                    return False
        return True

    gt0 = list(adj)
    if not propagate(gt0):
        return "UNSAT_PROP", 0, len(aps), len(edges), None

    nodes = 0
    def solve(gt):
        nonlocal nodes
        nodes += 1
        if nodes > max_nodes:
            return "TIMEOUT"
        # Pick an undecided pair (u, v) — prefer pairs inside APs or highest degree
        best = None
        for u in range(n):
            decided = gt[u] | (1 << u)
            for v in range(u + 1, n):
                if not ((decided >> v) & 1) and not ((gt[v] >> u) & 1):
                    best = (u, v)
                    break
            if best is not None:
                break
        if best is None:
            return gt
        u, v = best
        # Try u prec v
        g1 = list(gt)
        g1[v] |= (1 << u)
        if propagate(g1):
            r = solve(g1)
            if r != "UNSAT":
                return r
        # Try v prec u
        g2 = list(gt)
        g2[u] |= (1 << v)
        if propagate(g2):
            r = solve(g2)
            if r != "UNSAT":
                return r
        return "UNSAT"

    res = solve(gt0)
    if isinstance(res, list):
        order = sorted(range(n), key=lambda u: bin(res[u]).count("1"))
        return "SAT", nodes, len(aps), len(edges), [vals[u] for u in order]
    return res, nodes, len(aps), len(edges), None

print("=== A. Interval [L, R] with ratio > 2 and TWO guards {p, p+1} ===")
for guards in [[1, 2], [2, 3], [1, 3], [1, 4], [10, 11], [10, 12]]:
    print(f"\nGuards = {guards}")
    for L, R in [(20, 44), (20, 46), (20, 50), (30, 66), (30, 75), (40, 88), (40, 90), (50, 110)]:
        if max(guards) >= L:
            continue
        status, nodes, naps, nedges, order = check_sat_backtrack(L, R, guards, max_nodes=20000)
        print(f"  [{L:2d}, {R:3d}] (ratio {R/L:.2f}, n={R-L+1:2d}, edges={nedges:2d}): {status:10s} (nodes={nodes})")

print("\n=== B. Check EXACT threshold R for [L, R] with guards = [1, 2] ===")
for L in [10, 12, 15, 20, 25, 30]:
    # Minimum R where UNSAT occurs
    results = []
    for R in range(2 * L - 2, 2 * L + 10):
        status, nodes, naps, nedges, order = check_sat_backtrack(L, R, [1, 2], max_nodes=10000)
        if status.startswith("UNSAT"):
            results.append(f"{R}:{status[0:7]}")
            break
        elif status == "TIMEOUT":
            results.append(f"{R}:TO")
        else:
            results.append(f"{R}:SAT")
    print(f"  L={L:2d}: " + ", ".join(results))
    # Print a SAT/UNSAT witness on L=10!

print("\n=== C. Inspect the exact unit-propagation contradiction on [L, R] with guards = [p, p+1]!! ===")
for p in [1, 2, 3, 5, 10]:
    for delta in range(2, 12):
        L = 20
        R = 2 * L + delta
        status, nodes, naps, nedges, _ = check_sat_backtrack(L, R, [p, p + 1], max_nodes=5000)
        if status == "UNSAT_PROP":
            print(f"  p={p:2d}, [{L}, {R}] (2L+{delta}): UNSAT BY PURE UNIT PROPAGATION!! (edges={nedges})")
            break
        elif status == "UNSAT":
            print(f"  p={p:2d}, [{L}, {R}] (2L+{delta}): UNSAT (nodes={nodes}, edges={nedges})")
            break
