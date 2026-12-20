#!/usr/bin/env python3
"""
Stage 1 exploration for Erdos Problem #197:
Can N be partitioned into two sets A, B, each admitting an omega-permutation
avoiding monotone 3-term arithmetic progressions?

Checks:
1. Track A: Thue-Morse, Rudin-Shapiro, geometric block partitions (r in (1, 4]),
   and modified dyadic partitions via reflection/record-max laws + SAT/backtracking.
2. Track B: Analytical + computational verification of obstruction laws:
   - Exact Record-Maximum Reflection Law: for every record max M = f(t),
     2M - P_t subset N \ S.
   - 2S subset S / scale-invariance obstruction (kills Thue-Morse in 3 lines!).
   - Density / Banach density bound: d_bar(S) + d_under*(S) <= 1.
   - Geometric block ratio analysis for r in (1, 4].
"""

from collections import deque
import math

# ---------------------------------------------------------------------------
# 1. Track A: Thue-Morse and Rudin-Shapiro checks
# ---------------------------------------------------------------------------
def tm_color(n):
    return bin(n).count("1") & 1

def rs_color(n):
    # Rudin-Shapiro: parity of overlapping '11' substrings in binary
    s = bin(n)[2:]
    cnt = sum(1 for i in range(len(s) - 1) if s[i] == "1" and s[i + 1] == "1")
    return cnt & 1

print("=== 1. Thue-Morse (TM) ===")
# Check 0, M, 2M obstruction for TM
violations_tm0 = sum(1 for M in range(1, 500) if tm_color(M) == 0 and tm_color(2 * M) != 0)
print(f"TM: 0 in A, count of M in A (1..499) with 2M not in A: {violations_tm0} (0 => 0,M,2M always in A!)")
# Check B (color 1): smallest element is 1. Does 2M-1 land in B for large M?
b_hits = [M for M in range(2, 200) if tm_color(M) == 1 and tm_color(2 * M - 1) == 0]
print(f"TM B (color 1): count of M in B (2..199) with 2M-1 in A (valid record max candidate w.r.t. a=1): {len(b_hits)}")
# Now check against {1, 2} or {1, 2, 4} in B:
for L in [2, 4, 8, 16, 32]:
    prefix_B = [a for a in range(L + 1) if tm_color(a) == 1]
    cands = [M for M in range(L + 1, 2000) if tm_color(M) == 1 and all(tm_color(2 * M - a) == 0 for a in prefix_B)]
    print(f"  TM B prefix <= {L} (size {len(prefix_B)}): record-max candidates M in ({L}, 2000): {len(cands)} (sample: {cands[:10]})")

print("\n=== 2. Rudin-Shapiro (RS) ===")
violations_rs0 = sum(1 for M in range(1, 500) if rs_color(M) == 0 and rs_color(2 * M) != 0)
print(f"RS: 0 in A, count of M in A (1..499) with 2M not in A: {violations_rs0} (0 => 0,M,2M always in A!)")
# Check RS B (color 1):
for L in [4, 8, 16, 32]:
    prefix_B = [a for a in range(L + 1) if rs_color(a) == 1]
    cands = [M for M in range(L + 1, 5000) if rs_color(M) == 1 and all(rs_color(2 * M - a) == 0 for a in prefix_B)]
    print(f"  RS B prefix <= {L} (size {len(prefix_B)}): record-max candidates M in ({L}, 5000): {len(cands)} (sample: {cands[:10]})")

# ---------------------------------------------------------------------------
# 2. Track B: Geometric block partitions I_m = [floor(r^m), floor(r^(m+1)))
# ---------------------------------------------------------------------------
print("\n=== 3. Geometric block partitions: I_m = [floor(r^m), floor(r^(m+1))) ===")
print("A = union of even m, B = union of odd m. Check fraction of elements M in I_{2k}")
print("that have 2M - a in A (so CANNOT be record max once a is placed!) for a = min(A).")
for r in [1.2, 1.3, 1.5, 1.61803398875, 1.75, 1.9, 2.0, 2.5, 3.0, 4.0]:
    def block_of(n, r=r):
        if n < 1:
            return -1
        m = int(math.floor(math.log(n) / math.log(r)))
        while math.floor(r ** (m + 1)) <= n:
            m += 1
        while m > 0 and n < math.floor(r ** m):
            m -= 1
        return m
    # Take a large even block m = 2k with r^{2k} ~ 10000
    k = max(2, int(round(math.log(5000) / (2 * math.log(r)))))
    m = 2 * k
    lo = math.floor(r ** m)
    hi = math.floor(r ** (m + 1)) - 1
    if hi <= lo:
        continue
    a0 = 1  # in I_0 subset A
    blocked = sum(1 for M in range(lo, hi + 1) if block_of(2 * M - a0) % 2 == 0)
    # Also check with ALL small a in A (say a <= 100)
    small_A = [a for a in range(1, min(100, lo)) if block_of(a) % 2 == 0]
    blocked_all = sum(1 for M in range(lo, hi + 1) if any(block_of(2 * M - a) % 2 == 0 for a in small_A))
    # What is the upper density of A?
    # For geometric ratio r, max density at end of even block is (r - 1)/(r^2 - 1) + ... = r/(r+1)
    d_max = r / (r + 1)
    d_min = 1 / (r + 1)
    # Exact check of Corollary 6 (record max v has <= |S^c cap (v, 2v)| smaller placed):
    # At the top of an even block, |S^c cap (v, 2v)| / v = ?
    print(f"  r={r:6.3f} | I_{m}=[{lo},{hi}] (len {hi-lo+1}) | blocked by a=1: {blocked}/{hi-lo+1} ({blocked/(hi-lo+1):.2%}) | by small A: {blocked_all/(hi-lo+1):.2%} | d_max={d_max:.3f}")

# ---------------------------------------------------------------------------
# 3. Check asymptotic density of geometric block partition A:
#    For a geometric block partition I_m = [r^m, r^{m+1}), what is the EXACT
#    fraction of I_{2k} whose elements M can EVER be valid record maxima once
#    A cap [1, L] is placed?
# ---------------------------------------------------------------------------
print("\n=== 4. Exact record-max escape window for geometric blocks r > 2 ===")
for r in [2.0, 2.5, 3.0, 4.0]:
    # A cap (r^{2k-2}, r^{2k-1}] has elements up to r^{2k-1}.
    # For M in (r^{2k}, r^{2k+1}] to be a record max after I_{2k-2} is placed:
    # we need 2M - a in (r^{2k+1}, r^{2k+2}] for ALL a in I_{2k-2}.
    # Since a >= r^{2k-2} and a <= r^{2k-1}:
    #   2M - r^{2k-1} > r^{2k+1}  <=>  M > (r^{2k+1} + r^{2k-1}) / 2 = r^{2k} * (r + 1/r) / 2
    #   2M - r^{2k-2} <= r^{2k+2} <=>  M <= r^{2k} * (r^2 + 1/r^2) / 2
    # Notice: for ANY r > 2, (r + 1/r)/2 > 1, so the BOTTOM sliver (r^{2k}, r^{2k}*(r+1/r)/2]
    # hits I_{2k} ITSELF when paired with I_{2k-2}!
    # And for a = 1 (small!), 2M - 1 > r^{2k+1} <=> M > r^{2k+1} / 2 = r^{2k} * (r/2)!
    # WHOA!! CHECK (r/2) vs r!!
    # Wait: M <= r^{2k+1}, so if r > 2, M in (r^{2k}, r^{2k+1} * 1/2] has 2M - 1 <= r^{2k+1},
    # i.e., LANDS IN I_{2k} (TEAM A)!!
    frac_killed_by_1 = (r / 2 - 1) / (r - 1)
    # Wait: at the TOP end of I_{2k}, M = r^{2k+1} gives 2M - 1 = 2 r^{2k+1} - 1 <= r^{2k+2} (since 2 < r).
    # What about for r = 3: bottom fraction [1, 1.5] out of [1, 3] = 25% killed by a=1!
    # What about for r = 2: r/2 = 1, so [1, 1] has length 0!
    print(f"  r={r:4.1f}: once a=1 is placed, M in (r^2k, {r/2:.2f}*r^2k] has 2M-1 in I_2k (A)! Fraction of I_2k: {frac_killed_by_1:.2%}")
    print(f"          Wait: M in ({r/2:.2f}*r^2k, {r:.2f}*r^2k] has 2M-a in I_{{2k+1}} (B) for ALL a <= {(r-2)*1.0}.. actually a < 2M - r^{{2k+1}}")

# ---------------------------------------------------------------------------
# 4. Check Beatty / Sturmian / pure-periodic / automatic sets
# ---------------------------------------------------------------------------
print("\n=== 5. Periodic / Beatty / Sturmian / Double-free quick sanity check ===")
# Beatty B(alpha) = {floor(n*alpha) : n >= 1}, complement is B(beta) with 1/alpha + 1/beta = 1.
# Both have uniform Banach density 1/alpha and 1/beta.
# Since 1/alpha + 1/beta = 1 and both are <= 1/2, we need alpha = beta = 2 (rational!).
# For alpha = 2, A = even numbers, B = odd numbers: BOTH contain infinite APs (2,4,6,... and 1,3,5,...).
print("Beatty complement pair: uniform densities 1/alpha, 1/beta summing to 1 => both <= 1/2 iff alpha=beta=2 (periodic => fails!)")

# Check alternating linear/polynomial blocks: I_m = [f(m), f(m+1)) where f(m) = m^d
print("\n=== 6. Polynomial blocks I_m = [m^d, (m+1)^d) ===")
for d in [1, 2, 3, 4]:
    # As m -> inf, (m+1)^d / m^d -> 1!
    # So for large m, 2*M - a ~ 2*m^d > (m+2)^d, so 2M - a skips OVER I_{m+1} and hits I_{m+2}, I_{m+4}, ...
    # Even simpler: uniform Banach density of A is 1/2? Wait: at scale m^d, block length is d*m^{d-1} = o(m^d).
    # In fact, for ANY subexponentially growing block sequence (|I_{m+1}| = o(sum_{j<=m} |I_j|)),
    # A has uniform asymptotic density 1/2, AND for a fixed a0 in A, 2M - a0 ~ 2M!
    print(f"  d={d}: (m+1)^d / m^d -> 1. For M in I_m, 2M - a0 ~ 2m^d spans ~ 2^{{1/d}}*m - m = (2^{{1/d}}-1)*m >> 1 blocks!")
    # Check count of M in [m^d, (m+1)^d) with 2M - 1 in A:
    m = 20
    lo, hi = m ** d, (m + 1) ** d - 1
    def poly_block(x, d=d):
        b = int(round(x ** (1.0 / d)))
        while (b + 1) ** d <= x:
            b += 1
        while b > 0 and x < b ** d:
            b -= 1
        return b
    hits_A = sum(1 for M in range(lo, hi + 1) if poly_block(2 * M - 1) % 2 == 0)
    print(f"    m={m}: [{lo},{hi}] len={hi-lo+1}, 2M-1 in A fraction = {hits_A/(hi-lo+1):.2%}")

# ---------------------------------------------------------------------------
# 5. Track A: What about shifted/gap-modified dyadic blocks (inspired by Geneson)
#    OR super-exponentially growing blocks I_m = [f(m), f(m+1)) with f(m+1)/f(m) -> inf?
# ---------------------------------------------------------------------------
print("\n=== 7. Super-exponential blocks: f(m+1)/f(m) -> inf ===")
print("If |I_{m+1}| / |I_m| -> inf, then for ANY M in I_{2k}:")
print("  max(I_{2k}) = f(2k+1) - 1, so 2M - a < 2*f(2k+1) << f(2k+2) for large k!")
print("  SO 2M - a lands inside I_{2k+1} (B) whenever M > f(2k+1)/2!")
print("  WAIT A SECOND: what if M <= f(2k+1)/2? Then 2M - a <= f(2k+1) - 1, so 2M - a STILL lands in I_{2k} (A)!!")
print("  AHA! For ANY block I_{2k} with f(2k+1) >= 2 * f(2k), the BOTTOM HALF [f(2k), f(2k+1)/2]")
print("  ALWAYS has 2M - a0 in I_{2k} (A) whenever M is a record max!")
print("  So EVERY element of [f(2k), f(2k+1)/2] MUST be preceded by some element of [f(2k+2), ...] — Wait, OR by an element in (M, f(2k+1)]!!")
print("  HOLD EVERYTHING!! If you place the TOP HALF (f(2k+1)/2, f(2k+1)] FIRST (as record maxima!),")
print("  their reflections 2M - a land in [f(2k+1), 2*f(2k+1)] subset I_{2k+1} (B)!!")
print("  AND THEN once the top half is placed, elements of the bottom half [f(2k), f(2k+1)/2]")
print("  are NO LONGER record maxima — they are BELOW the already-placed top half!")
print("  WAIT: what about 2M - a when M is in the bottom half and a is in I_{2k-2}?")
print("  That lands in (f(2k), f(2k+1)], which is the ALREADY-PLACED top half of I_{2k}!!")
print("  WHOA! STOP AND CHECK THAT FOR A SUPER-EXPONENTIAL BLOCK PARTITION!!")

def test_block_partition_sat(blocks_A, name):
    """Test whether S_A = union of blocks_A admits a valid prefix order respecting
    all in-range 3-APs and checking whether there is any immediate obstruction."""
    S = []
    for lo, hi in blocks_A:
        S.extend(range(lo, hi + 1))
    S_set = set(S)
    # Build reversed greedy/backtracking? No, just print density/structure for each block!
    print(f"\n--- Super-exp check: {name} ---")
    for idx, (lo, hi) in enumerate(blocks_A):
        # For M in [lo, hi], what fraction is strictly in (hi/2, hi]?
        print(f"  Block {idx}: [{lo}, {hi}], len={hi-lo+1}, top half=({hi//2}, {hi}]")

test_block_partition_sat([(1, 1), (4, 16), (256, 4096)], "super-exp 1")

# Actually test with Python backtracking/greedy ordering on a single large block [lo, hi]
# assuming ALL previous blocks P = union_{j < idx} I_j are ALREADY placed,
# AND NO future block element is placed yet! (i.e., the "block-by-block" scheme)
# For super-exponential blocks, let I = [1, N] (shifted to [L+1, 2L] or [L, R] with R >= 2L).
# Can we place a SINGLE interval [M, R] with R >> M avoiding monotone 3-APs
# AND placing every x in [M, R] such that for all p in P (say P subset [1, eps*M]),
# 2x - p (when in [M, R]) precedes x?
# Wait: for p in P, 2x - p > x, so "2x - p precedes x" means for ALL x in [M, R] with 2x <= R + eps*M,
# x must come AFTER 2x - p!
# THAT'S AN EXACT GENERALIZATION OF KASEL'S ORDER GADGET / VAN DER CORPUT!!

def check_interval_with_guards(lo, hi, P, max_nodes=200000):
    """
    Check if [lo, hi] has a 3-AP-free linear order such that for every p in P
    and every x in [lo, hi] with 2x - p in [lo, hi], (2x - p) precedes x.
    Equivalently: whenever p < x < z with 2x = p + z, z precedes x (since p is already placed!).
    Use simple constraint propagation + backtracking on small [lo, hi].
    """
    vals = list(range(lo, hi + 1))
    n = len(vals)
    idx_of = {v: i for i, v in enumerate(vals)}
    # Precedence graph: must_before[i] contains j if j must precede i (j -> i)
    must_before = [set() for _ in range(n)]
    for p in P:
        for i, x in enumerate(vals):
            z = 2 * x - p
            if z in idx_of and z > x:
                must_before[i].add(idx_of[z])
    # Collect all in-interval 3-APs (i, j, k) with vals[i] < vals[j] < vals[k]
    aps = []
    for i in range(n):
        for j in range(i + 1, n):
            z = 2 * vals[j] - vals[i]
            if z in idx_of:
                aps.append((i, j, idx_of[z]))

    # Check if must_before itself has a cycle (impossible!)
    # Run greedy topological ordering backwards or DFS
    # Track placed mask
    placed = [False] * n
    order = []
    # Check AP validity incrementally: when placing v, for every AP (a,b,c):
    #   if v == b and a is placed and c is not placed: INVALID
    #   if v == b and c is placed and a is not placed: INVALID
    by_mid = [[] for _ in range(n)]
    for a, b, c in aps:
        by_mid[b].append((a, c))

    nodes = 0
    def dfs():
        nonlocal nodes
        nodes += 1
        if nodes > max_nodes:
            return None
        if len(order) == n:
            return list(order)
        # Find all available elements (all must_before already placed, and no mid-AP violated)
        cands = []
        for v in range(n):
            if placed[v]:
                continue
            if any(not placed[u] for u in must_before[v]):
                continue
            if any(placed[a] != placed[c] for a, c in by_mid[v]):
                continue
            cands.append(v)
        # Heuristic: prefer elements that unlock more must_before or are larger
        cands.sort(key=lambda v: -vals[v])
        for v in cands:
            placed[v] = True
            order.append(vals[v])
            res = dfs()
            if res is not None:
                return res
            order.pop()
            placed[v] = False
        return None

    res = dfs()
    return res, nodes, len(aps), sum(len(s) for s in must_before)

print("\n=== 8. Super-exponential block-by-block test (with guard p in P = {1} or {1,2}) ===")
for lo, hi, P in [
    (4, 16, [1]),
    (4, 16, [1, 2]),
    (5, 20, [1]),
    (10, 40, [1]),
    (10, 40, [1, 2]),
    (10, 40, [1, 2, 3]),
    (10, 40, [1, 2, 3, 4]),
]:
    res, nodes, naps, nedges = check_interval_with_guards(lo, hi, P, max_nodes=100000)
    status = f"SAT (nodes={nodes})" if res is not None else f"UNSAT/TIMEOUT (nodes={nodes})"
    print(f"  [{lo},{hi}] guards={P}: {status} (APs={naps}, forced edges={nedges})")
