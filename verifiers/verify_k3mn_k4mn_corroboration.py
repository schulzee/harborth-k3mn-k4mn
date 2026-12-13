#!/usr/bin/env python3
"""
Standalone, pure-Python 3.10+ stdlib, zero-float corroboration script for:
  "Harborth's Conjecture for K_{3,m,n}, K_{4,m,n}, All-Odd K_{5,2a+1,2b+1},
   and Five-Row Infinite Families via Characteristic-2 Exterior Squares"

Every proof in paper/paper_k3mn_k4mn.tex is completely computer-free; this script
provides optional finite-field (GF(2^16)) and exact-integer sanity checks covering:
  Section 0: AST compliance (no float literals, no ast.Div, no ast.Assert) & GF(2^16) guards.
  Section 1: Foundations & Theorem 1.1 (Lemma 2.1 cycle pairing & symmetrization,
             Theorem 2.2 transitive detector, Lemma 2.3 symmetric even-tournament detectors,
             and all polynomial dimension & deletion identities on a 9x9x9 grid).
  Section 2: Theorem 1.2 (grid-chain boundary L(g, q), both asymmetric extreme-coefficient
             identities [Z^{h+1}]H and [z^{h+1}]H, and Condition I full rank on K_{1,4,3},
             K_{3,2,3}, K_{3,4,3}, K_{3,6,3}, K_{3,4,5}).
  Section 3: Theorem 1.3 (unit-triangular basis rewrite, moving-terminal boundary identity
             through order 5, omitted c>=1 zero boundary, restored b=0 lift, 3-stage diagonal
             descent, exact residue formula, and Condition I full rank on K_{5,4,3}, K_{7,4,3},
             K_{7,4,5}, K_{9,4,3}).
  Section 4: Theorem 1.4 & Appendix A (char-2 Phi(g) identity at d=5, five-row zero-basis-change
             delta-inversion distinctness for d=2..12, natural exterior-cut identity W_ij = W_ii
             on convex K_{5,2d} for d=2..5, and Appendix A K_{2,m,n} dimension/rank check).

Run with:
  OMP_NUM_THREADS=1 python3 -B -O -W error verifiers/verify_k3mn_k4mn_corroboration.py
"""

import ast
import random
from functools import cmp_to_key
from itertools import combinations
from pathlib import Path


def check(cond, msg="Verification check failed"):
    if not cond:
        raise RuntimeError(msg)


# ---------------------------------------------------------------------------
# Section 0: AST self-compliance & exact GF(2^16) arithmetic (0x1002d)
# ---------------------------------------------------------------------------
POLY = 0x1002D
FIELD_SIZE = 1 << 16
EXP = [0] * (2 * FIELD_SIZE)
LOG = [0] * FIELD_SIZE


def _init_gf():
    x = 1
    for i in range(FIELD_SIZE - 1):
        EXP[i] = x
        LOG[x] = i
        x <<= 1
        if x & FIELD_SIZE:
            x ^= POLY
    for i in range(FIELD_SIZE - 1, 2 * FIELD_SIZE):
        EXP[i] = EXP[i - (FIELD_SIZE - 1)]


_init_gf()


def gf_mul(a, b):
    if a == 0 or b == 0:
        return 0
    return EXP[LOG[a] + LOG[b]]


def gf_inv(a):
    check(a != 0, "Division by zero in GF(2^16)")
    return EXP[(FIELD_SIZE - 1) - LOG[a]]


def gf_div(a, b):
    check(b != 0, "Division by zero in GF(2^16)")
    if a == 0:
        return 0
    return EXP[LOG[a] + (FIELD_SIZE - 1) - LOG[b]]


def gf_pow(a, e):
    if e == 0:
        return 1
    if e < 0:
        a = gf_inv(a)
        e = -e
    if a == 0:
        return 0
    return EXP[(LOG[a] * e) % (FIELD_SIZE - 1)]


def lagrange_weights(nodes):
    n = len(nodes)
    w = []
    for i in range(n):
        prod = 1
        for j in range(n):
            if i != j:
                prod = gf_mul(prod, nodes[i] ^ nodes[j])
        w.append(gf_inv(prod))
    return w


def gf_rank(rows, ncols):
    basis = {}
    for r in rows:
        vec = list(r)
        for col, prow in basis.items():
            c = vec[col]
            if c:
                for j in range(col, ncols):
                    if prow[j]:
                        vec[j] ^= gf_mul(c, prow[j])
        piv = -1
        for j in range(ncols):
            if vec[j]:
                piv = j
                break
        if piv != -1:
            inv_p = gf_inv(vec[piv])
            for j in range(piv, ncols):
                if vec[j]:
                    vec[j] = gf_mul(vec[j], inv_p)
            basis[piv] = vec
    return len(basis)


def gf_solve_linear(A_rows, b_vec):
    """Solve A x = b over GF(2^16) for a square invertible matrix."""
    n = len(A_rows)
    aug = [list(A_rows[i]) + [b_vec[i]] for i in range(n)]
    for col in range(n):
        piv = -1
        for r in range(col, n):
            if aug[r][col]:
                piv = r
                break
        check(piv != -1, "Singular matrix in gf_solve_linear")
        aug[col], aug[piv] = aug[piv], aug[col]
        inv_p = gf_inv(aug[col][col])
        for j in range(col, n + 1):
            if aug[col][j]:
                aug[col][j] = gf_mul(aug[col][j], inv_p)
        for r in range(n):
            if r != col and aug[r][col]:
                c = aug[r][col]
                for j in range(col, n + 1):
                    if aug[col][j]:
                        aug[r][j] ^= gf_mul(c, aug[col][j])
    return [aug[i][n] for i in range(n)]


def verify_section0():
    src = Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src)
    for node in ast.walk(tree):
        check(not isinstance(node, ast.Div), "Forbidden ast.Div found")
        check(not isinstance(node, ast.Assert), "Forbidden ast.Assert found")
        if isinstance(node, ast.Constant):
            check(not isinstance(node.value, float), "Forbidden float constant found")

    check(gf_pow(0, 0) == 1, "0^0 != 1")
    check(gf_pow(0, 5) == 0, "0^5 != 0")
    check(gf_div(0, 19) == 0, "0/19 != 0")
    check(gf_mul(54321, gf_inv(54321)) == 1, "inv mismatch")
    for fn in (lambda: gf_div(1, 0), lambda: gf_pow(0, -1)):
        raised = False
        try:
            fn()
        except RuntimeError:
            raised = True
        check(raised, "Undefined GF(2^16) operation failed to raise")
    print("[PASS] Section 0: AST compliance (zero float/Div/Assert) and GF(2^16) guards verified.")


# ---------------------------------------------------------------------------
# Exact integer geometry & Lemma 2.1 pairing R_D (zero floats)
# ---------------------------------------------------------------------------
def orient2d(p, q, r):
    return (q[0] - p[0]) * (r[1] - p[1]) - (q[1] - p[1]) * (r[0] - p[0])


def seg_cross(p1, p2, q1, q2):
    o1 = orient2d(p1, p2, q1)
    o2 = orient2d(p1, p2, q2)
    o3 = orient2d(q1, q2, p1)
    o4 = orient2d(q1, q2, p2)
    check(o1 != 0 and o2 != 0 and o3 != 0 and o4 != 0, "Collinear points")
    return (o1 > 0) != (o2 > 0) and (o3 > 0) != (o4 > 0)


def cw_sort_edges(center, edge_indices, edges, pts):
    """Exact integer clockwise angular sort around center starting from +x ray."""
    cx, cy = pts[center]

    def half_plane(dx, dy):
        # Clockwise from (+x): upper half (dy < 0) first? Let's order CW from +x:
        # +x (dy=0,dx>0) -> lower half (dy<0) -> -x (dy=0,dx<0) -> upper half (dy>0)
        if dy < 0 or (dy == 0 and dx > 0):
            return 0
        return 1

    def cmp_ei(ei1, ei2):
        u1, v1 = edges[ei1]
        nbr1 = v1 if u1 == center else u1
        u2, v2 = edges[ei2]
        nbr2 = v2 if u2 == center else u2
        dx1, dy1 = pts[nbr1][0] - cx, pts[nbr1][1] - cy
        dx2, dy2 = pts[nbr2][0] - cx, pts[nbr2][1] - cy
        h1, h2 = half_plane(dx1, dy1), half_plane(dx2, dy2)
        if h1 != h2:
            return -1 if h1 < h2 else 1
        cross = dx1 * dy2 - dy1 * dx2
        # For CW order, vec1 comes before vec2 iff cross < 0
        if cross < 0:
            return -1
        if cross > 0:
            return 1
        return 0

    return sorted(edge_indices, key=cmp_to_key(cmp_ei))


def build_tripartite_edges(nA, nB, nC):
    A = list(range(0, nA))
    B = list(range(nA, nA + nB))
    C = list(range(nA + nB, nA + nB + nC))
    edges = []
    for u in A:
        for v in B:
            edges.append((u, v))
    for u in A:
        for v in C:
            edges.append((u, v))
    for u in B:
        for v in C:
            edges.append((u, v))
    return A, B, C, edges


def make_straight_line_drawing(nA, nB, nC, seed=101):
    rng = random.Random(seed)
    N = nA + nB + nC
    while True:
        pts = [(rng.randint(-4000, 4000), rng.randint(-4000, 4000)) for _ in range(N)]
        ok = True
        for i, j, k in combinations(range(N), 3):
            if orient2d(pts[i], pts[j], pts[k]) == 0:
                ok = False
                break
        if ok:
            break
    A, B, C, edges = build_tripartite_edges(nA, nB, nC)
    crossings = set()
    for i in range(len(edges)):
        u1, v1 = edges[i]
        for j in range(i + 1, len(edges)):
            u2, v2 = edges[j]
            if len({u1, v1, u2, v2}) == 4 and seg_cross(pts[u1], pts[v1], pts[u2], pts[v2]):
                crossings.add((i, j))
                crossings.add((j, i))
    rot = {}
    for v in range(N):
        inc = [ei for ei, e in enumerate(edges) if v in e]
        rot[v] = cw_sort_edges(v, inc, edges, pts)
    return A, B, C, edges, crossings, rot


def make_separate_disk_drawing(nA, nB, nC, seed=202):
    """
    Adversarial good drawing on S^2 with ZERO mixed crossings:
    All terminals A union B sit on the equator (circle boundary); grid edges are straight
    chords in the northern disk, and radial vertices C + all spokes lie in the southern disk.
    Uses exact integer points on the parabola (k, k^2) for exact convexity (zero floats).
    """
    rng = random.Random(seed)
    A, B, C, edges = build_tripartite_edges(nA, nB, nC)
    terms = A + B
    rng.shuffle(terms)
    nT_all = len(terms)
    # Place terminals in cyclic boundary order around convex polygon (k, k^2)
    # Chords of two disjoint pairs cross iff their cyclic indices alternate.
    pos = {v: idx for idx, v in enumerate(terms)}
    # Also place C vertices on the southern hemisphere along a separate arc of the same circle:
    # For spoke-spoke crossings, place terminals + C on the southern disk boundary in order
    # terms[0..nT_all-1] followed by C[0..nC-1] (purely convex southern disk!).
    south_order = list(terms) + list(C)
    spos = {v: idx for idx, v in enumerate(south_order)}

    def cyclic_alt(a, b, c, d):
        if a > b:
            a, b = b, a
        if c > d:
            c, d = d, c
        return (a < c < b < d) or (c < a < d < b)

    crossings = set()
    for i in range(len(edges)):
        u1, v1 = edges[i]
        is_grid1 = (u1 in A and v1 in B) or (u1 in B and v1 in A)
        for j in range(i + 1, len(edges)):
            u2, v2 = edges[j]
            if len({u1, v1, u2, v2}) < 4:
                continue
            is_grid2 = (u2 in A and v2 in B) or (u2 in B and v2 in A)
            if is_grid1 and is_grid2:
                if cyclic_alt(pos[u1], pos[v1], pos[u2], pos[v2]):
                    crossings.add((i, j))
                    crossings.add((j, i))
            elif (not is_grid1) and (not is_grid2):
                if cyclic_alt(spos[u1], spos[v1], spos[u2], spos[v2]):
                    crossings.add((i, j))
                    crossings.add((j, i))

    # Build exact clockwise rotations consistent with the two-hemisphere embedding on S^2:
    # Viewing the equator from outside the northern disk, CCW along equator is 0, 1, ..., nT_all-1.
    # At a terminal v = terms[p]:
    #   Northern hemisphere (grid edges) sweeps CW in order p-1, p-2, ..., 0, nT_all-1, ..., p+1 (decreasing mod nT_all).
    #   Southern hemisphere (spokes) lies on the opposite side of the equator, sweeping CW in order C[0], C[1], ..., C[nC-1].
    # At a southern vertex c = C[q]:
    #   All spokes lie in the southern disk, sweeping CW in order terms[0], terms[1], ..., terms[nT_all-1].
    rot = {}
    edge_lookup = {}
    for ei, (u, v) in enumerate(edges):
        edge_lookup[(u, v)] = ei
        edge_lookup[(v, u)] = ei
    for p, v in enumerate(terms):
        inc = []
        # Grid neighbors in decreasing cyclic order around northern disk
        for step in range(1, nT_all):
            nbr = terms[(p - step) % nT_all]
            if (v, nbr) in edge_lookup:
                inc.append(edge_lookup[(v, nbr)])
        # Spoke neighbors in increasing order along southern arc
        for c in C:
            inc.append(edge_lookup[(v, c)])
        rot[v] = inc
    for c in C:
        # Looking at c from inside the southern disk (opposite orientation to north),
        # spokes to terms sweep in increasing order terms[0..nT_all-1]
        rot[c] = [edge_lookup[(c, v)] for v in terms]
    return A, B, C, edges, crossings, rot


def make_four_ray_integer_drawing(nA, nB, nC, seed=303):
    """Exact integer straight-line 4-ray drawing of K_{2a+1, 4, 2h+1}."""
    check(nB == 4 and nA % 2 == 1, "Expected nB=4, nA odd")
    a = (nA - 1) // 2
    A, B, C, edges = build_tripartite_edges(nA, nB, nC)
    pts = {}
    for idx in range(a + 1):
        r = 2000 + 700 * (idx + 1)
        pts[A[idx]] = (r, 13 * (idx + 1) * (idx + 1))
    for idx in range(a):
        r = 2000 + 700 * (idx + 1)
        pts[A[a + 1 + idx]] = (-r, -17 * (idx + 1) * (idx + 1))
    for idx in range(2):
        r = 3000 + 1500 * (idx + 1)
        pts[B[idx]] = (-19 * (idx + 1) * (idx + 1), r)
    for idx in range(2):
        r = 3000 + 1500 * (idx + 1)
        pts[B[2 + idx]] = (23 * (idx + 1) * (idx + 1), -r)
    # Place C on a large outer integer circle using deterministic Pythagorean-like integer offsets
    rng = random.Random(seed)
    N = nA + nB + nC
    while True:
        cand = dict(pts)
        for idx, c in enumerate(C):
            # Spread around outer ring of radius ~20000
            x = rng.randint(-25000, 25000)
            y = rng.randint(-25000, 25000)
            if x * x + y * y < 12000 * 12000:
                x += 18000 if (idx % 2 == 0) else -18000
            cand[c] = (x, y)
        pt_list = [cand[v] for v in range(N)]
        ok = True
        for i, j, k in combinations(range(N), 3):
            if orient2d(pt_list[i], pt_list[j], pt_list[k]) == 0:
                ok = False
                break
        if ok:
            pts = cand
            break
    crossings = set()
    for i in range(len(edges)):
        u1, v1 = edges[i]
        for j in range(i + 1, len(edges)):
            u2, v2 = edges[j]
            if len({u1, v1, u2, v2}) == 4 and seg_cross(pts[u1], pts[v1], pts[u2], pts[v2]):
                crossings.add((i, j))
                crossings.add((j, i))
    rot = {}
    for v in range(N):
        inc = [ei for ei, e in enumerate(edges) if v in e]
        rot[v] = cw_sort_edges(v, inc, edges, pts)
    return A, B, C, edges, crossings, rot


def build_pairing_R(num_v, edges, crossings, rot):
    E = len(edges)
    R = [[0] * E for _ in range(E)]
    pos = [{ei: idx for idx, ei in enumerate(rot[v])} for v in range(num_v)]
    for i in range(E):
        R[i][i] = 1
        u1, v1 = edges[i]
        for j in range(i + 1, E):
            u2, v2 = edges[j]
            common = {u1, v1} & {u2, v2}
            if not common:
                c = 1 if (i, j) in crossings else 0
                R[i][j] = c
                R[j][i] = c
            else:
                v = next(iter(common))
                if pos[v][i] < pos[v][j]:
                    R[i][j] = 1
                    R[j][i] = 0
                else:
                    R[i][j] = 0
                    R[j][i] = 1
    return R


def verify_cycle_pairing(num_v, edges, R):
    """Build fundamental cycle basis and check R(z, z') = 0 on all basis pairs."""
    E = len(edges)
    adj = [[] for _ in range(num_v)]
    for ei, (u, v) in enumerate(edges):
        adj[u].append((v, ei))
        adj[v].append((u, ei))
    parent = [-1] * num_v
    parent_e = [-1] * num_v
    depth = [-1] * num_v
    tree_e = set()
    for root in range(num_v):
        if depth[root] != -1:
            continue
        depth[root] = 0
        q = [root]
        while q:
            u = q.pop(0)
            for v, ei in adj[u]:
                if depth[v] == -1:
                    depth[v] = depth[u] + 1
                    parent[v] = u
                    parent_e[v] = ei
                    tree_e.add(ei)
                    q.append(v)
    cycles = []
    for ei, (u, v) in enumerate(edges):
        if ei in tree_e:
            continue
        cyc = [ei]
        a, b = u, v
        while depth[a] > depth[b]:
            cyc.append(parent_e[a])
            a = parent[a]
        while depth[b] > depth[a]:
            cyc.append(parent_e[b])
            b = parent[b]
        while a != b:
            cyc.append(parent_e[a])
            cyc.append(parent_e[b])
            a = parent[a]
            b = parent[b]
        cycles.append(cyc)
    for c1 in cycles:
        for c2 in cycles:
            s = 0
            for e1 in c1:
                row = R[e1]
                for e2 in c2:
                    s ^= row[e2]
            check(s == 0, "Cycle-pairing orthogonality FAILED")
    return len(cycles)


def original_monomials(a, d, h):
    mons = []
    for i in range(d + h + 1):
        for j in range(a + h + 1):
            if h <= i + j <= a + d + h:
                mons.append((i, j))
    return mons


def check_condition_I(a, d, h, drawing_fn, seed):
    nA, nB, nC = 2 * a + 1, 2 * d, 2 * h + 1
    A, B, C, edges, crossings, rot = drawing_fn(nA, nB, nC, seed=seed)
    R = build_pairing_R(nA + nB + nC, edges, crossings, rot)
    ncyc = verify_cycle_pairing(nA + nB + nC, edges, R)

    mons = original_monomials(a, d, h)
    dimP = len(mons)
    rng = random.Random(seed + 4000)
    vals = rng.sample(range(1, FIELD_SIZE), nA + nB + nC)
    S = vals[:nA]
    T = vals[nA:nA + nB]
    W = vals[nA + nB:]

    ev_P = []
    for u, v in edges:
        if u in A and v in B:
            x, y = T[v - nA], S[u]
        elif u in A and v in C:
            wk = W[v - nA - nB]
            y = S[u]
            x = gf_div(y, wk)
        else:
            wk = W[v - nA - nB]
            x = T[u - nA]
            y = gf_mul(wk, x)
        ev_P.append([gf_mul(gf_pow(x, i), gf_pow(y, j)) for (i, j) in mons])

    pair_indices = [(r, c) for r in range(dimP) for c in range(r + 1, dimP)]
    ncols = len(pair_indices)
    rows = []
    E = len(edges)
    for e1 in range(E):
        u1, v1 = edges[e1]
        for e2 in range(e1 + 1, E):
            u2, v2 = edges[e2]
            if bool({u1, v1} & {u2, v2}) or (e1, e2) in crossings:
                a1, a2 = ev_P[e1], ev_P[e2]
                rows.append([gf_mul(a1[r], a2[c]) ^ gf_mul(a1[c], a2[r]) for (r, c) in pair_indices])
    rk = gf_rank(rows, ncols)
    check(rk == ncols, f"Condition I rank drop for K({nA},{nB},{nC}) on {drawing_fn.__name__}")
    return dimP, ncols, ncyc


# ---------------------------------------------------------------------------
# Section 1: Foundations & Theorem 1.1
# ---------------------------------------------------------------------------
def z_fn(k):
    return (k // 2) * ((k - 1) // 2)


def H_harborth(l, m, n):
    return (
        z_fn(l) * z_fn(m)
        + z_fn(m) * z_fn(n)
        + z_fn(n) * z_fn(l)
        + z_fn(l) * ((m * n) // 2)
        + z_fn(m) * ((n * l) // 2)
        + z_fn(n) * ((l * m) // 2)
    )


def h_class(D, i0, j0, k0):
    def c2(n):
        return (n * (n - 1)) // 2 if n >= 2 else 0
    return c2(D + 2) - c2(i0 + 1) - c2(j0 + 1) - c2(k0 + 1)


def verify_section1():
    # 1A. Lemma 2.1 cycle pairing & symmetrization on straight-line & separate-disk drawings
    for (nA, nB, nC, fn, seed) in [
        (3, 2, 3, make_straight_line_drawing, 11),
        (3, 4, 3, make_separate_disk_drawing, 12),
        (5, 4, 3, make_four_ray_integer_drawing, 13),
    ]:
        A, B, C, edges, crossings, rot = fn(nA, nB, nC, seed=seed)
        R = build_pairing_R(nA + nB + nC, edges, crossings, rot)
        verify_cycle_pairing(nA + nB + nC, edges, R)
        for i in range(len(edges)):
            for j in range(len(edges)):
                sym_val = R[i][j] ^ R[j][i]
                shared = len(set(edges[i]) & set(edges[j])) % 2
                check(sym_val == shared, "Symmetrization identity failed")

    # 1B. Theorem 2.2 universal transitive local detector for N=3..10, all e1+e2=N-3
    rng = random.Random(2026)
    for N in range(3, 11):
        nodes = rng.sample(range(1, FIELD_SIZE), N)
        lam = lagrange_weights(nodes)
        for e1 in range(N - 2):
            e2 = N - 3 - e1
            mons = [(i, j) for i in range(e1 + 1) for j in range(e2 + 1)]
            dim = len(mons)
            mat = [[0] * dim for _ in range(dim)]
            for r, (i1, j1) in enumerate(mons):
                for c, (i2, j2) in enumerate(mons):
                    s = 0
                    for p in range(N):
                        for q in range(p + 1, N):
                            w = gf_mul(gf_mul(lam[p], lam[q]), nodes[p] ^ nodes[q])
                            fv = gf_mul(gf_pow(nodes[p], i1), gf_pow(nodes[q], j1))
                            qv = gf_mul(gf_pow(nodes[q], i2), gf_pow(nodes[p], j2))
                            s ^= gf_mul(w, gf_mul(fv, qv))
                    mat[r][c] = s
            check(gf_rank(mat, dim) == dim, f"Theorem 2.2 rank drop at N={N}, e1={e1}")

    # 1C. Lemma 2.3 symmetric even-tournament detectors (interior & full square) for d=2..6
    for d in range(2, 7):
        N = 2 * d
        nodes = rng.sample(range(1, FIELD_SIZE), N)
        B = lagrange_weights(nodes)
        # Random tournament L
        L = [[0] * N for _ in range(N)]
        for p in range(N):
            for q in range(p + 1, N):
                bit = rng.randrange(2)
                L[p][q] = bit
                L[q][p] = bit ^ 1
        # Interior square Sym(P_{d-2, d-2}) vs P_{d-2, d-2}
        sym_int = [(i, j) for i in range(d - 1) for j in range(i, d - 1)]
        test_int = [(i, j) for i in range(d - 1) for j in range(d - 1)]
        rows = []
        for (ti, tj) in test_int:
            row = []
            for (si, sj) in sym_int:
                s = 0
                for p in range(N):
                    for q in range(N):
                        if p == q or not L[p][q]:
                            continue
                        w = gf_mul(gf_mul(B[p], B[q]), nodes[p] ^ nodes[q])
                        bv = gf_mul(gf_pow(nodes[p], si), gf_pow(nodes[q], sj))
                        if si != sj:
                            bv ^= gf_mul(gf_pow(nodes[p], sj), gf_pow(nodes[q], si))
                        qv = gf_mul(gf_pow(nodes[q], ti), gf_pow(nodes[p], tj))
                        s ^= gf_mul(w, gf_mul(bv, qv))
                row.append(s)
            rows.append(row)
        check(gf_rank(rows, len(sym_int)) == len(sym_int), f"Interior detector failed at d={d}")

        # Full square Sym(P_{d-1, d-1}) vs P_{d-1, d-2} U {x^{d-1} X^{d-1}}
        sym_full = [(i, j) for i in range(d) for j in range(i, d)]
        test_full = [(i, j) for i in range(d) for j in range(d - 1)] + [(d - 1, d - 1)]
        rows = []
        for (ti, tj) in test_full:
            row = []
            for (si, sj) in sym_full:
                s = 0
                for p in range(N):
                    for q in range(N):
                        if p == q or not L[p][q]:
                            continue
                        w = gf_mul(gf_mul(B[p], B[q]), nodes[p] ^ nodes[q])
                        bv = gf_mul(gf_pow(nodes[p], si), gf_pow(nodes[q], sj))
                        if si != sj:
                            bv ^= gf_mul(gf_pow(nodes[p], sj), gf_pow(nodes[q], si))
                        qv = gf_mul(gf_pow(nodes[q], ti), gf_pow(nodes[p], tj))
                        s ^= gf_mul(w, gf_mul(bv, qv))
                row.append(s)
            rows.append(row)
        check(gf_rank(rows, len(sym_full)) == len(sym_full), f"Full-square detector failed at d={d}")

    # 1D. All dimension & deletion identities of Theorem 1.1 on 9x9x9 grid
    def c2(n):
        return (n * (n - 1)) // 2 if n >= 2 else 0

    for a in range(9):
        for b in range(9):
            for c in range(9):
                d = a + b + c
                # All-odd: 2T - U = H
                hV = h_class(d, a, b, c)
                U_odd = (
                    (2 * a + 1) * c2(b + c + 1)
                    + (2 * b + 1) * c2(a + c + 1)
                    + (2 * c + 1) * c2(a + b + 1)
                )
                check(2 * c2(hV) - U_odd == H_harborth(2 * a + 1, 2 * b + 1, 2 * c + 1), "All-odd id failed")
                # Two-odd (c >= 1): T_P + T_Q - U_P + h_Q = H
                if c >= 1:
                    hP = h_class(d, a, b, c)
                    hQ = h_class(d - 1, a, b, c - 1)
                    UP = (
                        (2 * a + 1) * c2(b + c + 1)
                        + (2 * b + 1) * c2(a + c + 1)
                        + (2 * c) * c2(a + b + 1)
                    )
                    check(c2(hP) + c2(hQ) - UP + hQ == H_harborth(2 * a + 1, 2 * b + 1, 2 * c), "Two-odd id failed")
                # One-odd (b, c >= 1): T_P + T_Q - U_P + h_Q = H + (2a+1)c
                if b >= 1 and c >= 1:
                    hP = h_class(d - 1, a, b - 1, c)
                    hQ = h_class(d - 1, a, b, c - 1)
                    UP = (
                        (2 * a + 1) * c2(b + c)
                        + (2 * b) * c2(a + c + 1)
                        + (2 * c) * c2(a + b)
                    )
                    check(
                        c2(hP) + c2(hQ) - UP + hQ == H_harborth(2 * a + 1, 2 * b, 2 * c) + (2 * a + 1) * c,
                        "One-odd id failed",
                    )
                # All-even (a, b, c >= 1)
                if a >= 1 and b >= 1 and c >= 1:
                    N_tot = 2 * a + 2 * b + 2 * c
                    lhs = (N_tot - 4) * H_harborth(2 * a, 2 * b, 2 * c)
                    rhs = (
                        2 * a * H_harborth(2 * a - 1, 2 * b, 2 * c)
                        + 2 * b * H_harborth(2 * a, 2 * b - 1, 2 * c)
                        + 2 * c * H_harborth(2 * a, 2 * b, 2 * c - 1)
                    )
                    check(lhs == rhs, "All-even deletion id failed")

    print("[PASS] Section 1: Foundations (Lem 2.1, Thm 2.2, Lem 2.3) and Theorem 1.1 identities verified.")


# ---------------------------------------------------------------------------
# Section 2: Theorem 1.2 (a=0 and ALL K_{3,m,n})
# ---------------------------------------------------------------------------
def verify_section2():
    rng = random.Random(3030)
    # 2A. Grid-chain boundary partial L(g, q) = partial T_0(g_tr * beta) for d=1,2,3 (a=1)
    for d in [1, 2, 3]:
        vals = rng.sample(range(1, FIELD_SIZE), 3 + 2 * d)
        S = vals[:3]
        T = vals[3:]
        all_nodes = S + T
        lam_all = lagrange_weights(all_nodes)
        B_T = lagrange_weights(T)
        C_S = lagrange_weights(S)
        # Random g(x,y) of caps (d, 1) and beta(r) of deg <= d, extended to q(x,y) of caps (d-1, 1)
        g_c = [[rng.randrange(FIELD_SIZE) for _ in range(2)] for _ in range(d + 1)]
        beta_c = [rng.randrange(FIELD_SIZE) for _ in range(d + 1)]

        def eval_g(x, y):
            s = 0
            xp = 1
            for ix in range(d + 1):
                s ^= gf_mul(xp, g_c[ix][0] ^ gf_mul(g_c[ix][1], y))
                xp = gf_mul(xp, x)
            return s

        def eval_q(x, y):
            s = 0
            xp = 1
            for m in range(d):
                s ^= gf_mul(beta_c[m], xp)
                xp = gf_mul(xp, x)
            s ^= gf_mul(beta_c[d], gf_mul(gf_pow(x, d - 1), y))
            return s

        def eval_beta(r):
            s = 0
            rp = 1
            for c in beta_c:
                s ^= gf_mul(c, rp)
                rp = gf_mul(rp, r)
            return s

        bdry_S = [0] * 3
        bdry_T = [0] * (2 * d)
        for ti, t in enumerate(T):
            for si, s in enumerate(S):
                val = gf_div(gf_mul(gf_mul(B_T[ti], C_S[si]), gf_mul(eval_g(t, s), eval_q(t, s))), t ^ s)
                bdry_S[si] ^= val
                bdry_T[ti] ^= val
        for si, s in enumerate(S):
            exp = gf_mul(lam_all[si], gf_mul(eval_g(s, s), eval_beta(s)))
            check(bdry_S[si] == exp, f"L(g,q) horizontal boundary failed at d={d}")
        for ti, t in enumerate(T):
            exp = gf_mul(lam_all[3 + ti], gf_mul(eval_g(t, t), eval_beta(t)))
            check(bdry_T[ti] == exp, f"L(g,q) vertical boundary failed at d={d}")

    # 2B. Both asymmetric extreme-coefficient identities [Z^{h+1}]H and [z^{h+1}]H on K_{3,6,3}
    d_ex, h_ex = 3, 1
    A, B, C, edges, crossings, rot = make_separate_disk_drawing(3, 6, 3, seed=314)
    R = build_pairing_R(12, edges, crossings, rot)
    verify_cycle_pairing(12, edges, R)
    vals = rng.sample(range(1, FIELD_SIZE), 12)
    S, T, Z = vals[:3], vals[3:9], vals[9:]
    terms = S + T
    lam_all = lagrange_weights(terms)
    B_T, C_S = lagrange_weights(T), lagrange_weights(S)
    grid_edge = {(v - 3, u): ei for ei, (u, v) in enumerate(edges) if u in A and v in B}
    spoke_edge = {(v - 9, u): ei for ei, (u, v) in enumerate(edges) if v in C}
    tree_paths = {0: []}
    for ti in range(6):
        tree_paths[3 + ti] = [grid_edge[(ti, 0)]]
    for si in range(1, 3):
        tree_paths[si] = [grid_edge[(0, si)], grid_edge[(0, 0)]]

    def tree_lift(v_term):
        ch = {}
        for idx, val in enumerate(v_term):
            if val:
                for ei in tree_paths[idx]:
                    ch[ei] = ch.get(ei, 0) ^ val
        return ch

    def pair_R(ch1, ch2):
        tot = 0
        for e1, v1 in ch1.items():
            for e2, v2 in ch2.items():
                if R[e1][e2]:
                    tot ^= gf_mul(v1, v2)
        return tot

    alpha_p = [rng.randrange(FIELD_SIZE) for _ in range(d_ex + 1)]
    beta_p = [rng.randrange(FIELD_SIZE) for _ in range(d_ex + 1)]

    def eval_poly_p(coeffs, x):
        s, xp = 0, 1
        for c in coeffs:
            s ^= gf_mul(c, xp)
            xp = gf_mul(xp, x)
        return s

    def eval_ext_q(coeffs, x, y):
        s, xp = 0, 1
        for m in range(d_ex):
            s ^= gf_mul(coeffs[m], xp)
            xp = gf_mul(xp, x)
        return s ^ gf_mul(coeffs[d_ex], gf_mul(gf_pow(x, d_ex - 1), y))

    c_z = [rng.randrange(1, FIELD_SIZE) for _ in range(h_ex)]
    rhs1_vals, rhs2_vals = [], []
    for ci, zi in enumerate(Z):
        cz = eval_poly_p(c_z, zi)

        def f0(r, cz_v=cz):
            pr = 1
            for sv in S:
                pr = gf_mul(pr, r ^ sv)
            return gf_mul(gf_mul(pr, r), cz_v)

        def f1(r, cz_v=cz):
            pr = 1
            for sv in S:
                pr = gf_mul(pr, r ^ sv)
            return gf_mul(pr, cz_v)

        lhs1 = rhs1 = lhs2 = rhs2 = 0
        for f_fn, g_fn in [(f0, lambda x, y: x), (f1, lambda x, y: gf_mul(x, x))]:
            v_fa = [gf_mul(lam_all[idx], gf_mul(f_fn(r), eval_poly_p(alpha_p, r))) for idx, r in enumerate(terms)]
            v_fb = [gf_mul(lam_all[idx], gf_mul(f_fn(r), eval_poly_p(beta_p, r))) for idx, r in enumerate(terms)]
            v_gb = [gf_mul(lam_all[idx], gf_mul(g_fn(r, r), eval_poly_p(beta_p, r))) for idx, r in enumerate(terms)]
            v_ga = [gf_mul(lam_all[idx], gf_mul(g_fn(r, r), eval_poly_p(alpha_p, r))) for idx, r in enumerate(terms)]
            L_gq, L_gqp = {}, {}
            for ti, t in enumerate(T):
                for si, s in enumerate(S):
                    ei = grid_edge[(ti, si)]
                    w = gf_div(gf_mul(B_T[ti], C_S[si]), t ^ s)
                    gv = g_fn(t, s)
                    L_gq[ei] = gf_mul(w, gf_mul(gv, eval_ext_q(beta_p, t, s)))
                    L_gqp[ei] = gf_mul(w, gf_mul(gv, eval_ext_q(alpha_p, t, s)))
            Si_fa = {spoke_edge[(ci, idx)]: val for idx, val in enumerate(v_fa) if val}
            Si_fb = {spoke_edge[(ci, idx)]: val for idx, val in enumerate(v_fb) if val}
            T0_fa, T0_fb, T0_gb, T0_ga = tree_lift(v_fa), tree_lift(v_fb), tree_lift(v_gb), tree_lift(v_ga)
            cyc_b = dict(T0_gb)
            for ei, val in L_gq.items():
                cyc_b[ei] = cyc_b.get(ei, 0) ^ val
            lhs1 ^= pair_R(Si_fa, T0_gb)
            rhs1 ^= pair_R(T0_fa, cyc_b)
            lhs2 ^= pair_R(T0_ga, Si_fb) ^ pair_R(T0_ga, T0_fb)
            rhs2 ^= pair_R(L_gqp, T0_fb)
        check(lhs1 == rhs1, "Asymmetric [Z^{h+1}]H identity failed")
        check(lhs2 == rhs2, "Asymmetric [z^{h+1}]H identity failed")
        rhs1_vals.append(rhs1)
        rhs2_vals.append(rhs2)
    # At h_ex=1, deg_z <= h_ex - 1 = 0, so both must be constant across all 3 radial nodes!
    check(len(set(rhs1_vals)) == 1 and len(set(rhs2_vals)) == 1, "Extreme coeff degree <= h-1 failed")

    # 2C. End-to-end Condition I full-rank checks for a=0 and a=1 (straight-line + separate-disk)
    cases = [
        (0, 2, 1, make_straight_line_drawing, 100),
        (1, 1, 1, make_straight_line_drawing, 101),
        (1, 1, 1, make_separate_disk_drawing, 102),
        (1, 2, 1, make_straight_line_drawing, 103),
        (1, 2, 1, make_separate_disk_drawing, 104),
        (1, 3, 1, make_straight_line_drawing, 105),
        (1, 3, 1, make_separate_disk_drawing, 106),
        (1, 2, 2, make_straight_line_drawing, 107),
        (1, 2, 2, make_separate_disk_drawing, 108),
    ]
    for (a, d, h, fn, seed) in cases:
        check_condition_I(a, d, h, fn, seed)

    print(
        f"[PASS] Section 2: Theorem 1.2 grid-chain boundary L(g,q) (d=1..3), asymmetric [Z^{{h+1}}]H & [z^{{h+1}}]H "
        f"identities on K_363, and {len(cases)} Condition I checks (a=0, a=1, straight-line & separate-disk) verified."
    )


# ---------------------------------------------------------------------------
# Truncated formal power series helpers over GF(2^16)
# ---------------------------------------------------------------------------
def fps_add(a, b):
    return [x ^ y for x, y in zip(a, b)]


def fps_mul(a, b):
    n = len(a)
    res = [0] * n
    for i in range(n):
        if a[i]:
            for j in range(n - i):
                if b[j]:
                    res[i + j] ^= gf_mul(a[i], b[j])
    return res


def fps_inv(a):
    n = len(a)
    check(a[0] != 0, "Non-unit in fps_inv")
    inv0 = gf_inv(a[0])
    res = [0] * n
    res[0] = inv0
    for k in range(1, n):
        s = 0
        for i in range(1, k + 1):
            if a[i] and res[k - i]:
                s ^= gf_mul(a[i], res[k - i])
        res[k] = gf_mul(s, inv0)
    return res


def fps_pow(a, e):
    n = len(a)
    if e < 0:
        return fps_pow(fps_inv(a), -e)
    res = [0] * n
    res[0] = 1
    base = list(a)
    while e > 0:
        if e & 1:
            res = fps_mul(res, base)
        base = fps_mul(base, base)
        e >>= 1
    return res


def fps_const(c, n):
    res = [0] * n
    res[0] = c
    return res


def fps_var(n):
    res = [0] * n
    if n > 1:
        res[1] = 1
    return res


# ---------------------------------------------------------------------------
# Section 3: Theorem 1.3 (ALL K_{4,m,n} and all-odd K_{5,2a+1,2b+1})
# ---------------------------------------------------------------------------
def verify_section3():
    # 3A. Unit-triangular basis rewrite & lowest-monomial distinctness (a=2..7, d=2)
    for a in range(2, 8):
        d = 2
        seen = set()
        items = []
        for j in range(a + d + 1):
            l = max(0, j - d)
            B = min(j, a) - l
            for c in range(-1, B + 1):
                lhs = {}
                for r in range(1 + c + 1):
                    if ((1 + c) & r) == r:
                        p = l + B - c + r
                        lhs[p] = lhs.get(p, 0) ^ 1
                rhs = {}
                for r in range(B - c + 1):
                    if ((B - c) & r) == r:
                        kp = 1 + c + r
                        for m in range(kp + 1):
                            if (kp & m) == m:
                                p = l + m
                                rhs[p] = rhs.get(p, 0) ^ 1
                check({k: v for k, v in lhs.items() if v} == {k: v for k, v in rhs.items() if v}, "Triangularity failed")
                Eu = 2 - j + l + B - c
                Es = l + B - c
                check(Eu >= 0 and Es >= 0 and Eu <= 2 - c, "Exponent bound failed")
                check((Eu, Es) not in seen, "Monomial collision")
                seen.add((Eu, Es))
                items.append((c, Eu))
        for (c1, Eu1) in items:
            for (c2, Eu2) in items:
                if c1 + c2 >= 1:
                    check(Eu1 + Eu2 <= 3, "Total (u,v)-degree > 3")

    # 3B. Moving-terminal boundary identity of Proposition 5.2(b) through order 5 (a=2,3,4)
    rng = random.Random(777)
    N_ORD = 6
    for a in [2, 3, 4]:
        d = 2
        nS, nT = 2 * a + 1, 4
        vals = rng.sample(range(1, FIELD_SIZE), nS + nT)
        S, T = vals[:nS], vals[nS:]
        B_T, C_S = lagrange_weights(T), lagrange_weights(S)
        w = fps_add(fps_const(1, N_ORD), fps_var(N_ORD))
        w_inv = fps_inv(w)
        w_neg = fps_pow(w, -(2 * a + 1))
        q_c = [[rng.randrange(FIELD_SIZE) for _ in range(a + 1)] for _ in range(d)]

        def eval_q(x_fps, y_fps):
            tot = [0] * N_ORD
            xp = fps_const(1, N_ORD)
            for ix in range(d):
                yp = fps_const(1, N_ORD)
                for iy in range(a + 1):
                    if q_c[ix][iy]:
                        tot = fps_add(tot, fps_mul(fps_const(q_c[ix][iy], N_ORD), fps_mul(xp, yp)))
                    yp = fps_mul(yp, y_fps)
                xp = fps_mul(xp, x_fps)
            return tot

        mov_nodes = [fps_mul(fps_const(s, N_ORD), w_inv) for s in S] + [fps_const(t, N_ORD) for t in T]
        mov_lam = []
        for i in range(nS + nT):
            prod = fps_const(1, N_ORD)
            for j in range(nS + nT):
                if i != j:
                    prod = fps_mul(prod, fps_add(mov_nodes[i], mov_nodes[j]))
            mov_lam.append(fps_inv(prod))

        for j in range(a + d + 1):
            l = max(0, j - d)
            bdry_S = [[0] * N_ORD for _ in range(nS)]
            bdry_T = [[0] * N_ORD for _ in range(nT)]
            for ti, t_val in enumerate(T):
                for si, s_val in enumerate(S):
                    g0 = gf_mul(gf_pow(t_val, j - l), gf_pow(s_val, l))
                    q_val = eval_q(fps_const(t_val, N_ORD), fps_const(s_val, N_ORD))[0]
                    num = gf_mul(gf_mul(B_T[ti], C_S[si]), gf_mul(g0, q_val))
                    denom = fps_add(fps_mul(w, fps_const(t_val, N_ORD)), fps_const(s_val, N_ORD))
                    entry = fps_mul(fps_const(num, N_ORD), fps_inv(denom))
                    bdry_S[si] = fps_add(bdry_S[si], entry)
                    bdry_T[ti] = fps_add(bdry_T[ti], entry)
                    for b in [0, 1]:
                        for c in range(-b - 3, -b + 1):
                            m = -b - c
                            if m < N_ORD:
                                gc = gf_mul(gf_mul(gf_pow(t_val, j - l - c), gf_pow(s_val, l)), gf_pow(t_val ^ s_val, c))
                                mult = gf_div(gf_pow(t_val ^ s_val, b - 1), gf_pow(t_val, b))
                                exp_m = gf_mul(gf_mul(gf_mul(B_T[ti], C_S[si]), q_val), gf_mul(mult, gc))
                                check(entry[m] == exp_m, "Moving-boundary Taylor coeff mismatch")
            wl_fac = fps_mul(fps_pow(w, l), w_neg)
            for si, s_val in enumerate(S):
                exp = fps_mul(fps_mul(mov_lam[si], fps_pow(mov_nodes[si], j)), fps_mul(wl_fac, eval_q(mov_nodes[si], fps_const(s_val, N_ORD))))
                check(bdry_S[si] == exp, "Moving horizontal boundary mismatch")
            for ti, t_val in enumerate(T):
                exp = fps_mul(fps_mul(mov_lam[nS + ti], fps_pow(mov_nodes[nS + ti], j)), fps_mul(wl_fac, eval_q(mov_nodes[nS + ti], fps_mul(w, mov_nodes[nS + ti]))))
                check(bdry_T[ti] == exp, "Moving vertical boundary mismatch")

    # 3C. Omitted c>=1 zero boundary, restored b=0 lift, 3-stage diagonal descent (a=3,4)
    for a in [3, 4]:
        d = 2
        nS, nT = 2 * a + 1, 4
        A, B, C, edges, crossings, rot = make_separate_disk_drawing(nS, nT, 3, seed=500 + a)
        R = build_pairing_R(nS + nT + 3, edges, crossings, rot)
        verify_cycle_pairing(nS + nT + 3, edges, R)
        grid_edge = {(v - nS, u): ei for ei, (u, v) in enumerate(edges) if u in A and v in B}
        vals = rng.sample(range(1, FIELD_SIZE), nS + nT)
        S, U_nodes = vals[:nS], vals[nS:]
        b_U, C_S = lagrange_weights(U_nodes), lagrange_weights(S)
        sigma = 0
        for u in U_nodes:
            sigma ^= u
        alpha_c = [rng.randrange(FIELD_SIZE) for _ in range(a)]
        gamma_c = [rng.randrange(FIELD_SIZE) for _ in range(a)]

        def eval_p(coeffs, x):
            res, xp = 0, 1
            for c in coeffs:
                res ^= gf_mul(c, xp)
                xp = gf_mul(xp, x)
            return res

        for j in range(a + d + 1):
            l = max(0, j - d)
            B_cap = min(j, a) - l
            for c in range(1, B_cap + 1):
                bT, bS = [0] * nT, [0] * nS
                for ti, t in enumerate(U_nodes):
                    for si, s in enumerate(S):
                        val = gf_mul(
                            gf_mul(b_U[ti], C_S[si]),
                            gf_mul(gf_mul(gf_pow(t, j - l - c), gf_pow(s, l)), gf_mul(gf_pow(t ^ s, c - 1), eval_p(alpha_c, s))),
                        )
                        bT[ti] ^= val
                        bS[si] ^= val
                check(all(v == 0 for v in bT) and all(v == 0 for v in bS), "Omitted c>=1 boundary nonzero")

        def rand_sym(n):
            M = [[0] * n for _ in range(n)]
            for i in range(n):
                M[i][i] = rng.randrange(FIELD_SIZE)
                for j in range(i + 1, n):
                    M[i][j] = M[j][i] = rng.randrange(FIELD_SIZE)
            return M

        def rand_mat(n):
            return [[rng.randrange(FIELD_SIZE) for _ in range(n)] for _ in range(n)]

        def eval_mat(M, s, Y):
            res, sp = 0, 1
            for row in M:
                Yp = 1
                for val in row:
                    if val:
                        res ^= gf_mul(val, gf_mul(sp, Yp))
                    Yp = gf_mul(Yp, Y)
                sp = gf_mul(sp, s)
            return res

        J00, J11, J10, H_mat = rand_sym(a), rand_sym(a), rand_mat(a), rand_mat(a)
        A_sym = rand_sym(a)

        def eval_J(u, s, v, Y):
            return (
                eval_mat(J00, s, Y)
                ^ gf_mul(u, eval_mat(J10, s, Y))
                ^ gf_mul(v, eval_mat(J10, Y, s))
                ^ gf_mul(gf_mul(u, v), eval_mat(J11, s, Y))
                ^ gf_mul(gf_mul(u, u), eval_mat(H_mat, s, Y))
                ^ gf_mul(gf_mul(v, v), eval_mat(H_mat, Y, s))
            )

        def eval_J1(v, s, Y):
            return eval_mat(J10, s, Y) ^ gf_mul(v, eval_mat(J11, s, Y))

        def eval_H(s, Y):
            return eval_mat(H_mat, s, Y)

        def C_op(col1, col2, fn_sY):
            tot = 0
            for si, s in enumerate(S):
                for Yi, Y in enumerate(S):
                    if R[grid_edge[(col1, si)]][grid_edge[(col2, Yi)]]:
                        tot ^= gf_mul(gf_mul(C_S[si], C_S[Yi]), fn_sY(s, Y))
            return tot

        def L_q(q, A_fn, a_p, g_p):
            tot = 0
            for i, ui in enumerate(U_nodes):
                w = gf_mul(b_U[i], gf_pow(ui, q))
                val = C_op(0, i, lambda s, Y: gf_mul(gf_mul(s ^ Y, A_fn(ui, s, Y)), gf_mul(eval_p(a_p, s), eval_p(g_p, Y))))
                tot ^= gf_mul(w, val)
            return tot

        for q in [0, 1]:
            direct = 0
            for j, vj in enumerate(U_nodes):
                for Yj, Y in enumerate(S):
                    e2 = grid_edge[(j, Yj)]
                    w2 = gf_mul(gf_mul(b_U[j], C_S[Yj]), gf_mul(gf_pow(vj, q), eval_p(gamma_c, Y)))
                    for si, s in enumerate(S):
                        bs = 0
                        for i, ui in enumerate(U_nodes):
                            bs ^= gf_mul(gf_mul(b_U[i], ui), gf_mul(gf_mul(ui ^ vj, s ^ Y), eval_J(ui, s, vj, Y)))
                        bs = gf_mul(bs, gf_mul(C_S[si], eval_p(alpha_c, s)))
                        if R[grid_edge[(0, si)]][e2]:
                            direct ^= gf_mul(bs, w2)
            formula = (
                L_q(q, eval_J1, alpha_c, gamma_c)
                ^ L_q(q + 1, lambda v, s, Y: eval_H(s, Y), alpha_c, gamma_c)
                ^ gf_mul(sigma, L_q(q, lambda v, s, Y: eval_H(s, Y), alpha_c, gamma_c))
            )
            check(direct == formula, "Restored b=0 lift mismatch")

        for p in [0, 1, 2]:
            for q in [0, 1]:
                full_R = 0
                full_Rp = 0
                full_Rpp = 0
                for i, ui in enumerate(U_nodes):
                    for si, s in enumerate(S):
                        e1 = grid_edge[(i, si)]
                        w1 = gf_mul(gf_mul(b_U[i], C_S[si]), gf_mul(gf_pow(ui, p), eval_p(alpha_c, s)))
                        for j, vj in enumerate(U_nodes):
                            for Yj, Y in enumerate(S):
                                if R[e1][grid_edge[(j, Yj)]]:
                                    w2 = gf_mul(gf_mul(b_U[j], C_S[Yj]), gf_mul(gf_pow(vj, q), eval_p(gamma_c, Y)))
                                    ww = gf_mul(gf_mul(w1, w2), s ^ Y)
                                    full_R ^= gf_mul(ww, eval_J(ui, s, vj, Y))
                                    Jp_v = eval_mat(A_sym, s, Y) ^ gf_mul(ui, eval_H(s, Y)) ^ gf_mul(vj, eval_H(Y, s))
                                    full_Rp ^= gf_mul(ww, Jp_v)
                                    full_Rpp ^= gf_mul(ww, eval_mat(A_sym, s, Y))
                c1 = 0 if p == 0 else (
                    L_q(q, lambda v, s, Y: eval_H(s, Y), alpha_c, gamma_c) if p == 1
                    else L_q(q, eval_J1, alpha_c, gamma_c) ^ gf_mul(sigma, L_q(q, lambda v, s, Y: eval_H(s, Y), alpha_c, gamma_c))
                )
                c2 = 0 if q == 0 else L_q(p, lambda v, s, Y: eval_H(s, Y), gamma_c, alpha_c)
                check(full_R == (c1 ^ c2), "Stage 1 descent mismatch")
                check(full_Rp == (L_q(q, lambda v, s, Y: eval_H(s, Y), alpha_c, gamma_c) if p == 2 else 0), "Stage 2 descent mismatch")
                check(full_Rpp == 0, "Stage 3 descent mismatch")

    # 3D. Exact residue formula for D_1 (20 trials)
    a, d = 3, 2
    for _ in range(20):
        coeffs = {}
        for j in range(a + d + 1):
            l = max(0, j - d)
            B = min(j, a) - l
            for c in range(-1, B + 1):
                coeffs[(j, c)] = rng.randrange(FIELD_SIZE)
        s, v, Y, del_val = [rng.randrange(1, FIELD_SIZE) for _ in range(4)]
        one_dvy = 1 ^ gf_mul(gf_mul(del_val, v), Y)
        if one_dvy == 0:
            continue
        u_sub = gf_inv(gf_mul(del_val, s))
        slot2 = gf_mul(gf_pow(del_val, -2), gf_pow(one_dvy, 3))
        V_sub = 0
        D1_s = 0
        for (j, c), cf in coeffs.items():
            l = max(0, j - d)
            B = min(j, a) - l
            if c == -1:
                t1 = gf_mul(gf_mul(gf_pow(del_val, -j + l + B + 1), gf_pow(u_sub, 2 - j + l + B + 1)), gf_pow(s, l + B + 1))
                V_sub ^= gf_mul(cf, gf_mul(t1, slot2))
                D1_s ^= gf_mul(cf, gf_pow(s, j))
        rhs = gf_div(gf_mul(gf_mul(gf_pow(del_val, 2), gf_pow(gf_mul(del_val, s), 2)), V_sub), gf_pow(one_dvy, 3))
        check(D1_s == rhs, "Residue formula mismatch")

    # 3E. End-to-end Condition I full-rank checks on K_{2a+1, 4, 2h+1}
    cases = [
        (2, 2, 1, make_straight_line_drawing, 201),
        (2, 2, 1, make_separate_disk_drawing, 202),
        (2, 2, 1, make_four_ray_integer_drawing, 203),
        (3, 2, 1, make_straight_line_drawing, 204),
        (3, 2, 1, make_separate_disk_drawing, 205),
        (3, 2, 1, make_four_ray_integer_drawing, 206),
        (3, 2, 2, make_straight_line_drawing, 207),
        (3, 2, 2, make_separate_disk_drawing, 208),
        (4, 2, 1, make_separate_disk_drawing, 209),
    ]
    for (a, d, h, fn, seed) in cases:
        check_condition_I(a, d, h, fn, seed)

    print(
        f"[PASS] Section 3: Theorem 1.3 basis rewrite, moving boundary, 3-stage descent, residue, "
        f"and {len(cases)} Condition I checks (K_543..K_943) verified."
    )


# ---------------------------------------------------------------------------
# Section 4: Theorem 1.4 (Five-row families) & Appendix A (K_{2,m,n})
# ---------------------------------------------------------------------------
def verify_section4():
    rng = random.Random(4040)

    # 4A. Characteristic-2 Phi(g) identity at d=5 (20 trials including f0=0 and f1=0)
    d = 5
    N = 10
    for trial in range(20):
        nodes = rng.sample(range(1, FIELD_SIZE), N)
        B = lagrange_weights(nodes)
        L = [[0] * N for _ in range(N)]
        for p in range(N):
            for q in range(p + 1, N):
                bit = rng.randrange(2)
                L[p][q] = bit
                L[q][p] = bit ^ 1
        if trial == 0:
            f0, f1 = 0, rng.randrange(1, FIELD_SIZE)
        elif trial == 1:
            f0, f1 = rng.randrange(1, FIELD_SIZE), 0
        else:
            f0, f1 = rng.randrange(1, FIELD_SIZE), rng.randrange(1, FIELD_SIZE)

        def eval_e(r, x):
            return gf_mul(r ^ x, f0 ^ gf_mul(f1, x))

        def eval_g(r, x):
            return gf_mul(r ^ x, gf_mul(f0 ^ gf_mul(f1, r), f0 ^ gf_mul(f1, x)))

        def C_ij(i, j):
            s = 0
            for p in range(N):
                for q in range(N):
                    if p == q or not L[p][q]:
                        continue
                    w = gf_mul(gf_mul(B[p], B[q]), nodes[p] ^ nodes[q])
                    W = gf_mul(eval_e(nodes[p], nodes[q]), eval_e(nodes[q], nodes[p]))
                    s ^= gf_mul(gf_mul(w, W), gf_mul(gf_pow(nodes[p], i), gf_pow(nodes[q], j)))
            return s

        phi_direct = 0
        for p in range(N):
            for q in range(N):
                if p == q or not L[p][q]:
                    continue
                gpq = eval_g(nodes[p], nodes[q])
                term = gf_mul(gf_mul(B[p], B[q]), gf_mul(nodes[q], gf_mul(gf_pow(nodes[p] ^ nodes[q], 2), gf_mul(gpq, gpq))))
                phi_direct ^= term
        phi_comb = (
            gf_mul(gf_mul(f0, f0), C_ij(0, 2) ^ C_ij(1, 1))
            ^ gf_mul(gf_mul(f0, f1), C_ij(0, 3) ^ C_ij(2, 1))
            ^ gf_mul(gf_mul(f1, f1), C_ij(1, 3) ^ C_ij(2, 2))
        )
        check(phi_direct == phi_comb, "Char-2 Phi(g) identity failed at d=5")
        check(phi_direct != 0, "Phi(g) unexpectedly vanished at d=5")

    # 4B. Five-row zero-basis-change delta-inversion distinctness & weight caps (d=2..12)
    for d in range(2, 13):
        a = 2
        seen = set()
        items = []
        for j in range(d + a + 1):
            l = max(0, j - d)
            B_cap = min(j, a) - l
            for c in range(-1, B_cap + 1):
                Eu = 2 - l - c
                Ex = j - l - c
                check(Eu >= 0 and Ex >= 0 and Eu <= 2 - c and Ex <= d - c, "Five-row exp bound failed")
                check(Ex - Eu == j - 2, "Ex - Eu != j - 2")
                check((Eu, Ex) not in seen, "Five-row monomial collision")
                seen.add((Eu, Ex))
                items.append((c, Eu, Ex))
        for (c1, Eu1, Ex1) in items:
            for (c2, Eu2, Ex2) in items:
                if c1 + c2 >= 1:
                    check(Eu1 + Eu2 <= 3 and Ex1 + Ex2 <= 2 * d - 1, "Five-row total degree failed")
                    check(Ex1 + Eu2 <= d + 1 and Ex2 + Eu1 <= d + 1, "Five-row mixed weight failed")

    # 4C. Natural exterior-cut identity W_{ij}(m) = W_{ii}(m) on arbitrary convex K_{5, 2d} (d=2..5)
    for d in [2, 3, 4, 5]:
        nS, nT = 5, 2 * d
        N_tot = nS + nT
        order = list(range(N_tot))
        rng.shuffle(order)
        # Vertices 0..4 are S, 5..N_tot-1 are T; place in cyclic CCW order `order` on circle
        pos = {v: idx for idx, v in enumerate(order)}
        edges = [(s, t) for s in range(nS) for t in range(nS, N_tot)]
        edge_lookup = {}
        for ei, (u, v) in enumerate(edges):
            edge_lookup[(u, v)] = ei
            edge_lookup[(v, u)] = ei

        def cyc_alt(a1, b1, a2, b2):
            if a1 > b1:
                a1, b1 = b1, a1
            if a2 > b2:
                a2, b2 = b2, a2
            return (a1 < a2 < b1 < b2) or (a2 < a1 < b2 < b1)

        crossings = set()
        for i in range(len(edges)):
            u1, v1 = edges[i]
            for j in range(i + 1, len(edges)):
                u2, v2 = edges[j]
                if len({u1, v1, u2, v2}) == 4 and cyc_alt(pos[u1], pos[v1], pos[u2], pos[v2]):
                    crossings.add((i, j))
                    crossings.add((j, i))
        # Natural exterior cut: CW from outward normal visits decreasing cyclic index mod N_tot
        rot = {}
        for v in range(N_tot):
            pv = pos[v]
            inc = []
            for step in range(1, N_tot):
                nbr = order[(pv - step) % N_tot]
                if (v, nbr) in edge_lookup:
                    inc.append(edge_lookup[(v, nbr)])
            rot[v] = inc
        R = build_pairing_R(N_tot, edges, crossings, rot)
        verify_cycle_pairing(N_tot, edges, R)

        T_nodes = rng.sample(range(1, FIELD_SIZE), nT)
        B_T = lagrange_weights(T_nodes)
        t0_v = nS  # first column vertex
        for i in range(nS):
            for j in range(nS):
                for m in range(2 * d - 1):
                    w_ij = 0
                    w_ii = 0
                    for ti in range(nT):
                        tv = nS + ti
                        wt = gf_mul(B_T[ti], gf_pow(T_nodes[ti], m))
                        if R[edge_lookup[(i, t0_v)]][edge_lookup[(j, tv)]]:
                            w_ij ^= wt
                        if R[edge_lookup[(i, t0_v)]][edge_lookup[(i, tv)]]:
                            w_ii ^= wt
                    check(w_ij == w_ii, f"Convex W_ij != W_ii at d={d}, i={i}, j={j}, m={m}")

    # 4D. Appendix A (K_{2,m,n}): dimension identity (1<=m,n<=30) & full-rank check on K_{2,3,3}, K_{2,4,3}
    for m in range(1, 31):
        for n in range(1, 31):
            check(z_fn(m + 2) * z_fn(n + 2) - m * n == H_harborth(2, m, n), "K_{2,m,n} dim identity failed")
    for (m, n, seed) in [(3, 3, 601), (4, 3, 602)]:
        A, B, C, edges, crossings, rot = make_straight_line_drawing(2, m, n, seed=seed)
        M_sz, N_sz = m + 2, n + 2
        dx, dy = m // 2, (m - 1) // 2
        du, dv = n // 2, (n - 1) // 2
        vals = rng.sample(range(1, FIELD_SIZE), M_sz + N_sz)
        row_x = vals[:M_sz]  # 0..1 are A, 2..m+1 are B
        col_w = vals[M_sz:]  # 0..1 are A, 2..n+1 are C
        mons = [(ix, iu, iy, iv) for ix in range(dx + 1) for iu in range(du + 1) for iy in range(dy + 1) for iv in range(dv + 1)]
        # Build S(2,m,n) basis by slice divisibility at y=s_{a1}, x=s_{a2} by (u+t_{a1})(v+t_{a2})
        # Equivalently: u=t_{a1} or v=t_{a2} must vanish on those two slices.
        s_a1, s_a2 = row_x[0], row_x[1]
        t_a1, t_a2 = col_w[0], col_w[1]
        # Construct constraint rows on mons
        u_pts = col_w[:du + 1]
        v_pts = col_w[:dv + 1]
        x_pts = row_x[:dx + 1]
        y_pts = row_x[:dy + 1]
        c_rows = []
        for xv in x_pts:
            for vv in v_pts:
                c_rows.append([gf_mul(gf_mul(gf_pow(xv, ix), gf_pow(t_a1, iu)), gf_mul(gf_pow(s_a1, iy), gf_pow(vv, iv))) for (ix, iu, iy, iv) in mons])
            for uv in u_pts:
                c_rows.append([gf_mul(gf_mul(gf_pow(xv, ix), gf_pow(uv, iu)), gf_mul(gf_pow(s_a1, iy), gf_pow(t_a2, iv))) for (ix, iu, iy, iv) in mons])
        for yv in y_pts:
            for vv in v_pts:
                c_rows.append([gf_mul(gf_mul(gf_pow(s_a2, ix), gf_pow(t_a1, iu)), gf_mul(gf_pow(yv, iy), gf_pow(vv, iv))) for (ix, iu, iy, iv) in mons])
            for uv in u_pts:
                c_rows.append([gf_mul(gf_mul(gf_pow(s_a2, ix), gf_pow(uv, iu)), gf_mul(gf_pow(yv, iy), gf_pow(t_a2, iv))) for (ix, iu, iy, iv) in mons])
        # Compute nullspace of c_rows = basis of S(2,m,n)
        ncols = len(mons)
        piv_cols, rref = [], []
        for r in c_rows:
            vec = list(r)
            for pcol, prow in zip(piv_cols, rref):
                c = vec[pcol]
                if c:
                    for j in range(pcol, ncols):
                        if prow[j]:
                            vec[j] ^= gf_mul(c, prow[j])
            piv = next((j for j in range(ncols) if vec[j]), -1)
            if piv != -1:
                inv_p = gf_inv(vec[piv])
                for j in range(piv, ncols):
                    if vec[j]:
                        vec[j] = gf_mul(vec[j], inv_p)
                for prow in rref:
                    c = prow[piv]
                    if c:
                        for j in range(piv, ncols):
                            if vec[j]:
                                prow[j] ^= gf_mul(c, vec[j])
                piv_cols.append(piv)
                rref.append(vec)
        piv_set = set(piv_cols)
        S_basis = []
        for fc in range(ncols):
            if fc not in piv_set:
                v = [0] * ncols
                v[fc] = 1
                for pcol, prow in zip(piv_cols, rref):
                    v[pcol] = prow[fc]
                S_basis.append(v)
        H_val = H_harborth(2, m, n)
        check(len(S_basis) == H_val, f"dim S(2,{m},{n}) mismatch")
        # Map each edge of K_{2,m,n} to grid cell (row_idx, col_idx)
        cell = []
        for (u, v) in edges:
            if u < 2 and v >= 2 + m:  # A x C
                cell.append((u, 2 + (v - 2 - m)))
            elif u >= 2 and u < 2 + m and v >= 2 + m:  # B x C
                cell.append((u, 2 + (v - 2 - m)))
            else:  # A x B -> (B-row, A-col)
                cell.append((v, u))
        ev_rows = []
        for (e1, e2) in sorted(crossings):
            r1, c1 = cell[e1]
            r2, c2 = cell[e2]
            xv, uv, yv, vv = row_x[r1], col_w[c1], row_x[r2], col_w[c2]
            mvals = [gf_mul(gf_mul(gf_pow(xv, ix), gf_pow(uv, iu)), gf_mul(gf_pow(yv, iy), gf_pow(vv, iv))) for (ix, iu, iy, iv) in mons]
            row = []
            for bvec in S_basis:
                s = 0
                for bv, mv in zip(bvec, mvals):
                    if bv:
                        s ^= gf_mul(bv, mv)
                row.append(s)
            ev_rows.append(row)
        check(gf_rank(ev_rows, H_val) == H_val, f"ev_D rank drop for K(2,{m},{n})")

    print(
        "[PASS] Section 4: Theorem 1.4 (d=5 Phi(g) identity, five-row delta-inversion d=2..12, "
        "convex W_ij=W_ii d=2..5) and Appendix A (K_{2,m,n}) verified."
    )


def main():
    print("=== Corroboration Suite for Harborth K_{3,m,n}, K_{4,m,n}, All-Odd K_{5,2a+1,2b+1}, and Five-Row Families ===")
    verify_section0()
    verify_section1()
    verify_section2()
    verify_section3()
    verify_section4()
    print("=== ALL CORROBORATION CHECKS PASSED (ZERO FLOATS, ZERO ast.Div, ZERO ast.Assert) ===")


if __name__ == "__main__":
    main()
