#!/usr/bin/env python3
"""
Standalone Zero-Float, Zero-Division, Zero-Assert, Pure-Python Stdlib Verifier for Direction 5:
  Universal Antipodal Shellability & Felsner-Type Straight-Line Obstructions for Harborth's Conjecture.

Zero external packages, zero external files/binaries, zero float literals/calls,
zero `/` or `//` division operators (exact `divmod` + `fractions.Fraction`), zero `assert`.

Sections:
  Sec 1: Exact-integer + exact-Fraction verification of explicit antipodal-free Harborth-attaining
         R^2 straight-line drawings (zero collinear triples, zero adjacent crossings, zero triple
         crossings, exact cr == H, clean == [0, 0, 0], NOT antipodally shellable; optimality
         cr == H follows from separate lower bounds: Ouyang 2025 / harborth-k33n for K_{3,3,3}
         and harborth-k33n / Kleitman + Tutte for K_{3,3,4}):
           - WITNESS_K333_CPF_R2: K_{3,3,3} (9 vertices, 27 edges, cr == 15 == H(3,3,3), min_c == [1,1,1])
           - WITNESS_K334_CPF_R2: K_{3,3,4} (10 vertices, 33 edges, cr == 25 == H(3,3,4), min_c == [2,1,1])
  Sec 2: Exact dynamic antipodal shellability verification (checking c_{uv} == 0 AND exact
         Harborth step conservation cr_cur - cr_next == H(cur) - H(next) at EVERY deletion step)
         across positive Harborth-attaining benchmark families:
           - Harborth 6-ray straight-line family: K_{3,3,3}, K_{3,3,4}, K_{3,4,4}, K_{4,4,4}, K_{4,4,5}, K_{5,5,5}
           - 2-page Harborth-attaining 8-block spine drawing: K_{2,4,4} (cr == 20)
           - WITNESS_K344_F4ALL4_R2: K_{3,4,4} (cr == 40, clean == [0, 4, 0], dynamically shellable!)
           - Theorem A2(b) non-unique Harborth-attaining (optimal within the antipodally shellable
             class) S^2 geodesic witness: K_{12,12,12} (cr == 9180, zero coplanar triples, zero
             triple crossings, clean == [0, 12, 12], min_c == [42, 0, 0], explicit 12-step shelling
             directly to the planar base K_{12, 0, 0}!)
  Sec 3: Exact finite cross-checks of the Lean 4.33.1 AntipodalShellability.lean identities
         (k3N_ge_zInt deletion arithmetic N = 0..40, Htri_step2 for l,m in 0..6, n in 2..8,
         IsPlanarHarborthBase exact vanishing).

Safe under:
    OMP_NUM_THREADS=1 python3 -B -O -W error neon/harborth/scripts/verify_antipodal_shellability_and_obstructions.py
"""
from fractions import Fraction
import itertools
from math import gcd
import time


def require(cond, msg):
    if not cond:
        raise RuntimeError("VERIFICATION FAILURE: " + msg)


def floor_div(a, b):
    q, _ = divmod(a, b)
    return q


def ceil_div(a, b):
    q, _ = divmod(a + b - 1, b)
    return q


def z_fn(k):
    return floor_div(k, 2) * floor_div(k - 1, 2)


def H_fn(l, m, n):
    return (
        z_fn(l) * z_fn(m + n)
        + z_fn(m) * z_fn(l + n)
        + z_fn(n) * z_fn(l + m)
        - z_fn(l) * z_fn(m)
        - z_fn(l) * z_fn(n)
        - z_fn(m) * z_fn(n)
    )


def is_planar_harborth_base(l, m, n):
    return (
        (l <= 2 and m <= 2 and n <= 2)
        or (l <= 1 and m <= 1)
        or (l <= 1 and n <= 1)
        or (m <= 1 and n <= 1)
        or (l == 0 and m <= 2)
        or (l == 0 and n <= 2)
        or (m == 0 and l <= 2)
        or (m == 0 and n <= 2)
        or (n == 0 and l <= 2)
        or (n == 0 and m <= 2)
    )


# ---------------------------------------------------------------------------
# Pure-Integer 2D Straight-Line & 3D Spherical Geodesic Geometry
# ---------------------------------------------------------------------------
def det2(x, y):
    return x[0] * y[1] - x[1] * y[0]


def diff2(a, b):
    return (a[0] - b[0], a[1] - b[1])


def seg_intersect_2d_exact(p1, p2, p3, p4):
    """Exact Fraction intersection point of open segments p1-p2 and p3-p4 (zero floats, zero /)."""
    x1, y1 = p1
    x2, y2 = p2
    x3, y3 = p3
    x4, y4 = p4
    dx1, dy1 = x2 - x1, y2 - y1
    dx2, dy2 = x4 - x3, y4 - y3
    den = dx1 * dy2 - dy1 * dx2
    if den == 0:
        return None
    t_num = (x3 - x1) * dy2 - (y3 - y1) * dx2
    u_num = (x3 - x1) * dy1 - (y3 - y1) * dx1
    if den > 0:
        if 0 < t_num < den and 0 < u_num < den:
            return (Fraction(x1 * den + t_num * dx1, den), Fraction(y1 * den + t_num * dy1, den))
    else:
        if den < t_num < 0 and den < u_num < 0:
            return (Fraction(x1 * den + t_num * dx1, den), Fraction(y1 * den + t_num * dy1, den))
    return None


def audit_2d_good_drawing(name, sizes, pts):
    """Exhaustively certify ALL good-drawing axioms on an R^2 integer straight-line drawing:
       1. Distinct vertices & zero collinear triples (all C(V,3) det2 != 0),
       2. Every independent edge pair crosses <= 1 time & every C_4 crosses <= 1 time,
       3. Zero triple crossings (all crossing points pairwise distinct in Q^2).
       Returns list of crossing edge pairs ((u1,v1), (u2,v2)).
    """
    V = sum(sizes)
    require(len(pts) == V, name + ": wrong vertex count")
    for i in range(V):
        for j in range(i + 1, V):
            require(pts[i] != pts[j], name + ": duplicate vertex")
    for i, j, k in itertools.combinations(range(V), 3):
        require(det2(diff2(pts[j], pts[i]), diff2(pts[k], pts[i])) != 0, name + ": collinear triple")

    v_part = [p for p, sz in enumerate(sizes) for _ in range(sz)]
    edges = [(u, v) for u in range(V) for v in range(u + 1, V) if v_part[u] != v_part[v]]
    cross_pairs = []
    cross_pts = set()
    for i in range(len(edges)):
        u1, v1 = edges[i]
        for j in range(i + 1, len(edges)):
            u2, v2 = edges[j]
            if u1 == u2 or u1 == v2 or v1 == u2 or v1 == v2:
                continue
            ip = seg_intersect_2d_exact(pts[u1], pts[v1], pts[u2], pts[v2])
            if ip is not None:
                require(ip not in cross_pts, name + ": triple crossing at " + str(ip))
                cross_pts.add(ip)
                cross_pairs.append(((u1, v1), (u2, v2)))
    return cross_pairs


def cross3(u, v):
    return (
        u[1] * v[2] - u[2] * v[1],
        u[2] * v[0] - u[0] * v[2],
        u[0] * v[1] - u[1] * v[0],
    )


def dot3(u, v):
    return u[0] * v[0] + u[1] * v[1] + u[2] * v[2]


def det3(a, b, c):
    return dot3(cross3(a, b), c)


def vec_add3(u, v):
    return (u[0] + v[0], u[1] + v[1], u[2] + v[2])


def vec_scale3(k, u):
    return (k * u[0], k * u[1], k * u[2])


def primitive_ray3(v):
    g = gcd(gcd(abs(v[0]), abs(v[1])), abs(v[2]))
    require(g > 0, "zero crossing ray")
    return (floor_div(v[0], g), floor_div(v[1], g), floor_div(v[2], g))


def crossing_ray_s2_strict(a, b, c, d):
    n1 = cross3(a, b)
    n2 = cross3(c, d)
    require(n1 != (0, 0, 0) and n2 != (0, 0, 0), "degenerate geodesic arc")
    w = cross3(n1, n2)
    require(w != (0, 0, 0), "coplanar geodesic arcs")
    sa = dot3(cross3(w, b), n1)
    sb = dot3(cross3(a, w), n1)
    sc = dot3(cross3(w, d), n2)
    sd = dot3(cross3(c, w), n2)
    require(sa != 0 and sb != 0 and sc != 0 and sd != 0, "vertex on non-incident geodesic arc")
    if sa > 0 and sb > 0 and sc > 0 and sd > 0:
        return primitive_ray3(w)
    if sa < 0 and sb < 0 and sc < 0 and sd < 0:
        return primitive_ray3((-w[0], -w[1], -w[2]))
    return None


def audit_s2_good_drawing(name, sizes, pts3):
    """Exhaustively certify ALL good-drawing axioms on an S^2 integer geodesic drawing."""
    V = sum(sizes)
    require(len(pts3) == V, name + ": wrong S^2 vertex count")
    for u, v, w in itertools.combinations(pts3, 3):
        require(det3(u, v, w) != 0, name + ": coplanar 3D triple")
    v_part = [p for p, sz in enumerate(sizes) for _ in range(sz)]
    edges = [(u, v) for u in range(V) for v in range(u + 1, V) if v_part[u] != v_part[v]]
    cross_pairs = []
    rays = set()
    for i in range(len(edges)):
        u1, v1 = edges[i]
        for j in range(i + 1, len(edges)):
            u2, v2 = edges[j]
            if u1 == u2 or u1 == v2 or v1 == u2 or v1 == v2:
                continue
            r = crossing_ray_s2_strict(pts3[u1], pts3[v1], pts3[u2], pts3[v2])
            if r is not None:
                require(r not in rays, name + ": triple crossing at ray " + str(r))
                rays.add(r)
                cross_pairs.append(((u1, v1), (u2, v2)))
    return cross_pairs


# ---------------------------------------------------------------------------
# Dynamic Antipodal-Pair Analysis & Exact Shelling Certificate Verification
# ---------------------------------------------------------------------------
def pair_counts_on_mask(sizes, cross_quads, active_mask):
    l, m, n = sizes
    V = l + m + n
    v_part = [0] * l + [1] * m + [2] * n
    parts = [list(range(0, l)), list(range(l, l + m)), list(range(l + m, V))]
    act_parts = [[v for v in parts[p] if (active_mask >> v) & 1] for p in range(3)]
    pc = {}
    for p in range(3):
        for u, v in itertools.combinations(act_parts[p], 2):
            pc[(p, u, v)] = 0
    active_cr = 0
    for a, b, c, d in cross_quads:
        if not (
            ((active_mask >> a) & 1)
            and ((active_mask >> b) & 1)
            and ((active_mask >> c) & 1)
            and ((active_mask >> d) & 1)
        ):
            continue
        active_cr += 1
        for x in (a, b):
            for y in (c, d):
                if v_part[x] == v_part[y]:
                    u, v = (x, y) if x < y else (y, x)
                    pc[(v_part[x], u, v)] += 1
    return act_parts, pc, active_cr


def find_shelling_seq(sizes, cross_quads):
    """Exact memoized recursive search for a dynamic antipodal shelling sequence to a planar base."""
    V = sum(sizes)
    full_mask = (1 << V) - 1
    memo = {}

    def dfs(mask):
        if mask in memo:
            return memo[mask]
        act_parts, pc, _ = pair_counts_on_mask(sizes, cross_quads, mask)
        la, mb, nc = len(act_parts[0]), len(act_parts[1]), len(act_parts[2])
        if is_planar_harborth_base(la, mb, nc):
            memo[mask] = (True, [])
            return memo[mask]
        cands = []
        for p in range(3):
            if len(act_parts[p]) >= 2:
                for u, v in itertools.combinations(act_parts[p], 2):
                    if pc[(p, u, v)] == 0:
                        cands.append((p, u, v))
        for p, u, v in cands:
            nmask = mask ^ (1 << u) ^ (1 << v)
            ok, rest = dfs(nmask)
            if ok:
                memo[mask] = (True, [(p, u, v)] + rest)
                return memo[mask]
        memo[mask] = (False, [])
        return memo[mask]

    return dfs(full_mask)


def verify_shelling_sequence(name, sizes, cross_quads, seq, expect_tight_H=True):
    """Independently verify EVERY step of a shelling sequence:
       - u, v are active in part p and c_{uv} == 0 in the current subdrawing,
       - if expect_tight_H: cr_cur - cr_next == H(cur) - H(next) at every single step,
       - terminal triple satisfies is_planar_harborth_base and H == 0.
    """
    V = sum(sizes)
    mask = (1 << V) - 1
    for step_idx, (p, u, v) in enumerate(seq):
        act_parts, pc, cr_cur = pair_counts_on_mask(sizes, cross_quads, mask)
        cur_sz = (len(act_parts[0]), len(act_parts[1]), len(act_parts[2]))
        require(u in act_parts[p] and v in act_parts[p] and u < v, name + ": invalid peel pair at step " + str(step_idx))
        require(pc[(p, u, v)] == 0, name + ": peeled pair not crossing-free at step " + str(step_idx))
        mask = mask ^ (1 << u) ^ (1 << v)
        act_next, _, cr_next = pair_counts_on_mask(sizes, cross_quads, mask)
        next_sz = (len(act_next[0]), len(act_next[1]), len(act_next[2]))
        h_diff = H_fn(*cur_sz) - H_fn(*next_sz)
        cr_diff = cr_cur - cr_next
        require(cr_diff >= h_diff, name + ": peeled fewer crossings than H-step")
        if expect_tight_H:
            require(cr_diff == h_diff, name + ": optimal shelling step not tight at step " + str(step_idx))
    act_end, _, cr_end = pair_counts_on_mask(sizes, cross_quads, mask)
    end_sz = (len(act_end[0]), len(act_end[1]), len(act_end[2]))
    require(is_planar_harborth_base(*end_sz), name + ": terminal triple not a planar base: " + str(end_sz))
    require(H_fn(*end_sz) == 0, name + ": terminal H != 0")
    if expect_tight_H:
        require(cr_end == 0, name + ": optimal terminal cr != 0")
    return end_sz


# ---------------------------------------------------------------------------
# Embedded Exact Integer Witnesses
# ---------------------------------------------------------------------------
WITNESS_K333_CPF_R2 = [
    (10999, 14758), (-1516, 785), (8981, -15274),
    (4592, 5960), (4483, -9112), (-18505, -3098),
    (5203, -2339), (-12134, -968), (13181, 21228),
]

WITNESS_K334_CPF_R2 = [
    (26116, -6607), (3122, -2424), (2765, -9112),
    (-1622, 1196), (8479, -4193), (-6727, 6046),
    (3040, -5374), (11857, -4554), (-2614, 2426), (8928, -25333),
]

WITNESS_K344_F4ALL4_R2 = [
    (83447, -40469), (630837, 313571), (26049, 70900),
    (114647, 55178), (-398182, 256079), (-81682, 111683), (109078, 34556),
    (10566, 82185), (146678, 89026), (83501, -30855), (164819, -814651),
]


def make_int_harborth_6ray(l, m, n):
    """Exact integer rectilinear 6-ray Harborth drawing of K_{l,m,n}."""
    dirs = [(1000, 0), (-500, 866), (-500, -866)]
    pts = []
    for p, sz in enumerate((l, m, n)):
        dx, dy = dirs[p]
        nx, ny = -dy, dx
        h1 = ceil_div(sz, 2)
        h2 = sz - h1
        for i in range(h1):
            rad = 1000 + 200 * i
            eps = 3 * (i + 1) * (i + 1) + (p + 1)
            pts.append((rad * dx + eps * nx, rad * dy + eps * ny))
        for i in range(h2):
            rad = 100000 + 20000 * i
            eps = 3 * (i + 1) * (i + 1) + (p + 2)
            pts.append((-rad * dx + eps * nx, -rad * dy + eps * ny))
    return pts


def build_a2b_k12_cloud():
    """Exact integer S^2 geodesic cloud for Theorem A2(b) K_{12,12,12} (cr == 9180 == H)."""
    T1 = [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]
    O1 = [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)]
    OR = [
        (20, 1, 2), (-20, -1, -2),
        (-2, 20, 1), (2, -20, -1),
        (1, -2, 20), (-1, 2, -20),
    ]
    TA = [(-45, 81, -36), (-39, -82, 42), (-36, -81, -45), (-42, 82, 39)]
    TB = [(0, -43, 90), (0, -58, -81), (-41, 0, -91), (-81, 0, 58), (-28, 96, 0), (-91, -41, 0)]
    TC = [(-8, -35, 93), (11, -57, -81), (-35, 1, -94), (-81, -11, 57), (-57, 81, 11), (-35, -93, -8)]

    def jitter(idx):
        return (
            (idx * 17 + 11) * (1 if (idx & 1) == 0 else -1),
            (idx * 29 + 23) * (1 if (floor_div(idx, 2) & 1) == 0 else -1),
            (idx * 43 + 37) * (1 if (floor_div(idx, 3) & 1) == 0 else -1),
        )

    def make_part(base_pts, tangs, mults, offset):
        S_BIG = 10 ** 12
        S_MIC = 10 ** 3
        S_BAS = 10 ** 60
        S_CLN = 10 ** 40
        out = []
        for i, (b, t, sz) in enumerate(zip(base_pts, tangs, mults)):
            bj = vec_add3(vec_scale3(S_BIG, b), vec_scale3(S_MIC, jitter(offset + i)))
            bs = vec_scale3(S_BAS, bj)
            for m in range(sz):
                sh = vec_scale3(S_CLN * (2 * m + 1 - sz), t)
                bd = (m * m * 3 + i + 1, m * m * 5 + 2, m * m * 7 + 3)
                out.append(vec_add3(vec_add3(bs, sh), bd))
        return out

    PA = make_part(T1, TA, [3, 3, 3, 3], 0)
    PB = make_part(O1, TB, [2, 2, 2, 2, 2, 2], 100)
    PC = make_part(OR, TC, [2, 2, 2, 2, 2, 2], 200)
    return PA + PB + PC


# ---------------------------------------------------------------------------
# Verification Sections
# ---------------------------------------------------------------------------
def verify_section_1():
    print("=== Section 1: Explicit Antipodal-Free Harborth-Attaining R^2 Straight-Line Obstructions ===", flush=True)
    specs = [
        ("WITNESS_K333_CPF_R2", (3, 3, 3), WITNESS_K333_CPF_R2, 15, [1, 1, 1]),
        ("WITNESS_K334_CPF_R2", (3, 3, 4), WITNESS_K334_CPF_R2, 25, [2, 1, 1]),
    ]
    for name, sz, pts, exp_cr, exp_minc in specs:
        pairs = audit_2d_good_drawing(name, sz, pts)
        quads = [(e1[0], e1[1], e2[0], e2[1]) for e1, e2 in pairs]
        full_mask = (1 << sum(sz)) - 1
        _, pc, cr = pair_counts_on_mask(sz, quads, full_mask)
        clean = [sum(1 for (pp, u, v), val in pc.items() if pp == p and val == 0) for p in range(3)]
        minc = [min(val for (pp, u, v), val in pc.items() if pp == p) for p in range(3)]
        require(cr == exp_cr and cr == H_fn(*sz), name + ": crossing count mismatch")
        require(clean == [0, 0, 0], name + ": expected 0 clean pairs, got " + str(clean))
        require(minc == exp_minc, name + ": min_c mismatch: " + str(minc))
        ok_sh, _ = find_shelling_seq(sz, quads)
        require(not ok_sh, name + ": antipodal-free drawing should NOT be shellable")
        n_edges = sz[0] * sz[1] + sz[0] * sz[2] + sz[1] * sz[2]
        print(
            "  [PASS] %-20s | K_{%d,%d,%d} (%d verts, %d edges) | cr==%d==H | 0 collinear, 0 triple cr | clean=%s | min_c=%s | shellable=False"
            % (name, sz[0], sz[1], sz[2], sum(sz), n_edges, cr, str(clean), str(minc)),
            flush=True,
        )


def verify_section_2():
    print("=== Section 2: Dynamic Antipodal Shellability of Harborth-Attaining Benchmark Families ===", flush=True)

    # 2A. Harborth 6-ray straight-line family K_{3,3,3}..K_{5,5,5}
    for sz in [(3, 3, 3), (3, 3, 4), (3, 4, 4), (4, 4, 4), (4, 4, 5), (5, 5, 5)]:
        pts = make_int_harborth_6ray(*sz)
        pairs = audit_2d_good_drawing("Harborth_6ray" + str(sz), sz, pts)
        quads = [(e1[0], e1[1], e2[0], e2[1]) for e1, e2 in pairs]
        require(len(quads) == H_fn(*sz), "Harborth 6-ray cr != H")
        ok, seq = find_shelling_seq(sz, quads)
        require(ok, "Harborth 6-ray not shellable on " + str(sz))
        end_sz = verify_shelling_sequence("Harborth_6ray" + str(sz), sz, quads, seq, expect_tight_H=True)
        print(
            "  [PASS] Harborth_6ray K_{%d,%d,%d} | cr==%d==H | 0 collinear, 0 triple cr | shelled in %d tight steps -> %s (H=0)"
            % (sz[0], sz[1], sz[2], len(quads), len(seq), str(end_sz)),
            flush=True,
        )

    # 2B. 2-Page Harborth-optimal K_{2,4,4} (8-block spine, cr == 20)
    h_blocks = [
        ("A1", 0), ("B1", 2), ("C1", 6), ("C1", 7), ("B2", 3),
        ("A2", 1), ("B3", 4), ("C2", 8), ("C2", 9), ("B4", 5),
    ]
    p_base = {
        ("A1", "C1"): 0, ("C1", "A2"): 1, ("A2", "C2"): 0, ("A1", "C2"): 1,
        ("A1", "B1"): 0, ("B1", "C1"): 0, ("B1", "A2"): 1, ("B1", "C2"): 1,
        ("A1", "B2"): 0, ("C1", "B2"): 1, ("B2", "A2"): 1, ("B2", "C2"): 0,
        ("A1", "B3"): 1, ("C1", "B3"): 1, ("A2", "B3"): 0, ("B3", "C2"): 0,
        ("A1", "B4"): 1, ("C1", "B4"): 0, ("A2", "B4"): 0, ("C2", "B4"): 1,
    }
    pos_sp = {v: idx for idx, (_, v) in enumerate(h_blocks)}
    blk_of = {v: bn for bn, v in h_blocks}
    vp244 = [0, 0, 1, 1, 1, 1, 2, 2, 2, 2]
    e244 = [(u, v) for u in range(10) for v in range(u + 1, 10) if vp244[u] != vp244[v]]
    ep244 = {
        e: (
            p_base[(blk_of[e[0]], blk_of[e[1]])]
            if (blk_of[e[0]], blk_of[e[1]]) in p_base
            else p_base[(blk_of[e[1]], blk_of[e[0]])]
        )
        for e in e244
    }
    q244 = []
    for i in range(len(e244)):
        u1, v1 = e244[i]
        a1, b1 = (pos_sp[u1], pos_sp[v1]) if pos_sp[u1] < pos_sp[v1] else (pos_sp[v1], pos_sp[u1])
        for j in range(i + 1, len(e244)):
            u2, v2 = e244[j]
            if u1 == u2 or u1 == v2 or v1 == u2 or v1 == v2 or ep244[(u1, v1)] != ep244[(u2, v2)]:
                continue
            a2, b2 = (pos_sp[u2], pos_sp[v2]) if pos_sp[u2] < pos_sp[v2] else (pos_sp[v2], pos_sp[u2])
            if (a1 < a2 < b1 < b2) or (a2 < a1 < b2 < b1):
                q244.append((u1, v1, u2, v2))
    require(len(q244) == 20 == H_fn(2, 4, 4), "2-page Harborth K_{2,4,4} cr != 20")
    ok2p, seq2p = find_shelling_seq((2, 4, 4), q244)
    require(ok2p, "2-page Harborth K_{2,4,4} not shellable")
    end2p = verify_shelling_sequence("2page_Harborth_K244", (2, 4, 4), q244, seq2p, expect_tight_H=True)
    print(
        "  [PASS] 2page_Harborth K_{2,4,4} | cr==20==H | shelled in %d tight steps -> %s (H=0)"
        % (len(seq2p), str(end2p)),
        flush=True,
    )

    # 2C. WITNESS_K344_F4ALL4_R2 (cr == 40, clean == [0, 4, 0], dynamically shellable!)
    p344 = audit_2d_good_drawing("WITNESS_K344_F4ALL4_R2", (3, 4, 4), WITNESS_K344_F4ALL4_R2)
    q344 = [(e1[0], e1[1], e2[0], e2[1]) for e1, e2 in p344]
    _, pc344, cr344 = pair_counts_on_mask((3, 4, 4), q344, (1 << 11) - 1)
    cl344 = [sum(1 for (pp, u, v), val in pc344.items() if pp == p and val == 0) for p in range(3)]
    require(cr344 == 40 == H_fn(3, 4, 4) and cl344 == [0, 4, 0], "WITNESS_K344_F4ALL4_R2 mismatch")
    ok344, seq344 = find_shelling_seq((3, 4, 4), q344)
    require(ok344, "WITNESS_K344_F4ALL4_R2 not shellable")
    end344 = verify_shelling_sequence("WITNESS_K344_F4ALL4_R2", (3, 4, 4), q344, seq344, expect_tight_H=True)
    print(
        "  [PASS] WITNESS_K344_F4ALL4_R2 K_{3,4,4} | cr==40==H | clean=%s | shelled in %d tight steps -> %s (H=0)"
        % (str(cl344), len(seq344), str(end344)),
        flush=True,
    )

    # 2D. Theorem A2(b) non-unique optimal S^2 geodesic witness K_{12,12,12} (cr == 9180)
    #     Explicit 12-step shelling: peel the 6 opposite pairs in B (12..23) and 6 opposite pairs in C (24..35)!
    pts12 = build_a2b_k12_cloud()
    p12 = audit_s2_good_drawing("Theorem_A2b_K12", (12, 12, 12), pts12)
    q12 = [(e1[0], e1[1], e2[0], e2[1]) for e1, e2 in p12]
    _, pc12, cr12 = pair_counts_on_mask((12, 12, 12), q12, (1 << 36) - 1)
    cl12 = [sum(1 for (pp, u, v), val in pc12.items() if pp == p and val == 0) for p in range(3)]
    mc12 = [min(val for (pp, u, v), val in pc12.items() if pp == p) for p in range(3)]
    require(cr12 == 9180 == H_fn(12, 12, 12), "Theorem A2(b) cr != 9180")
    require(cl12 == [0, 12, 12] and mc12 == [42, 0, 0], "Theorem A2(b) clean/min_c mismatch")
    # Opposite octahedron clusters: (0,1), (2,3), (4,5), each of size 2 => pairs (0,2),(1,3),(4,6),(5,7),(8,10),(9,11)
    seq12 = []
    for base_off, part_id in ((12, 1), (24, 2)):
        for c_pair in (0, 4, 8):
            seq12.append((part_id, base_off + c_pair, base_off + c_pair + 2))
            seq12.append((part_id, base_off + c_pair + 1, base_off + c_pair + 3))
    end12 = verify_shelling_sequence("Theorem_A2b_K12", (12, 12, 12), q12, seq12, expect_tight_H=True)
    require(end12 == (12, 0, 0), "Theorem A2(b) expected terminal K_{12,0,0}")
    print(
        "  [PASS] Theorem A2(b) K_{12,12,12} | cr==9180==H | 0 coplanar, 0 triple cr | clean=%s | min_c=%s | shelled in 12 tight steps -> %s (H=0)"
        % (str(cl12), str(mc12), str(end12)),
        flush=True,
    )


def verify_section_3():
    print("=== Section 3: Exact Finite Cross-Checks of Lean 4.33.1 Kernel Identities ===", flush=True)
    # 3A. Elementary Kuratowski -> all-N K_{3,N} deletion induction (N = 0..40)
    cr_lb = [0, 0, 0, 1]
    for N in range(4, 41):
        cr_lb.append(ceil_div(N * cr_lb[N - 1], N - 2))
        require(cr_lb[N] == z_fn(N), "k3N deletion induction mismatch at N=" + str(N))

    # 3B. Htri_step2 for ALL 0 <= l, m <= 6, 2 <= n <= 8 (including l=0 or m=0!)
    step_checks = 0
    for l in range(7):
        for m in range(7):
            for n in range(2, 9):
                lhs = H_fn(l, m, n) - H_fn(l, m, n - 2)
                rhs = (n - 2) * z_fn(l + m) + m * z_fn(l) + l * z_fn(m)
                require(lhs == rhs, "Htri_step2 mismatch")
                step_checks += 1

    # 3C. Planar base exact vanishing for all 0 <= l, m, n <= 8
    base_checks = 0
    for l in range(9):
        for m in range(9):
            for n in range(9):
                if is_planar_harborth_base(l, m, n):
                    require(H_fn(l, m, n) == 0, "Planar base H != 0 at " + str((l, m, n)))
                    base_checks += 1

    print(
        "  [PASS] k3N_ge_zInt (N=0..40 exact == z(N)), Htri_step2 (%d triples including l=0/m=0), IsPlanarHarborthBase (%d zero triples)"
        % (step_checks, base_checks),
        flush=True,
    )


def main():
    t0 = time.monotonic_ns()
    verify_section_1()
    verify_section_2()
    verify_section_3()
    dt_ms = floor_div(time.monotonic_ns() - t0, 1000000)
    print("", flush=True)
    print(
        "ALL SECTIONS PASSED 100%%! Direction 5 Antipodal Shellability & Felsner-Type Straight-Line Obstructions VERIFIED (%d ms)"
        % dt_ms,
        flush=True,
    )


if __name__ == "__main__":
    main()
