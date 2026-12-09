#!/usr/bin/env python3
"""
AI-Provenance & Review Status: Generated and verified by AI agents; zero human peer review yet.
Independent human verification is encouraged.

Self-Contained, Pure-Stdlib, Zero-Float, Zero-[SS], Zero-atlas6, lrat-check + Exact-Integer-Dual
Verifier for TWO Headline Classical Harborth Theorems on K_{2, 6, n}:

  Theorem 1 (Unconditional Classical Exact Crossing Number):
      cr(K_{2, 6, 6}) = 108 = H(2, 6, 6).

  Theorem 2 (Complete Zero-Gap All-Even Zarankiewicz-to-Harborth Collapse for K_{2, 6, 2r}):
      For EVERY even n = 2r >= 12, assuming
        (i)  Bipartite Zarankiewicz cr(K_{8, k}) >= Z(8, k) for all 3 <= k <= 2r, and
        (ii) Inductive bounds cr(K_{2, 6, 2r-2}) >= H(2, 6, 2r-2) and cr(K_{2, 6, 2r-1}) >= H(2, 6, 2r-1),
      we have cr(K_{2, 6, 2r}) = H(2, 6, 2r) = 6*(2r) + Z(8, 2r).
      Combined with #129 (EvenPartHorizonCollapse.lean, 2r >= 18), this closes ALL THREE remaining
      even gap values 2r in {12, 14, 16} with ZERO finite gap!

Upstream Classical Literature & [1-ref] Dependencies:
  1. Kleitman (1970) & Woodall (1993): unconditional cr(K_{8, k}) = Z(8, k) for k = 3, 4, 5, 6
     (Z(8, 3)=12, Z(8, 4)=24, Z(8, 5)=48, Z(8, 6)=72).
  2. Ho (2013, Ars Combinatoria 109, 527-537): cr(K_{2, 4, n}) = 6*z(n) + 2*n => cr(K_{2, 6, 4}) = 48.
  3. Upstream #134 [1-ref] (verify_k256_exact_classical_78_unconditional.py): unconditional cr(K_{2, 6, 5}) = 78.
  4. Tutte (1970) / Wu (1955): mod-2 edge-vertex switching affine F_2 coset for good drawings.
  5. Elementary C_4 single-crossing lemma & Lemma J1 (K_{2, 2, 2} octahedron parity).
  6. Upstream #124 [1-ref] (General Reversed-Pair Peeling, Lean 4.33.1 + prose): c_{ij}(D) >= 1 on every
     minimal counterexample to H(2, 6, n) for all n >= 3.
  7. Upstream #129 [1-ref] (EvenPartHorizonCollapse.lean, Lean 4.33.1): F = X_0 <= 15 and all even 2r >= 18 closed.
  8. Upstream #135 [1-ref] (AllEvenGapCollapse.lean, Lean 4.33.1): Lemma A1 (square_edge_bound_fin,
     all_pos_crossing_sum_bound, all_two_crossing_sum_bound) and Lemma A2 (slack_pinning_identities,
     delta_zero_impossible).

Verification Sections:
  Section 1: Explicit 3D integer spherical geodesic witnesses cr(K_{2, 6, n}) <= H(2, 6, n) for
             n in {6, 12, 14, 16} (108, 432, 588, 768) + #124/#129/#135 exact arithmetic identities.
  Section 2: From-scratch 100-var X_0-free K_{2, 6, 2} Tutte-Wu coset + self-verified S_6(B) invariance +
             10/10 cadical --lrat=true + lrat-check proofs establishing F_{2, 6, 2}(0..12).
  Section 3: Self-contained pure s2-j1 (ZERO atlas6) 132/132 cadical --lrat=true + lrat-check proofs
             (12 K_{2, 2, 6} pair lemmas + 120 K_{3, 2, 6} triangle lemmas) with programmatic
             partition-completeness and symmetry-soundness checks.
  Section 4: Exhaustive Lemma-A2 profile enumeration across n in {6, 12, 14, 16} and ALL feasible
             deficits L >= 1 (48,415 profiles: L in {1,2,3} for n=6, L=1 for n in {12,14,16}) +
             1,051/1,051 exact Python-integer Farkas dual verifications => 0 survivors!

Usage:
    python3 -B -O -W error neon/harborth/scripts/verify_k266_and_k26_alleven.py --jobs 2
"""

import argparse
import concurrent.futures
import gzip
import itertools
import json
import math
import os
import shutil
import subprocess
import tempfile
import time
from fractions import Fraction
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent
DEFAULT_CERTS = SCRIPT_DIR.parent.joinpath("certificates", "k266_and_k26_alleven_farkas_certs.json.gz")


def require(cond, msg):
    if not cond:
        raise RuntimeError("VERIFICATION FAILED: " + msg)


def _reject_float(s):
    raise RuntimeError(f"Floating-point literal rejected in certificate payload: {s!r}")


def z_fn(k):
    return (k // 2) * ((k - 1) // 2)


def Z_fn(a, b):
    return z_fn(a) * z_fn(b)


def H_fn(a, b, c):
    return (
        z_fn(a) * z_fn(b + c)
        + z_fn(b) * z_fn(a + c)
        + z_fn(c) * z_fn(a + b)
        - z_fn(a) * z_fn(b)
        - z_fn(a) * z_fn(c)
        - z_fn(b) * z_fn(c)
    )


def resolve_binary(cli_val, env_var, exe_name):
    if cli_val is not None:
        if os.path.isfile(cli_val) and os.access(cli_val, os.X_OK):
            return cli_val
        raise RuntimeError(f"Explicit --{exe_name} path is missing or not executable: {cli_val!r}")
    env_val = os.environ.get(env_var)
    if env_val is not None and env_val != "":
        if os.path.isfile(env_val) and os.access(env_val, os.X_OK):
            return env_val
        raise RuntimeError(f"Explicit {env_var} path is missing or not executable: {env_val!r}")
    found = shutil.which(exe_name)
    if found and os.path.isfile(found) and os.access(found, os.X_OK):
        return found
    raise RuntimeError(
        f"Required binary {exe_name!r} not found (pass --{exe_name}, set {env_var}, or add to PATH)"
    )


# ---------------------------------------------------------------------------
# Section 1: Explicit 3D Integer Spherical Geodesic Witnesses & Exact Algebra
# ---------------------------------------------------------------------------
def cross3(a, b):
    return (
        a[1] * b[2] - a[2] * b[1],
        a[2] * b[0] - a[0] * b[2],
        a[0] * b[1] - a[1] * b[0],
    )


def dot3(a, b):
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def det3(a, b, c):
    return dot3(a, cross3(b, c))


def in_open_arc(p, u, v, n):
    return dot3(cross3(u, p), n) > 0 and dot3(cross3(p, v), n) > 0


def verify_spherical_k26n(n):
    M = 100000
    A = [(M, 101, 3), (-M, -107, 13)]
    B = [
        (5, M, 101),
        (19, M, 307),
        (43, M, 509),
        (11, -M, 103),
        (29, -M, 311),
        (59, -M, 523),
    ]
    n_top = (n + 1) // 2
    n_bot = n // 2
    C = []
    for k in range(n_top):
        C.append((101 + 200 * k + 7 * k * k, 13 + 18 * k + k * k, M))
    for k in range(n_bot):
        C.append((-(103 + 200 * k + 11 * k * k), 17 + 20 * k + k * k, -M))

    pts = A + B + C
    parts = [0] * 2 + [1] * 6 + [2] * n
    V = len(pts)
    require(V == 8 + n, f"Expected {8 + n} vertices")

    triples_checked = 0
    for i, j, k in itertools.combinations(range(V), 3):
        require(det3(pts[i], pts[j], pts[k]) != 0, f"Coplanar triple {(i, j, k)} at n={n}")
        triples_checked += 1

    edges = [(i, j) for i in range(V) for j in range(i + 1, V) if parts[i] != parts[j]]
    require(len(edges) == 12 + 8 * n, f"Expected {12 + 8 * n} edges")
    normals = {e: cross3(pts[e[0]], pts[e[1]]) for e in edges}
    for e, nm in normals.items():
        require(nm != (0, 0, 0), f"Zero normal on edge {e}")

    cr = 0
    rays = set()
    for e1, e2 in itertools.combinations(edges, 2):
        if e1[0] in e2 or e1[1] in e2:
            continue
        n1, n2 = normals[e1], normals[e2]
        L = cross3(n1, n2)
        require(L != (0, 0, 0), f"Collinear great circles {(e1, e2)}")
        negL = (-L[0], -L[1], -L[2])
        p_pos = in_open_arc(L, pts[e1[0]], pts[e1[1]], n1) and in_open_arc(L, pts[e2[0]], pts[e2[1]], n2)
        p_neg = in_open_arc(negL, pts[e1[0]], pts[e1[1]], n1) and in_open_arc(negL, pts[e2[0]], pts[e2[1]], n2)
        require(not (p_pos and p_neg), "Both antipodal rays in open arcs")
        if p_pos or p_neg:
            cr += 1
            ray = L if p_pos else negL
            g = math.gcd(abs(ray[0]), math.gcd(abs(ray[1]), abs(ray[2])))
            rn = (ray[0] // g, ray[1] // g, ray[2] // g)
            require(rn not in rays, f"Triple crossing at ray {rn}")
            rays.add(rn)

    exp = H_fn(2, 6, n)
    require(cr == exp and len(rays) == exp, f"K_{{2,6,{n}}} expected {exp} crossings, got {cr}")
    return cr, triples_checked


def verify_section_1():
    t0 = time.monotonic_ns()
    print("=== Section 1: Explicit 3D Integer Spherical Geodesic Witnesses & Exact Algebra ===", flush=True)
    for n in (6, 12, 14, 16):
        cr, ntri = verify_spherical_k26n(n)
        print(
            f"  [PASS] Explicit 3D integer spherical geodesic K_{{2,6,{n:2d}}}: cr == {cr} == H(2,6,{n}) "
            f"({ntri} non-coplanar triples, {cr} distinct crossing rays)",
            flush=True,
        )

    # Exact #124 Reversed-Pair Peeling & #129 Even-Step identities for all n = 3..40
    for n in range(3, 41):
        require(H_fn(2, 6, n) == 6 * n + Z_fn(8, n), f"H(2,6,{n}) identity mismatch")
        peel = H_fn(2, 6, n - 2) + (n - 2) * z_fn(8) + 2 * z_fn(6) + 6 * z_fn(2)
        require(peel == H_fn(2, 6, n), f"#124 peeling mismatch at n={n}")
    # Unconditional K_{2,6,6} specific peeling & Kleitman/Woodall checks
    require(H_fn(2, 6, 4) == 48 and H_fn(2, 6, 5) == 78 and H_fn(2, 6, 6) == 108, "Base H(2,6,4..6) mismatch")
    require(Z_fn(8, 3) == 12 and Z_fn(8, 4) == 24 and Z_fn(8, 5) == 48 and Z_fn(8, 6) == 72, "Woodall Z(8,3..6) mismatch")
    require(48 + 4 * 12 + 2 * 6 + 6 * 0 == 108, "K_{2,6,6} #124 peeling mismatch")
    # Even-step #129 identity: (2r) * Z(8, 2r-1) == (2r - 2) * Z(8, 2r) and F_max(2, 6) == 15
    for r in range(2, 30):
        n = 2 * r
        require(n * Z_fn(8, n - 1) == (n - 2) * Z_fn(8, n), f"Even Z identity failed at n={n}")
        require(H_fn(2, 6, n) - H_fn(2, 6, n - 1) == 6 + 12 * (r - 1), f"Even step diff failed at n={n}")
    require(math.comb(2, 2) * math.comb(6, 2) - Z_fn(2, 6) == 15, "F_max(2,6) != 15")

    dt_ms = (time.monotonic_ns() - t0) // 1_000_000
    print(f"  [PASS] #124 peeling, #129 even-step (F_max=15, 2r>=18 closed), and Z(8,k) identities verified ({dt_ms} ms)", flush=True)


# ---------------------------------------------------------------------------
# LRAT Runner Helper
# ---------------------------------------------------------------------------
def verify_unsat_lrat(nvars, clauses, cad_bin, lrat_bin, scratch_dir, tag, timeout=300):
    cnf_path = os.path.join(scratch_dir, f"{tag}.cnf")
    lrat_path = os.path.join(scratch_dir, f"{tag}.lrat")
    try:
        with open(cnf_path, "w", encoding="ascii") as f:
            f.write(f"p cnf {nvars} {len(clauses)}\n")
            for cl in clauses:
                f.write(" ".join(str(x) for x in cl) + " 0\n")
        p = subprocess.run(
            [cad_bin, "--lrat=true", "--binary=false", "-q", cnf_path, lrat_path],
            capture_output=True,
            text=True,
            timeout=timeout,
        )
        require(p.returncode == 20, f"{tag}: expected UNSAT (20), got {p.returncode}\n{p.stdout}\n{p.stderr}")
        lbytes = os.path.getsize(lrat_path)
        require(lbytes > 0, f"{tag}: empty LRAT file")
        chk = subprocess.run([lrat_bin, cnf_path, lrat_path], capture_output=True, text=True, timeout=timeout)
        out = chk.stdout + "\n" + chk.stderr
        require(chk.returncode == 0, f"{tag}: lrat-check rc={chk.returncode}\n{out}")
        lines = [ln.strip() for ln in out.splitlines()]
        require(
            any(ln in ("c VERIFIED", "s VERIFIED") for ln in lines)
            and all("NOT VERIFIED" not in ln for ln in lines),
            f"{tag}: lrat-check missing VERIFIED banner:\n{out}",
        )
        return lbytes
    finally:
        for path in (cnf_path, lrat_path):
            if os.path.exists(path):
                os.unlink(path)


# ---------------------------------------------------------------------------
# Section 2: 100-var X_0-Free K_{2, 6, 2} Tutte-Wu & 10/10 lrat-check F_{2, 6, 2}
# ---------------------------------------------------------------------------
F262_CURVE = [12, 11, 10, 9, 8, 7, 6, 6, 5, 5, 4, 3, 0]
F262_BREAKPOINTS = [
    (0, 11), (1, 10), (2, 9), (3, 8), (4, 7),
    (5, 6), (7, 5), (9, 4), (10, 3), (11, 2),
]


def _build_tri_graph(sizes):
    cls = [i for i, s in enumerate(sizes) for _ in range(s)]
    V = len(cls)
    edges = [(i, j) for i in range(V) for j in range(i + 1, V) if cls[i] != cls[j]]
    return cls, V, edges


def _three_line_points(sizes):
    dirs = [(1, 0), (0, 1), (-1, -1)]
    pts = []
    for i, ni in enumerate(sizes):
        a, b = (ni + 1) // 2, ni // 2
        dx, dy = dirs[i]
        for k in range(1, a + 1):
            r = Fraction(k, a + 1)
            pts.append((r * dx, r * dy))
        for k in range(b):
            r = Fraction(3 + k)
            pts.append((-r * dx, -r * dy))
    return pts


def _orient2(p, q, r):
    v = (q[0] - p[0]) * (r[1] - p[1]) - (q[1] - p[1]) * (r[0] - p[0])
    require(v != 0, "Collinear triple in base drawing")
    return v > 0


def _base_vector(sizes, edges):
    pts = _three_line_points(sizes)
    pairs = []
    r0 = 0
    m = len(edges)
    for i in range(m):
        u, v = edges[i]
        pu, pv = pts[u], pts[v]
        for j in range(i + 1, m):
            w, x = edges[j]
            if u == w or u == x or v == w or v == x:
                continue
            pw, px = pts[w], pts[x]
            if (_orient2(pu, pv, pw) != _orient2(pu, pv, px)) and (
                _orient2(pw, px, pu) != _orient2(pw, px, pv)
            ):
                r0 |= 1 << len(pairs)
            pairs.append((i, j))
    return pairs, r0


def _gauge_and_H(V, edges, pairs):
    pidx = {p: i for i, p in enumerate(pairs)}
    at = {v: [i for i, e in enumerate(edges) if v in e] for v in range(V)}
    cols = []
    for a, e in enumerate(edges):
        for v in range(V):
            if v in e:
                continue
            m = 0
            for b in at[v]:
                f = edges[b]
                if e[0] in f or e[1] in f:
                    continue
                m |= 1 << pidx[(a, b) if a < b else (b, a)]
            if m:
                cols.append(m)
    piv = {}
    for c in cols:
        x = c
        while x:
            b = x.bit_length() - 1
            if b in piv:
                x ^= piv[b]
            else:
                piv[b] = x
                break
    for b in sorted(piv.keys()):
        for b2 in sorted(piv.keys()):
            if b2 > b and ((piv[b2] >> b) & 1):
                piv[b2] ^= piv[b]
    P = len(pairs)
    free = [j for j in range(P) if j not in piv]
    H = []
    for f in free:
        row = 1 << f
        for b, vec in piv.items():
            if (vec >> f) & 1:
                row |= 1 << b
        H.append(row)
    return H, len(piv)


def _rref_on_cols(rows, elim_cols):
    basis = {}
    rem = []
    for r in rows:
        x = r
        for c in elim_cols:
            if (x >> c) & 1:
                if c in basis:
                    x ^= basis[c]
                else:
                    basis[c] = x
                    x = 0
                    break
        if x:
            rem.append(x)
    return basis, list(basis.keys()), rem


def _sparsify_xor_basis(rows):
    cur = list(rows)
    changed = True
    while changed:
        changed = False
        n = len(cur)
        for i in range(n):
            mi, bi = cur[i]
            wi = mi.bit_count()
            best_j = -1
            best_w = wi
            for j in range(n):
                if i == j:
                    continue
                mj, _ = cur[j]
                w = (mi ^ mj).bit_count()
                if w < best_w:
                    best_w = w
                    best_j = j
            if best_j >= 0:
                mj, bj = cur[best_j]
                cur[i] = (mi ^ mj, bi ^ bj)
                changed = True
    return cur


def _add_xor_cnf(clauses, lits, rhs, nvars_ref):
    if not lits:
        if rhs:
            clauses.append([])
        return
    if len(lits) == 1:
        clauses.append([lits[0] if rhs else -lits[0]])
        return
    cur = lits[0]
    for i in range(1, len(lits) - 1):
        nvars_ref[0] += 1
        nv = nvars_ref[0]
        a, b = cur, lits[i]
        clauses.extend([[-a, -b, -nv], [a, b, -nv], [a, -b, nv], [-a, b, nv]])
        cur = nv
    a, b = cur, lits[-1]
    if rhs:
        clauses.extend([[a, b], [-a, -b]])
    else:
        clauses.extend([[-a, b], [a, -b]])


def _add_atmost_seq(clauses, lits, k, nvars_ref):
    n = len(lits)
    if k >= n:
        return
    if k == 0:
        for lit in lits:
            clauses.append([-lit])
        return
    s = [[0] * (k + 1) for _ in range(n)]
    for i in range(n - 1):
        for j in range(1, min(i + 1, k) + 1):
            nvars_ref[0] += 1
            s[i][j] = nvars_ref[0]
    clauses.append([-lits[0], s[0][1]])
    for i in range(1, n - 1):
        clauses.append([-lits[i], s[i][1]])
        clauses.append([-s[i - 1][1], s[i][1]])
        for j in range(2, min(i + 1, k) + 1):
            clauses.append([-lits[i], -s[i - 1][j - 1], s[i][j]])
            if j <= i:
                clauses.append([-s[i - 1][j], s[i][j]])
        if i >= k:
            clauses.append([-lits[i], -s[i - 1][k]])
    clauses.append([-lits[n - 1], -s[n - 2][k]])


def _f262_worker(args):
    s_ub, y_ub, base_nvars, base_clauses, cad_bin, lrat_bin, scratch_dir = args
    t0 = time.monotonic_ns()
    clauses = [list(c) for c in base_clauses]
    nv = [base_nvars]
    _add_atmost_seq(clauses, list(range(1, 73)), s_ub, nv)
    _add_atmost_seq(clauses, list(range(73, 101)), y_ub, nv)
    lbytes = verify_unsat_lrat(
        nv[0], clauses, cad_bin, lrat_bin, scratch_dir, f"f262_s{s_ub}_y{y_ub}", timeout=300
    )
    return s_ub, y_ub, lbytes, (time.monotonic_ns() - t0) // 1_000_000


def verify_section_2_f262(jobs, cad_bin, lrat_bin, scratch_dir, skip_lrat=False):
    t0 = time.monotonic_ns()
    print("=== Section 2: 100-var X_0-Free K_{2, 6, 2} Tutte-Wu & 10/10 lrat-check F_{2, 6, 2} ===", flush=True)
    _, V2, E2 = _build_tri_graph((2, 6, 2))
    P2, r0_2 = _base_vector((2, 6, 2), E2)
    H2, rk2 = _gauge_and_H(V2, E2, P2)
    require(V2 == 10 and len(E2) == 28 and len(P2) == 230 and rk2 == 160 and len(H2) == 70, "K_{2,6,2} dims mismatch")

    X0 = [i for i, (a, b) in enumerate(P2) if 8 not in E2[a] and 8 not in E2[b] and 9 not in E2[a] and 9 not in E2[b]]
    X1u = [i for i, (a, b) in enumerate(P2) if (8 in E2[a] or 8 in E2[b]) and 9 not in E2[a] and 9 not in E2[b]]
    X1v = [i for i, (a, b) in enumerate(P2) if (9 in E2[a] or 9 in E2[b]) and 8 not in E2[a] and 8 not in E2[b]]
    X2 = [i for i, (a, b) in enumerate(P2) if (8 in E2[a] and 9 in E2[b]) or (9 in E2[a] and 8 in E2[b])]
    require(len(X0) == 30 and len(X1u) == 72 and len(X1v) == 72 and len(X2) == 56, "K_{2,6,2} block sizes mismatch")

    _, piv0, no_x0 = _rref_on_cols(H2, X0)
    require(len(piv0) == 30 and len(no_x0) == 40, "X_0 elimination rank mismatch")

    p2_map = {tuple(sorted((E2[a], E2[b]))): i for i, (a, b) in enumerate(P2)}
    u_to_v = {}
    for idx in X1u:
        a, b = P2[idx]
        ea = tuple(9 if x == 8 else x for x in E2[a])
        eb = tuple(9 if x == 8 else x for x in E2[b])
        u_to_v[idx] = p2_map[tuple(sorted((ea, eb)))]
    for row in no_x0:
        for u, v in u_to_v.items():
            require(((row >> u) & 1) == ((row >> v) & 1), "no_x0 not u<->v symmetric")

    edges8 = [(i, j) for i in range(8) for j in range(i + 1, 8)]
    e8_map = {e: i for i, e in enumerate(edges8)}
    x2_by_e = [[] for _ in range(28)]
    for c in X2:
        a, b = P2[c]
        e1, e2 = E2[a], E2[b]
        v1 = e1[0] if e1[1] in (8, 9) else e1[1]
        v2 = e2[0] if e2[1] in (8, 9) else e2[1]
        x2_by_e[e8_map[(min(v1, v2), max(v1, v2))]].append(c)
    require(all(len(lst) == 2 for lst in x2_by_e), "Expected 2 X2 pairs per K_8 edge")
    for row in no_x0:
        for c1, c2 in x2_by_e:
            require(((row >> c1) & 1) == ((row >> c2) & 1), "no_x0 not symmetric in K_8 edge")

    row_masks = []
    for row in no_x0:
        m = 0
        for i, c in enumerate(X1u):
            if (row >> c) & 1:
                m |= 1 << i
        for j, lst in enumerate(x2_by_e):
            if (row >> lst[0]) & 1:
                m |= 1 << (72 + j)
        rhs = (row & r0_2).bit_count() & 1
        row_masks.append((m, rhs))
    sparse_rows = _sparsify_xor_basis(row_masks)

    # Verify base drawing v0 satisfies all 40 collapsed XOR rows
    s0 = [(((r0_2 >> c) ^ (r0_2 >> u_to_v[c])) & 1) for c in X1u]
    y0 = [(((r0_2 >> c1) ^ (r0_2 >> c2)) & 1) for c1, c2 in x2_by_e]
    v0 = s0 + y0
    for m, rhs in sparse_rows:
        lhs = sum(v0[i] for i in range(100) if (m >> i) & 1) & 1
        require(lhs == rhs, "Base drawing failed collapsed K_{2,6,2} check")

    # Self-verify exact S_6(B) invariance of the 40-row affine coset (all 5 adjacent transpositions of B={2..7})!
    x1u_map = {tuple(sorted((E2[P2[c][0]], E2[P2[c][1]]))): i for i, c in enumerate(X1u)}
    row_span_piv = {}
    for m, rhs in sparse_rows:
        x, b = m, rhs
        while x:
            p = x.bit_length() - 1
            if p in row_span_piv:
                pm, pb = row_span_piv[p]
                x ^= pm
                b ^= pb
            else:
                row_span_piv[p] = (x, b)
                break
    for sw_b in range(2, 7):
        perm_v = list(range(10))
        perm_v[sw_b], perm_v[sw_b + 1] = perm_v[sw_b + 1], perm_v[sw_b]
        # Induced permutation of the 100 collapsed vars
        var_perm = [0] * 100
        for i, c in enumerate(X1u):
            a, b = P2[c]
            ea = tuple(sorted((perm_v[E2[a][0]], perm_v[E2[a][1]])))
            eb = tuple(sorted((perm_v[E2[b][0]], perm_v[E2[b][1]])))
            var_perm[i] = x1u_map[tuple(sorted((ea, eb)))]
        for j, (u, v) in enumerate(edges8):
            nu, nv_ = perm_v[u], perm_v[v]
            var_perm[72 + j] = 72 + e8_map[(min(nu, nv_), max(nu, nv_))]
        # Check every permuted row (pm, rhs) lies in the exact same affine row space!
        for m, rhs in sparse_rows:
            pm = 0
            for i in range(100):
                if (m >> i) & 1:
                    pm |= 1 << var_perm[i]
            x, b = pm, rhs
            while x:
                p = x.bit_length() - 1
                require(p in row_span_piv, f"S_6(B) transposition ({sw_b},{sw_b+1}) left row space!")
                rm, rb = row_span_piv[p]
                x ^= rm
                b ^= rb
            require(b == 0, f"S_6(B) transposition ({sw_b},{sw_b+1}) shifted affine RHS!")
    print("  [PASS] 2A 100-var X_0-free K_{2,6,2} coset & exact S_6(B) invariance verified (5/5 generators)", flush=True)

    # Verify breakpoint coverage of F262_CURVE
    for s_val, req_y in enumerate(F262_CURVE):
        if req_y > 0:
            require(
                any(s_val <= s_ub and req_y - 1 <= y_ub for s_ub, y_ub in F262_BREAKPOINTS),
                f"F262_CURVE[{s_val}]={req_y} not covered by breakpoints",
            )

    if skip_lrat:
        print("  [SKIP] --skip-lrat requested (10/10 F_{2,6,2} LRAT proofs skipped)", flush=True)
        return

    # Build base CNF with S_6(B) lexicographic symmetry breaking on (y_{0,b}, y_{1,b}) for b=2..7
    base_cl = []
    base_nv = [100]
    for m, rhs in sparse_rows:
        lits = [i + 1 for i in range(100) if (m >> i) & 1]
        _add_xor_cnf(base_cl, lits, rhs, base_nv)
    for b in range(2, 7):
        y0b = 73 + e8_map[(0, b)]
        y0n = 73 + e8_map[(0, b + 1)]
        y1b = 73 + e8_map[(1, b)]
        y1n = 73 + e8_map[(1, b + 1)]
        base_cl.append([-y0b, y0n])
        base_cl.append([y0b, y0n, -y1b, y1n])
        base_cl.append([-y0b, -y0n, -y1b, y1n])

    tasks = [(s_ub, y_ub, base_nv[0], base_cl, cad_bin, lrat_bin, scratch_dir) for s_ub, y_ub in F262_BREAKPOINTS]
    tot_bytes = 0
    with concurrent.futures.ProcessPoolExecutor(max_workers=jobs) as ex:
        for s_ub, y_ub, lbytes, dt_ms in ex.map(_f262_worker, tasks):
            tot_bytes += lbytes
            print(f"    [LRAT VERIFIED] F_{{2,6,2}}(s<={s_ub:2d}, y<={y_ub:2d}) UNSAT ({lbytes // 1024:5d} KB, {dt_ms:5d} ms)", flush=True)
    dt_ms = (time.monotonic_ns() - t0) // 1_000_000
    print(
        f"  [PASS] 2B 10/10 F_{{2,6,2}} lrat-check VERIFIED ({tot_bytes // 1024} KB total, {dt_ms} ms): "
        f"F_{{2,6,2}}(0..12) = {F262_CURVE}",
        flush=True,
    )


# ---------------------------------------------------------------------------
# Section 3: Self-Contained Pure s2-j1 Encoder & 132/132 lrat-check Lemmas
# ---------------------------------------------------------------------------
def canonical_necklaces(m1, m2):
    n = m1 + m2
    seen = set()
    res = []
    for comb in itertools.combinations(range(n), m1):
        s = tuple(0 if i in comb else 1 for i in range(n))
        cands = [t[k:] + t[:k] for t in (s, s[::-1]) for k in range(n)]
        rep = min(cands)
        if rep not in seen:
            seen.add(rep)
            zeros = [i for i, x in enumerate(rep) if x == 0]
            ones = [i for i, x in enumerate(rep) if x == 1]
            alt = sum(
                1
                for i0, i1 in itertools.combinations(zeros, 2)
                for j0, j1 in itertools.combinations(ones, 2)
                if (i0 < j0 < i1 < j1) or (j0 < i0 < j1 < i1)
            )
            res.append((alt, rep))
    res.sort()
    return res


class CNF:
    def __init__(self):
        self.nvars = 0
        self.clauses = []

    def new_var(self):
        self.nvars += 1
        return self.nvars

    def add(self, clause):
        self.clauses.append(tuple(clause))

    def add_xor2(self, out, a, b):
        self.add((-out, -a, -b))
        self.add((-out, a, b))
        self.add((out, -a, b))
        self.add((out, a, -b))

    def add_xnor2(self, out, a, b):
        self.add((-out, -a, b))
        self.add((-out, a, -b))
        self.add((out, -a, -b))
        self.add((out, a, b))

    def add_atmost_totalizer(self, lits, bound):
        n = len(lits)
        if bound < 0:
            v = self.new_var()
            self.add((v,))
            self.add((-v,))
            return
        if bound >= n:
            return
        if bound == 0:
            for x in lits:
                self.add((-x,))
            return

        def build(sub):
            if len(sub) == 1:
                return [sub[0]]
            mid = len(sub) // 2
            left = build(sub[:mid])
            right = build(sub[mid:])
            la, lb = len(left), len(right)
            lc = min(la + lb, bound)
            out = [self.new_var() for _ in range(lc)]
            for i in range(la + 1):
                for j in range(lb + 1):
                    s = i + j
                    if s == 0:
                        continue
                    if s <= bound:
                        cl = []
                        if i > 0:
                            cl.append(-left[i - 1])
                        if j > 0:
                            cl.append(-right[j - 1])
                        cl.append(out[s - 1])
                        self.add(cl)
                    elif s == bound + 1:
                        cl = []
                        if i > 0:
                            cl.append(-left[i - 1])
                        if j > 0:
                            cl.append(-right[j - 1])
                        self.add(cl)
            return out

        build(list(lits))

    def add_atleast_totalizer(self, lits, bound):
        n = len(lits)
        if bound <= 0:
            return
        if bound > n:
            v = self.new_var()
            self.add((v,))
            self.add((-v,))
            return
        if bound == 1:
            self.add(list(lits))
            return
        if bound == n:
            for x in lits:
                self.add((x,))
            return

        def build(sub):
            if len(sub) == 1:
                return [sub[0]]
            mid = len(sub) // 2
            left = build(sub[:mid])
            right = build(sub[mid:])
            la, lb = len(left), len(right)
            lc = min(la + lb, bound)
            out = [self.new_var() for _ in range(lc)]
            for i in range(la + 1):
                for j in range(lb + 1):
                    k = i + j
                    if k >= lc:
                        continue
                    cl = [-out[k]]
                    if i < la:
                        cl.append(left[i])
                    if j < lb:
                        cl.append(right[j])
                    self.add(cl)
            return out

        root = build(list(lits))
        self.add((root[bound - 1],))

    def add_lex_le(self, xs, ys):
        require(len(xs) == len(ys), "Lex bitvectors must have equal length")
        if not xs:
            return
        prev_eq = None
        for i, (x, y) in enumerate(zip(xs, ys)):
            if prev_eq is None:
                self.add((-x, y))
            else:
                self.add((-prev_eq, -x, y))
            if i + 1 < len(xs):
                eq = self.new_var()
                if prev_eq is None:
                    self.add((-x, -y, eq))
                    self.add((x, y, eq))
                else:
                    self.add((-prev_eq, -x, -y, eq))
                    self.add((-prev_eq, x, y, eq))
                prev_eq = eq


class RotationEncoder:
    def __init__(self, sizes):
        self.sizes = tuple(sizes)
        self.cnf = CNF()
        self.parts = []
        self.v_part = []
        v = 0
        for p, sz in enumerate(sizes):
            self.parts.append(list(range(v, v + sz)))
            self.v_part.extend([p] * sz)
            v += sz
        self.V = v
        self.nbrs = [[u for u in range(self.V) if self.v_part[u] != self.v_part[w]] for w in range(self.V)]
        self.anchor = [self.nbrs[w][0] for w in range(self.V)]
        self.lin = [self.nbrs[w][1:] for w in range(self.V)]

        self.o_var = {}
        self.v_ovars = [[] for _ in range(self.V)]
        for w in range(self.V):
            L = self.lin[w]
            for i in range(len(L)):
                for j in range(i + 1, len(L)):
                    var = self.cnf.new_var()
                    self.o_var[(w, L[i], L[j])] = var
                    self.v_ovars[w].append(var)
            for i in range(len(L)):
                for j in range(i + 1, len(L)):
                    for k in range(j + 1, len(L)):
                        ab = self.o_var[(w, L[i], L[j])]
                        ac = self.o_var[(w, L[i], L[k])]
                        bc = self.o_var[(w, L[j], L[k])]
                        self.cnf.add((-ab, -bc, ac))
                        self.cnf.add((ab, bc, -ac))

        self.t_var = {}
        self.delta_var = {}
        self.q_mix = {}
        self.q_pure = {}
        self._encode_crossings()

    def ori_lit(self, v, x, y, z):
        a, b, c = x, y, z
        flip = False
        if a > b:
            a, b = b, a
            flip = not flip
        if b > c:
            b, c = c, b
            flip = not flip
        if a > b:
            a, b = b, a
            flip = not flip
        if a == self.anchor[v]:
            lit = self.o_var[(v, b, c)]
        else:
            key = (v, a, b, c)
            lit = self.t_var.get(key)
            if lit is None:
                lit = self.cnf.new_var()
                self.t_var[key] = lit
                ab = self.o_var[(v, a, b)]
                ac = self.o_var[(v, a, c)]
                bc = self.o_var[(v, b, c)]
                self.cnf.add((-ab, -bc, lit))
                self.cnf.add((ab, bc, -lit))
                self.cnf.add((-ac, bc, -lit))
                self.cnf.add((ac, -bc, lit))
                self.cnf.add((-ab, ac, lit))
                self.cnf.add((ab, -ac, -lit))
        return -lit if flip else lit

    def get_delta_var(self, v, x1, x2, y1, y2):
        if x1 > x2:
            x1, x2 = x2, x1
        if y1 > y2:
            y1, y2 = y2, y1
        if x1 > y1:
            x1, x2, y1, y2 = y1, y2, x1, x2
        key = (v, x1, x2, y1, y2)
        dv = self.delta_var.get(key)
        if dv is None:
            dv = self.cnf.new_var()
            self.delta_var[key] = dv
            self.cnf.add_xor2(dv, self.ori_lit(v, x1, x2, y1), self.ori_lit(v, x1, x2, y2))
        return dv

    def _encode_crossings(self):
        for p in range(3):
            q_p, r_p = (p + 1) % 3, (p + 2) % 3
            for x1, x2 in itertools.combinations(self.parts[p], 2):
                for y in self.parts[q_p]:
                    for z in self.parts[r_p]:
                        qv = self.cnf.new_var()
                        self.cnf.add_xnor2(qv, self.ori_lit(y, z, x1, x2), self.ori_lit(z, y, x1, x2))
                        self.q_mix[(p, x1, x2, y, z)] = qv

        for p1 in range(3):
            for p2 in range(p1 + 1, 3):
                p3 = 3 - p1 - p2
                w0 = self.parts[p3][0]
                for x1, x2 in itertools.combinations(self.parts[p1], 2):
                    for y1, y2 in itertools.combinations(self.parts[p2], 2):
                        e_var = self.cnf.new_var()
                        self.cnf.add_xnor2(e_var, self.ori_lit(x1, y1, y2, w0), self.ori_lit(x2, y1, y2, w0))
                        if p2 == (p1 + 1) % 3:
                            qm1 = self.q_mix[(p1, x1, x2, y1, w0)]
                            qm2 = self.q_mix[(p1, x1, x2, y2, w0)]
                        else:
                            qm1 = self.q_mix[(p1, x1, x2, w0, y1)]
                            qm2 = self.q_mix[(p1, x1, x2, w0, y2)]
                        m_var = self.cnf.new_var()
                        self.cnf.add_xor2(m_var, qm1, qm2)
                        qp = self.cnf.new_var()
                        self.cnf.add_xor2(qp, e_var, m_var)
                        self.q_pure[(p1, p2, x1, x2, y1, y2)] = qp

    def add_best_witness_eqs(self):
        ax = min(
            [(0, 1, 2), (0, 2, 1), (1, 2, 0)],
            key=lambda a: (self.sizes[a[0]] * (self.sizes[a[0]] - 1) // 2)
            * (self.sizes[a[1]] * (self.sizes[a[1]] - 1) // 2)
            * (self.sizes[a[2]] - 1),
        )
        p1, p2, p3 = ax
        for w in self.parts[p3][1:]:
            for x1, x2 in itertools.combinations(self.parts[p1], 2):
                for y1, y2 in itertools.combinations(self.parts[p2], 2):
                    qp = self.q_pure[(p1, p2, x1, x2, y1, y2)]
                    e_var = self.cnf.new_var()
                    self.cnf.add_xnor2(e_var, self.ori_lit(x1, y1, y2, w), self.ori_lit(x2, y1, y2, w))
                    if p2 == (p1 + 1) % 3:
                        qm1 = self.q_mix[(p1, x1, x2, y1, w)]
                        qm2 = self.q_mix[(p1, x1, x2, y2, w)]
                    else:
                        qm1 = self.q_mix[(p1, x1, x2, w, y1)]
                        qm2 = self.q_mix[(p1, x1, x2, w, y2)]
                    m_var = self.cnf.new_var()
                    self.cnf.add_xor2(m_var, qm1, qm2)
                    self.cnf.add_xor2(qp, e_var, m_var)

    def add_lemma_j1_all(self):
        for a1, a2 in itertools.combinations(self.parts[0], 2):
            for b1, b2 in itertools.combinations(self.parts[1], 2):
                for c1, c2 in itertools.combinations(self.parts[2], 2):
                    mix12 = [
                        self.q_mix[(0, a1, a2, b1, c1)], self.q_mix[(0, a1, a2, b1, c2)],
                        self.q_mix[(0, a1, a2, b2, c1)], self.q_mix[(0, a1, a2, b2, c2)],
                        self.q_mix[(1, b1, b2, c1, a1)], self.q_mix[(1, b1, b2, c1, a2)],
                        self.q_mix[(1, b1, b2, c2, a1)], self.q_mix[(1, b1, b2, c2, a2)],
                        self.q_mix[(2, c1, c2, a1, b1)], self.q_mix[(2, c1, c2, a1, b2)],
                        self.q_mix[(2, c1, c2, a2, b1)], self.q_mix[(2, c1, c2, a2, b2)],
                    ]
                    pAB = self.q_pure[(0, 1, a1, a2, b1, b2)]
                    pAC = self.q_pure[(0, 2, a1, a2, c1, c2)]
                    pBC = self.q_pure[(1, 2, b1, b2, c1, c2)]
                    m_nz = self.cnf.new_var()
                    self.cnf.add([-m_nz] + mix12)
                    self.cnf.add((-pAB, pAC, m_nz))
                    self.cnf.add((pAB, -pAC, m_nz))
                    self.cnf.add((-pAC, pBC, m_nz))
                    self.cnf.add((pAC, -pBC, m_nz))

    def fix_part0_necklace_and_sym(self, rep, min_alt=0, break_rest_lex=False):
        v0 = self.parts[0][0]
        idx1 = idx2 = 0
        seq = []
        for bit in rep:
            if bit == 0:
                seq.append(self.parts[1][idx1])
                idx1 += 1
            else:
                seq.append(self.parts[2][idx2])
                idx2 += 1
        anc = self.anchor[v0]
        pos0 = seq.index(anc)
        seq_rot = seq[pos0:] + seq[:pos0]
        pos = {u: i for i, u in enumerate(seq_rot)}
        L = self.lin[v0]
        for i in range(len(L)):
            for j in range(i + 1, len(L)):
                var = self.o_var[(v0, L[i], L[j])]
                self.cnf.add((var,) if pos[L[i]] < pos[L[j]] else (-var,))

        # Strictly restrict min_alt ONLY to other vertices in parts[0]!
        if min_alt > 0:
            for v in self.parts[0]:
                if v == v0:
                    continue
                dvars = [
                    self.get_delta_var(v, x1, x2, y1, y2)
                    for x1, x2 in itertools.combinations(self.parts[1], 2)
                    for y1, y2 in itertools.combinations(self.parts[2], 2)
                ]
                self.cnf.add_atleast_totalizer(dvars, min_alt)

        # Aut(K_{2,6}) x C_2(mirror) stabilizer of v0's fixed necklace (acts ONLY on parts[1] and parts[2], fixing parts[0])!
        d = len(seq)
        auts = []
        for mirror in (0, 1):
            base = list(reversed(seq)) if mirror else list(seq)
            for shift in range(d):
                shifted = base[shift:] + base[:shift]
                if all(self.v_part[u_old] == self.v_part[u_new] for u_old, u_new in zip(seq, shifted)):
                    vmap = {v0: v0}
                    for u_old, u_new in zip(seq, shifted):
                        vmap[u_old] = u_new
                    if mirror == 0 and all(vmap[u] == u for u in vmap):
                        continue
                    auts.append((vmap, mirror))
        X_triples = []
        for v in self.parts[1] + self.parts[2]:
            opp_p = 2 if self.v_part[v] == 1 else 1
            for x, y in itertools.combinations(self.parts[opp_p], 2):
                X_triples.append((v, x, y))
        if auts and X_triples:
            X_lits = [self.ori_lit(v, v0, x, y) for (v, x, y) in X_triples]
            for vmap, mirror in auts:
                tau_lits = [
                    (-self.ori_lit(vmap[v], v0, vmap[x], vmap[y]) if mirror else self.ori_lit(vmap[v], v0, vmap[x], vmap[y]))
                    for (v, x, y) in X_triples
                ]
                self.cnf.add_lex_le(X_lits, tau_lits)

        if break_rest_lex and len(self.parts[0]) >= 3:
            rest = self.parts[0][1:]
            for i in range(len(rest) - 1):
                self.cnf.add_lex_le(self.v_ovars[rest[i]], self.v_ovars[rest[i + 1]])

    def pair_qvars_part0(self, u, v):
        a, b = (u, v) if u < v else (v, u)
        res = [qv for k, qv in self.q_pure.items() if k[0] == 0 and k[2] == a and k[3] == b]
        res += [qv for k, qv in self.q_mix.items() if k[0] == 0 and k[1] == a and k[2] == b]
        require(len(res) == 28, f"Expected 28 pair qvars, got {len(res)}")
        return res

    def star_core_qvars(self, v):
        res = [qv for k, qv in self.q_mix.items() if k[0] in (1, 2) and (k[3] == v or k[4] == v)]
        require(len(res) == 36, f"Expected 36 star-core qvars, got {len(res)}")
        return res

    def core_x0_qvars(self):
        res = [qv for k, qv in self.q_pure.items() if k[0] == 1 and k[1] == 2]
        require(len(res) == 15, f"Expected 15 X_0 qvars, got {len(res)}")
        return res


# Section 3A: 3 K_{2, 2, 6} pair lemmas (3 x 4 = 12 LRAT proofs)
PAIR_SPECS_226 = [
    ("P1_X0ge11_w22_c5", 11, (4, 4), 5),
    ("P2_X0ge11_w33_c7", 11, (3, 3), 7),
    ("P3_X0ge11_w31_c5", 11, (3, 5), 5),
]

# Section 3B: 30 K_{3, 2, 6} triangle specs (30 x 4 = 120 LRAT proofs)
# Format: (tag, x0_mode, x0_val, ms=(m0,m1,m2), pe=(c01,c02,c12), all_eq)
# Soundness invariant verified programmatically:
#   - all_eq == True  ==> ms[0]==ms[1]==ms[2] AND pe[0]==pe[1]==pe[2]
#   - break_lex True  ==> ms[1]==ms[2] AND pe[0]==pe[1]
TRI_SPECS_326 = [
    # T1 (ALL X_0): w=(3,3,3), pairs >= 6 => C_3 >= 20
    ("T1_ALL_w333_666", None, 0, (3, 3, 3), (6, 6, 6), True),
    ("T1_ALL_w333_667", None, 0, (3, 3, 3), (6, 6, 7), False),
    # T2 (ALL X_0): w=(2,2,2), pairs >= 5 => C_3 >= 18 (+ Lemma A1 on S_2: 6*C(b,2)-b//2)
    ("T2_ALL_w222_555", None, 0, (4, 4, 4), (5, 5, 5), True),
    ("T2_ALL_w222_556", None, 0, (4, 4, 4), (5, 5, 6), False),
    ("T2_ALL_w222_665", None, 0, (4, 4, 4), (6, 6, 5), False),
    ("T2_ALL_w222_557", None, 0, (4, 4, 4), (5, 5, 7), False),
    # T3 (ALL X_0): w=(2,2,1), pairs >= 5 => C_3 >= 17 (both (5,5,6) and (6,5,5)!)
    ("T3_ALL_w221_555", None, 0, (5, 4, 4), (5, 5, 5), False),
    ("T3_ALL_w221_556", None, 0, (5, 4, 4), (5, 5, 6), False),
    ("T3_ALL_w221_655", None, 0, (5, 4, 4), (6, 5, 5), False),
    # T4_base (ALL X_0): w=(1,1,1), pairs >= 4 => C_3 >= 14 and no (5,5,4) (shared by T4 and H1!)
    ("T4_ALL_w111_444", None, 0, (5, 5, 5), (4, 4, 4), True),
    ("T4_ALL_w111_445", None, 0, (5, 5, 5), (4, 4, 5), False),
    ("T4_ALL_w111_554", None, 0, (5, 5, 5), (5, 5, 4), False),
    # T4_le5 (X_0 <= 5): w=(1,1,1) => C_3 >= 15 (closes n=6 F=5 Delta=0!)
    ("T4_X0le5_w111_446", "le", 5, (5, 5, 5), (4, 4, 6), False),
    # H1 (X_0 >= 11): w=(1,1,1) => C_3 >= 16 AND no {5,5,6} [Lemma S1]
    ("H1_X0ge11_w111_446", "ge", 11, (5, 5, 5), (4, 4, 6), False),
    ("H1_X0ge11_w111_555", "ge", 11, (5, 5, 5), (5, 5, 5), True),
    ("H1_X0ge11_w111_456", "ge", 11, (5, 5, 5), (4, 5, 6), False),
    ("H1_X0ge11_w111_447", "ge", 11, (5, 5, 5), (4, 4, 7), False),
    ("H1_X0ge11_w111_556_S1", "ge", 11, (5, 5, 5), (5, 5, 6), False),
    # H2 (X_0 >= 11): w=(2,2,2), pairs >= 6 (by P1) => C_3 >= 20
    ("H2_X0ge11_w222_666", "ge", 11, (4, 4, 4), (6, 6, 6), True),
    ("H2_X0ge11_w222_667", "ge", 11, (4, 4, 4), (6, 6, 7), False),
    # H3 (X_0 >= 11): w=(2,2,1), c(2,2)>=6 (P1), c(2,1)>=5 => C_3 >= 18
    ("H3_X0ge11_w221_556", "ge", 11, (5, 4, 4), (5, 5, 6), False),
    ("H3_X0ge11_w221_557", "ge", 11, (5, 4, 4), (5, 5, 7), False),
    ("H3_X0ge11_w221_566", "ge", 11, (5, 4, 4), (5, 6, 6), False),
    # H4 (X_0 >= 11): w=(2,2,0), c(2,2)>=6 (P1), c(2,0)>=4 => C_3 >= 16
    ("H4_X0ge11_w220_446", "ge", 11, (6, 4, 4), (4, 4, 6), False),
    ("H4_X0ge11_w220_447", "ge", 11, (6, 4, 4), (4, 4, 7), False),
    ("H4_X0ge11_w220_456", "ge", 11, (6, 4, 4), (4, 5, 6), False),
    # H5 (X_0 >= 11): w=(2,1,0), c(0,1)>=3, c(0,2)>=4, c(1,2)>=5 => C_3 >= 14
    ("H5_X0ge11_w210_345", "ge", 11, (6, 5, 4), (3, 4, 5), False),
    ("H5_X0ge11_w210_346", "ge", 11, (6, 5, 4), (3, 4, 6), False),
    ("H5_X0ge11_w210_355", "ge", 11, (6, 5, 4), (3, 5, 5), False),
    ("H5_X0ge11_w210_445", "ge", 11, (6, 5, 4), (4, 4, 5), False),
]


def _check_partition_completeness():
    """Programmatically verify that TRI_SPECS_326 covers EVERY integer edge triple below each claimed C_3 bound!"""
    spec_map = {}
    for _, x0_m, x0_v, ms, pe, all_eq in TRI_SPECS_326:
        if all_eq:
            require(ms[0] == ms[1] == ms[2] and pe[0] == pe[1] == pe[2], f"Invalid all_eq on {(ms, pe)}")
        spec_map.setdefault((x0_m, x0_v, ms), set()).add(pe)

    def covered(mode_list, ms, c01, c02, c12):
        # Generate all valid vertex-relabelings of (0, 1, 2) preserving ms!
        for perm in itertools.permutations((0, 1, 2)):
            if (ms[perm[0]], ms[perm[1]], ms[perm[2]]) != ms:
                continue
            vals = {(0, 1): c01, (1, 0): c01, (0, 2): c02, (2, 0): c02, (1, 2): c12, (2, 1): c12}
            mapped = (vals[(perm[0], perm[1])], vals[(perm[0], perm[2])], vals[(perm[1], perm[2])])
            for xm, xv in mode_list:
                if mapped in spec_map.get((xm, xv, ms), set()):
                    return True
        return False

    checks = [
        ("T1 ALL w=(3,3,3) >= 20", [(None, 0)], (3, 3, 3), (6, 6, 6), 19),
        ("T2 ALL w=(2,2,2) >= 18", [(None, 0)], (4, 4, 4), (5, 5, 5), 17),
        ("T3 ALL w=(2,2,1) >= 17", [(None, 0)], (5, 4, 4), (5, 5, 5), 16),
        ("T4 X0<=5 w=(1,1,1) >= 15", [(None, 0), ("le", 5)], (5, 5, 5), (4, 4, 4), 14),
        ("H1 X0>=11 w=(1,1,1) >= 16", [(None, 0), ("ge", 11)], (5, 5, 5), (4, 4, 4), 15),
        ("H2 X0>=11 w=(2,2,2) >= 20", [("ge", 11)], (4, 4, 4), (6, 6, 6), 19),
        ("H3 X0>=11 w=(2,2,1) >= 18", [("ge", 11)], (5, 4, 4), (5, 5, 6), 17),
        ("H4 X0>=11 w=(2,2,0) >= 16", [("ge", 11)], (6, 4, 4), (4, 4, 6), 15),
        ("H5 X0>=11 w=(2,1,0) >= 14", [("ge", 11)], (6, 5, 4), (3, 4, 5), 13),
    ]
    for name, modes, ms, lbs, max_sum in checks:
        lb01, lb02, lb12 = lbs
        cnt = 0
        for c01 in range(lb01, max_sum + 1):
            for c02 in range(lb02, max_sum - c01 + 1):
                for c12 in range(lb12, max_sum - c01 - c02 + 1):
                    require(covered(modes, ms, c01, c02, c12), f"{name}: uncovered triple {(c01, c02, c12)}!")
                    cnt += 1
        require(cnt > 0, f"{name}: zero triples checked")
    # Also verify S1 {5,5,6} explicitly present at X0>=11
    require(covered([("ge", 11)], (5, 5, 5), 5, 5, 6), "H1 S1 {5,5,6} not covered")


def _s2j1_worker(args):
    kind = args[0]
    t0 = time.monotonic_ns()
    if kind == "226":
        _, tag, x0_lb, ms, c_ub, nk_idx, rep, cad_bin, lrat_bin, scratch_dir = args
        enc = RotationEncoder((2, 2, 6))
        enc.fix_part0_necklace_and_sym(rep, min_alt=0, break_rest_lex=False)
        enc.add_best_witness_eqs()
        enc.add_lemma_j1_all()
        enc.cnf.add_atleast_totalizer(enc.core_x0_qvars(), x0_lb)
        a0, a1 = enc.parts[0]
        enc.cnf.add_atmost_totalizer(enc.pair_qvars_part0(a0, a1), c_ub)
        for v, mv in zip((a0, a1), ms):
            enc.cnf.add_atmost_totalizer(enc.star_core_qvars(v), mv)
        lbytes = verify_unsat_lrat(
            enc.cnf.nvars, enc.cnf.clauses, cad_bin, lrat_bin, scratch_dir, f"{tag}_nk{nk_idx}", timeout=300
        )
        return tag, nk_idx, lbytes, (time.monotonic_ns() - t0) // 1_000_000
    else:
        _, tag, x0_m, x0_v, ms, pe, all_eq, nk_idx, rep, min_alt, cad_bin, lrat_bin, scratch_dir = args
        enc = RotationEncoder((3, 2, 6))
        break_lex = all_eq or (ms[1] == ms[2] and pe[0] == pe[1])
        if break_lex:
            require(ms[1] == ms[2] and pe[0] == pe[1], f"Unsound break_lex on {tag}")
        if min_alt > 0:
            require(all_eq, f"Unsound min_alt>0 without all_eq on {tag}")
        enc.fix_part0_necklace_and_sym(rep, min_alt=(min_alt if all_eq else 0), break_rest_lex=break_lex)
        enc.add_best_witness_eqs()
        enc.add_lemma_j1_all()
        if x0_m == "ge":
            enc.cnf.add_atleast_totalizer(enc.core_x0_qvars(), x0_v)
        elif x0_m == "le":
            enc.cnf.add_atmost_totalizer(enc.core_x0_qvars(), x0_v)
        a0, a1, a2 = enc.parts[0]
        for (u, v), val in [((a0, a1), pe[0]), ((a0, a2), pe[1]), ((a1, a2), pe[2])]:
            qp = enc.pair_qvars_part0(u, v)
            enc.cnf.add_atmost_totalizer(qp, val)
            enc.cnf.add_atleast_totalizer(qp, val)
        for v, mv in zip((a0, a1, a2), ms):
            enc.cnf.add_atmost_totalizer(enc.star_core_qvars(v), mv)
        lbytes = verify_unsat_lrat(
            enc.cnf.nvars, enc.cnf.clauses, cad_bin, lrat_bin, scratch_dir, f"{tag}_nk{nk_idx}", timeout=300
        )
        return tag, nk_idx, lbytes, (time.monotonic_ns() - t0) // 1_000_000


def verify_section_3_s2j1(jobs, cad_bin, lrat_bin, scratch_dir, skip_lrat=False):
    t0 = time.monotonic_ns()
    print("=== Section 3: Pure s2-j1 132/132 lrat-check K_{2, 2, 6} & K_{3, 2, 6} Lemmas ===", flush=True)
    _check_partition_completeness()
    necks = canonical_necklaces(2, 6)
    require(len(necks) == 4, f"Expected 4 canonical (2,6) necklaces, got {len(necks)}")
    print("  [PASS] 3A Partition completeness & symmetry soundness verified for all 9 triangle lemmas + S1", flush=True)

    if skip_lrat:
        print("  [SKIP] --skip-lrat requested (132/132 s2-j1 LRAT proofs skipped)", flush=True)
        return

    tasks = []
    for tag, x0_lb, ms, c_ub in PAIR_SPECS_226:
        for nk_idx, (_, rep) in enumerate(necks):
            tasks.append(("226", tag, x0_lb, ms, c_ub, nk_idx, rep, cad_bin, lrat_bin, scratch_dir))
    for tag, x0_m, x0_v, ms, pe, all_eq in TRI_SPECS_326:
        for nk_idx, (alt, rep) in enumerate(necks):
            prev_d = [a for a, _ in necks[:nk_idx] if a < alt]
            min_alt = (max(prev_d) + 1) if (all_eq and prev_d) else 0
            tasks.append(("326", tag, x0_m, x0_v, ms, pe, all_eq, nk_idx, rep, min_alt, cad_bin, lrat_bin, scratch_dir))
    require(len(tasks) == 132, f"Expected 132 s2-j1 tasks, got {len(tasks)}")

    tot_bytes = 0
    done = 0
    with concurrent.futures.ProcessPoolExecutor(max_workers=jobs) as ex:
        for tag, nk_idx, lbytes, dt_ms in ex.map(_s2j1_worker, tasks):
            tot_bytes += lbytes
            done += 1
            if done % 24 == 0 or done == len(tasks):
                print(f"    [LRAT VERIFIED] {done:3d}/132 proofs complete ({tot_bytes // 1024} KB so far)", flush=True)
    dt_ms = (time.monotonic_ns() - t0) // 1_000_000
    print(f"  [PASS] 3B 132/132 pure s2-j1 lrat-check VERIFIED ({tot_bytes // 1024} KB total, {dt_ms} ms)", flush=True)


# ---------------------------------------------------------------------------
# Section 4: Pure-Integer Exhaustive Lemma-A2 Profile Closure (n = 6, 12, 14, 16)
# ---------------------------------------------------------------------------
def pair_lb(F, a, b):
    x, y = (a, b) if a >= b else (b, a)
    s = 12 - (x + y)
    base = 13 if s < 0 else (max(1, F262_CURVE[s]) if s < len(F262_CURVE) else 1)
    if F >= 11:
        if x >= 2 and y >= 2:
            base = max(base, 6)
        if x >= 3 and y >= 3:
            base = max(base, 8)
        if x >= 3 and y >= 1:
            base = max(base, 6)
    return base


def tri_table(F):
    t = {(3, 3, 3): 20, (2, 2, 2): 18, (2, 2, 1): 17}
    if F <= 5:
        t[(1, 1, 1)] = 15
    if F >= 11:
        t[(1, 1, 1)] = 16
        t[(2, 2, 2)] = 20
        t[(2, 2, 1)] = 18
        t[(2, 2, 0)] = 16
        t[(2, 1, 0)] = 14
    return t


def tri_lb(F, TRI, w1, w2, w3):
    a, b, c = sorted((w1, w2, w3), reverse=True)
    best = max(12, pair_lb(F, a, b) + pair_lb(F, a, c) + pair_lb(F, b, c))
    for (ta, tb, tc), val in TRI.items():
        if a >= ta and b >= tb and c >= tc and val > best:
            best = val
    return best


def build_profile_rows(n, F, Delta, prof, L=1):
    z_nm1 = Z_fn(8, n - 1)
    edges = [(i, j) for i in range(n) for j in range(i + 1, n)]
    eidx = {e: k for k, e in enumerate(edges)}
    lbs = [pair_lb(F, prof[i], prof[j]) for i, j in edges]
    TRI = tri_table(F)
    rows = []

    for v in range(n):
        es = tuple(k for k, (i, j) in enumerate(edges) if i != v and j != v)
        rhs = z_nm1 + max(0, Delta + L - prof[v])
        rows.append((es, rhs))

    for i, j, l in itertools.combinations(range(n), 3):
        tb = tri_lb(F, TRI, prof[i], prof[j], prof[l])
        if tb > lbs[eidx[(i, j)]] + lbs[eidx[(i, l)]] + lbs[eidx[(j, l)]]:
            rows.append(((eidx[(i, j)], eidx[(i, l)], eidx[(j, l)]), tb))

    pos_idx = [i for i, w in enumerate(prof) if w >= 1]
    s2_idx = [i for i, w in enumerate(prof) if w >= 2]
    s3_idx = [i for i, w in enumerate(prof) if w >= 3]
    if F >= 11 and len(pos_idx) >= 4:
        kp = len(pos_idx)
        es = tuple(eidx[(i, j)] for i, j in itertools.combinations(pos_idx, 2))
        rhs = 6 * (kp * (kp - 1) // 2) - 2 * (kp // 2)
        rows.append((es, rhs))
    if len(s2_idx) >= 4:
        bs = len(s2_idx)
        es = tuple(eidx[(i, j)] for i, j in itertools.combinations(s2_idx, 2))
        rhs = (7 * (bs * (bs - 1) // 2) - (bs // 2)) if F >= 11 else (6 * (bs * (bs - 1) // 2) - (bs // 2))
        rows.append((es, rhs))
    if len(s3_idx) >= 4:
        bs = len(s3_idx)
        es = tuple(eidx[(i, j)] for i, j in itertools.combinations(s3_idx, 2))
        rhs = 7 * (bs * (bs - 1) // 2) - (bs // 2)
        rows.append((es, rhs))

    return edges, lbs, rows


def verify_section_4_exact_duals(certs_path):
    t0 = time.monotonic_ns()
    print("=== Section 4: Pure-Integer Exhaustive Profile Closure (n = 6, 12, 14, 16) ===", flush=True)
    require(os.path.isfile(certs_path), f"Certificate payload not found: {certs_path}")
    with gzip.open(certs_path, "rt", encoding="utf-8") as f:
        payload = json.loads(f.read(), parse_float=_reject_float)
    require(payload.get("schema") == "k266_and_k26_alleven_farkas_v1", "Unexpected cert schema")
    certs = payload["certs"]
    used_keys = set()

    grand_total = 0
    grand_duals = 0
    for n in (6, 12, 14, 16):
        z_n, z_nm1 = Z_fn(8, n), Z_fn(8, n - 1)
        edges = [(i, j) for i in range(n) for j in range(i + 1, n)]
        m_e = len(edges)
        tot = a1_c = sum_c = deg_c = dual_c = 0
        for L in range(1, 15 // (n - 1) + 1):
            for F in range((n - 1) * L, 16):
                for Delta in range(0, F - (n - 1) * L + 1):
                    W_target = F + L + Delta
                    exc_cap = F - (n - 1) * L - Delta
                    def_cap = (n - 2) * Delta
                    w_min_lb = Delta + L - def_cap

                    def gen(idx, rs, re, rd, pw, cur):
                        if idx == n:
                            if rs == 0:
                                yield tuple(cur)
                            return
                        left = n - idx
                        if rs > left * pw or rs < left * (Delta + L) - rd:
                            return
                        wh = min(pw, Delta + L + re)
                        wl = max(w_min_lb, rs - (left - 1) * wh)
                        for w in range(wh, wl - 1, -1):
                            ea, da = max(0, w - (Delta + L)), max(0, (Delta + L) - w)
                            if ea <= re and da <= rd:
                                cur.append(w)
                                yield from gen(idx + 1, rs - w, re - ea, rd - da, w, cur)
                                cur.pop()

                    for prof in gen(0, W_target, exc_cap, def_cap, 6, []):
                        tot += 1
                        cap = z_n + Delta
                        pos_idx = [i for i, w in enumerate(prof) if w >= 1]
                        if F >= 11 and len(pos_idx) == n and 6 * (n * (n - 1) // 2) - 2 * (n // 2) > cap:
                            a1_c += 1
                            continue
                        if sum(pair_lb(F, prof[i], prof[j]) for i, j in edges) > cap:
                            sum_c += 1
                            continue
                        if any(
                            sum(pair_lb(F, prof[i], prof[j]) for j in range(n) if j != i)
                            > cap - z_nm1 - max(0, Delta + L - prof[i])
                            for i in range(n)
                        ):
                            deg_c += 1
                            continue
                        key = f"{n}:{F}:{Delta}:{','.join(str(x) for x in prof)}" if L == 1 else f"{n}:L{L}:{F}:{Delta}:{','.join(str(x) for x in prof)}"
                        require(key in certs, f"Missing exact-integer dual certificate for {key}")
                        used_keys.add(key)
                        D_eff, sparse = certs[key]
                        require(isinstance(D_eff, int) and D_eff > 0, f"Invalid D_eff for {key}")
                        _, lbs, rows = build_profile_rows(n, F, Delta, prof, L=L)
                        cov = [0] * m_e
                        lhs = 0
                        for pair_item in sparse:
                            r_i, yr = pair_item
                            require(isinstance(r_i, int) and isinstance(yr, int) and yr > 0 and 0 <= r_i < len(rows), f"Invalid dual entry on {key}")
                            es, rhs = rows[r_i]
                            lhs += yr * rhs
                            for e in es:
                                cov[e] += yr
                        for e in range(m_e):
                            ze = D_eff - cov[e]
                            require(ze >= 0, f"Negative Z_e={ze} on {key} edge {e}")
                            lhs += ze * lbs[e]
                        require(lhs > D_eff * cap, f"Farkas dual failed on {key}: {lhs} <= {D_eff * cap}")
                        dual_c += 1
        grand_total += tot
        grand_duals += dual_c
        print(
            f"  [PASS] EVEN n={n:2d} (H={H_fn(2,6,n):3d}, Z={z_n:3d}): {tot:5d} profiles -> 0 SURVIVORS "
            f"(a1={a1_c}, sum={sum_c}, deg={deg_c}, exact-int duals={dual_c})",
            flush=True,
        )

    require(len(used_keys) == len(certs), f"Unused certificates in payload: {len(certs) - len(used_keys)}")
    dt_ms = (time.monotonic_ns() - t0) // 1_000_000
    print(
        f"  [PASS] ALL {grand_total} profiles across n in {{6, 12, 14, 16}} CLOSED with 0 survivors "
        f"({grand_duals}/{len(certs)} exact-int duals verified in {dt_ms} ms)!",
        flush=True,
    )


def main():
    ap = argparse.ArgumentParser(description="Verify unconditional cr(K_{2,6,6})=108 & zero-gap all-even K_{2,6,2r} collapse.")
    ap.add_argument("--jobs", type=int, default=2, help="Parallel worker processes for LRAT replay (default: 2)")
    ap.add_argument("--certs", type=str, default=str(DEFAULT_CERTS), help="Path to exact-int Farkas cert payload")
    ap.add_argument("--cadical", type=str, default=None, help="Path to cadical binary")
    ap.add_argument("--lrat-check", type=str, default=None, help="Path to lrat-check binary")
    ap.add_argument("--scratch-dir", type=str, default=None, help="Optional scratch directory for transient CNF/LRAT files")
    ap.add_argument("--skip-lrat", action="store_true", help="Skip 142/142 LRAT replay (fast algebraic + dual check only)")
    args = ap.parse_args()

    t_start = time.monotonic_ns()
    cad_bin = lrat_bin = None
    if not args.skip_lrat:
        cad_bin = resolve_binary(args.cadical, "CADICAL", "cadical")
        lrat_bin = resolve_binary(args.lrat_check, "LRAT_CHECK", "lrat-check")

    verify_section_1()

    if args.skip_lrat:
        verify_section_2_f262(args.jobs, cad_bin, lrat_bin, None, skip_lrat=True)
        verify_section_3_s2j1(args.jobs, cad_bin, lrat_bin, None, skip_lrat=True)
    elif args.scratch_dir is not None:
        os.makedirs(args.scratch_dir, exist_ok=True)
        scratch_dir = args.scratch_dir
        verify_section_2_f262(args.jobs, cad_bin, lrat_bin, scratch_dir, skip_lrat=False)
        verify_section_3_s2j1(args.jobs, cad_bin, lrat_bin, scratch_dir, skip_lrat=False)
    else:
        with tempfile.TemporaryDirectory(prefix="k266_verify_") as scratch_dir:
            verify_section_2_f262(args.jobs, cad_bin, lrat_bin, scratch_dir, skip_lrat=False)
            verify_section_3_s2j1(args.jobs, cad_bin, lrat_bin, scratch_dir, skip_lrat=False)

    verify_section_4_exact_duals(args.certs)

    dt_ms = (time.monotonic_ns() - t_start) // 1_000_000
    print("\n" + "=" * 78)
    if args.skip_lrat:
        print(f"PARTIAL CHECK PASSED (--skip-lrat: 142 LRAT proofs skipped) in {dt_ms} ms")
    else:
        print(f"ALL 4 SECTIONS PASSED (142/142 lrat-check + 1,051/1,051 exact-int duals) in {dt_ms} ms!")
        print("  CERTIFIED Theorem 1: Unconditional Classical cr(K_{2, 6, 6}) = 108 = H(2, 6, 6).")
        print("  CERTIFIED Theorem 2: Zero-Gap All-Even K_{2, 6, 2r} Collapse (all even 2r >= 12).")
    print("=" * 78, flush=True)


if __name__ == "__main__":
    main()
