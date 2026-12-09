#!/usr/bin/env python3
"""Master standalone verification runner for Release #10 (schulzee/harborth-k26n-k24n-bridges v1.0.0).

Modes:
  --fast : (~12-16s) Exact-inventory SHA256SUMS + strict AST (0 Div, 0 Assert, 0 Float) audit
           + Theorem 1 (#151A, ~3s) + Theorem 2 (#152, ~5.5s, 100% pure stdlib)
           + Theorem 3 (#153 with --skip-lrat, ~2s: 48,415 profiles + 1,051 exact-int duals)
           + Theorem 5 (#158, ~1.3s, 100% pure stdlib).
  --full : Runs SHA256SUMS + AST 0/0/0 + ALL 5 primary verifiers in FULL (including 142/142
           LRAT on Theorem 3 and 238/238 LRAT + 383/383 int64 BM + 309/309 Farkas duals on Theorem 4).

Usage:
    OMP_NUM_THREADS=1 python3 -B -O -W error verifiers/run_all.py --fast
    OMP_NUM_THREADS=1 python3 -B -O -W error verifiers/run_all.py --full --jobs 2
"""

import argparse
import ast
import hashlib
import os
import subprocess
import sys
import time
from pathlib import Path

VER_DIR = Path(__file__).resolve().parent
RELEASE_ROOT = VER_DIR.parent

PRIMARY_VERIFIERS = [
    "verify_k2mn_and_alleven_3axis.py",
    "verify_k242c_exact_rho1_and_universal_peeling.py",
    "verify_k266_and_k26_alleven.py",
    "verify_k26_7_to_10_exact_unconditional.py",
    "verify_antipodal_shellability_and_obstructions.py",
]


def require(cond, msg):
    if not cond:
        raise RuntimeError("VERIFICATION FAILED: " + msg)


def fmt_ms(ns):
    ms = ns // 1000000
    tenths = (ns // 100000) % 10
    return f"{ms}.{tenths} ms"


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def verify_sha256sums():
    manifest = RELEASE_ROOT.joinpath("SHA256SUMS")
    require(manifest.is_file(), "Missing SHA256SUMS manifest")
    seen = {}
    with open(manifest, "r", encoding="utf-8") as f:
        for lineno, raw in enumerate(f, 1):
            line = raw.strip()
            if not line or line.startswith("#"):
                continue
            parts = line.split(None, 1)
            require(len(parts) == 2, f"Malformed SHA256SUMS line {lineno}")
            digest, rel = parts[0], parts[1].lstrip("*")
            require(rel not in seen, f"Duplicate SHA256SUMS entry: {rel}")
            seen[rel] = digest

    disk = set()
    for dp, dns, fns in os.walk(RELEASE_ROOT):
        dns[:] = [d for d in dns if d not in (".git", "__pycache__", ".lake")]
        for fn in fns:
            if fn in ("SHA256SUMS", ".DS_Store"):
                continue
            rel = os.path.relpath(os.path.join(dp, fn), RELEASE_ROOT).replace(os.sep, "/")
            disk.add(rel)

    missing = sorted(disk - set(seen.keys()))
    extra = sorted(set(seen.keys()) - disk)
    require(not missing, f"Files on disk missing from SHA256SUMS: {missing}")
    require(not extra, f"Entries in SHA256SUMS missing from disk: {extra}")

    for rel in sorted(seen.keys()):
        got = sha256_file(RELEASE_ROOT.joinpath(rel))
        require(got == seen[rel], f"SHA-256 mismatch for {rel}")
    print(f"[SHA256SUMS] Verified exact inventory: {len(seen)}/{len(seen)} digests OK.", flush=True)


def verify_ast_000():
    all_scripts = list(PRIMARY_VERIFIERS) + ["run_all.py"]
    for name in all_scripts:
        p = VER_DIR.joinpath(name)
        require(p.is_file(), f"Missing verifier script: {name}")
        tree = ast.parse(p.read_text(encoding="utf-8"), filename=str(p))
        n_div = sum(isinstance(n, ast.Div) for n in ast.walk(tree))
        n_assert = sum(isinstance(n, ast.Assert) for n in ast.walk(tree))
        n_float = sum(isinstance(n, ast.Constant) and isinstance(n.value, float) for n in ast.walk(tree))
        require(n_div == 0, f"{name} contains {n_div} ast.Div true-division operators")
        require(n_assert == 0, f"{name} contains {n_assert} assert statements")
        require(n_float == 0, f"{name} contains {n_float} float literals")
    print(f"[AST AUDIT]  All {len(all_scripts)}/{len(all_scripts)} verifiers PASS strict 0/0/0 (0 Div, 0 Assert, 0 Float).", flush=True)


def run_step(idx, total, label, script_name, extra_args=()):
    print(f"\n[{idx}/{total}] Running {script_name} ({label}) ...", flush=True)
    cmd = [sys.executable, "-B", "-O", "-W", "error", str(VER_DIR.joinpath(script_name))]
    cmd.extend(extra_args)
    env = dict(os.environ)
    env.setdefault("OMP_NUM_THREADS", "1")
    t0 = time.perf_counter_ns()
    res = subprocess.run(cmd, env=env, cwd=str(RELEASE_ROOT))
    dt = time.perf_counter_ns() - t0
    require(res.returncode == 0, f"{script_name} failed with exit code {res.returncode}")
    print(f"      -> [PASS] {script_name} in {fmt_ms(dt)}", flush=True)


def main():
    ap = argparse.ArgumentParser(description="Master verifier runner for Release #10 (harborth-k26n-k24n-bridges v1.0.0)")
    mode = ap.add_mutually_exclusive_group()
    mode.add_argument("--fast", action="store_true", help="Run fast pure-stdlib smoke-check suite (~10-15s)")
    mode.add_argument("--full", action="store_true", help="Run complete verification suite (incl. full LRAT & int64 BM)")
    ap.add_argument("--jobs", type=int, default=2, help="Parallel worker count for LRAT verifiers (default: 2)")
    ap.add_argument("--cadical", default=None, help="Optional explicit path to cadical binary")
    ap.add_argument("--lrat-check", dest="lrat_check", default=None, help="Optional explicit path to lrat-check binary")
    ap.add_argument("--skip-sha", action="store_true", help="Skip SHA256SUMS verification (dev only)")
    args = ap.parse_args()

    t_start = time.perf_counter_ns()
    print("=" * 92, flush=True)
    print("HARBORTH RELEASE #10 (v1.0.0) — STANDALONE VERIFICATION SUITE", flush=True)
    print(f"Python: {sys.version.split()[0]} | Mode: {'FULL' if args.full else 'FAST'} | Jobs: {args.jobs}", flush=True)
    print("=" * 92, flush=True)

    if not args.skip_sha:
        verify_sha256sums()
    verify_ast_000()

    sat_flags = ["--jobs", str(args.jobs)]
    if args.cadical is not None:
        sat_flags.extend(["--cadical", args.cadical])
    if args.lrat_check is not None:
        sat_flags.extend(["--lrat-check", args.lrat_check])

    if args.full:
        steps = [
            ("Theorem 1 (#151A): Unconditional 3-Axis All-Even Reduction & Exact Identities", "verify_k2mn_and_alleven_3axis.py", ()),
            ("Theorem 2 (#152): Exact rho_A <= 1 on ALL K_{2,4,2c} & Universal All-(a,b,c) Peeling", "verify_k242c_exact_rho1_and_universal_peeling.py", ()),
            ("Theorem 3 (#153): Unconditional cr(K_{2,6,6})=108 & Zero-Gap K_{2,6,2r} Collapse (142 LRAT)", "verify_k266_and_k26_alleven.py", tuple(sat_flags)),
            ("Theorem 4 (#156): Complete K_{2,6,7..10} Woodall Horizon (238 LRAT + 383 BM + 309 Duals)", "verify_k26_7_to_10_exact_unconditional.py", tuple(sat_flags)),
            ("Theorem 5 (#158): Universal Antipodal Shellability & Felsner-Type Obstructions", "verify_antipodal_shellability_and_obstructions.py", ()),
        ]
    else:
        steps = [
            ("Theorem 1 (#151A): Unconditional 3-Axis All-Even Reduction & Exact Identities", "verify_k2mn_and_alleven_3axis.py", ()),
            ("Theorem 2 (#152): Exact rho_A <= 1 on ALL K_{2,4,2c} & Universal All-(a,b,c) Peeling", "verify_k242c_exact_rho1_and_universal_peeling.py", ()),
            ("Theorem 3 (#153 --skip-lrat): 48,415 Profiles + 1,051 Exact-Int Farkas Duals", "verify_k266_and_k26_alleven.py", ("--skip-lrat",)),
            ("Theorem 5 (#158): Universal Antipodal Shellability & Felsner-Type Obstructions", "verify_antipodal_shellability_and_obstructions.py", ()),
        ]

    for i, (label, script, extra) in enumerate(steps, 1):
        run_step(i, len(steps), label, script, extra)

    dt_all = time.perf_counter_ns() - t_start
    print("\n" + "=" * 92, flush=True)
    print(f"ALL {len(steps)}/{len(steps)} STEPS PASSED in {fmt_ms(dt_all)}!", flush=True)
    print("=" * 92, flush=True)


if __name__ == "__main__":
    main()
