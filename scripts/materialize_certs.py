#!/usr/bin/env python3
"""Portable 1-command certificate materializer and SHA-256 verifier.

Regenerates all `.gitignore`d Lean 4 certificate families from compact in-git
seeds (zero author-local paths, zero network access, pure Python stdlib + C++17
for `prodcert`) and verifies 100% bit-for-bit SHA-256 compliance against every
landed `manifest*.sha256`.

Usage:
  python3 scripts/materialize_certs.py --list
  python3 scripts/materialize_certs.py --all --verify
  python3 scripts/materialize_certs.py --family lp_m3_batch --verify
  python3 scripts/materialize_certs.py --verify-only
"""
from __future__ import annotations

import argparse
import hashlib
import os
import shutil
import subprocess
import sys
import tempfile
import time
from dataclasses import dataclass, field
from pathlib import Path
from typing import Callable

REPO_ROOT = Path(__file__).resolve().parent.parent


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def resolve_manifest_target(repo_root: Path, rel: str, base_subdir: str) -> Path:
    if base_subdir:
        return repo_root / base_subdir / rel
    p = repo_root / rel
    if p.exists() or rel.startswith(("lean/", "codegen/", "scripts/", "docs/")):
        return p
    return repo_root / "lean" / rel


def verify_manifest_file(
    repo_root: Path,
    manifest_rel: str,
    base_subdir: str = "",
) -> tuple[int, int, list[str]]:
    """Verify every line of a sha256 manifest. Returns (ok_count, total_count, errors)."""
    mpath = repo_root / manifest_rel
    if not mpath.is_file():
        return 0, 0, [f"Manifest not found: {manifest_rel}"]
    ok = 0
    total = 0
    errors: list[str] = []
    for lineno, raw in enumerate(mpath.read_text(encoding="utf-8").splitlines(), 1):
        line = raw.strip()
        if not line:
            continue
        parts = line.split(None, 1)
        if len(parts) != 2:
            errors.append(f"{manifest_rel}:{lineno}: malformed line")
            continue
        expected, rel = parts
        total += 1
        target = resolve_manifest_target(repo_root, rel, base_subdir)
        if not target.is_file():
            errors.append(f"MISSING  {rel}")
            continue
        actual = sha256_file(target)
        if actual != expected:
            errors.append(f"MISMATCH {rel} (expected {expected[:12]}, got {actual[:12]})")
        else:
            ok += 1
    return ok, total, errors


def path_size_bytes(path: Path) -> int:
    if not path.exists():
        return 0
    if path.is_file():
        return path.stat().st_size
    return sum(p.stat().st_size for p in path.rglob("*") if p.is_file())


def fmt_size(n: int) -> str:
    if n == 0:
        return "0 B"
    for unit in ("B", "KB", "MB", "GB"):
        if n < 1024 or unit == "GB":
            return f"{n:.1f} {unit}" if unit != "B" else f"{n} B"
        n /= 1024.0
    return f"{n:.1f} GB"


def _find_cxx_and_glpk(
    cxx_override: str | None,
    glpk_inc_override: str | None,
    glpk_lib_override: str | None,
) -> tuple[str, list[str]]:
    cxx = cxx_override or os.environ.get("CXX") or shutil.which("clang++") or shutil.which("g++")
    if not cxx:
        raise RuntimeError("No C++17 compiler found (clang++ or g++ required for graphs_prodcert)")

    flags: list[str] = ["-O3", "-std=c++17"]
    inc_cands = [glpk_inc_override, os.environ.get("GLPK_INCLUDE_DIR"), "/opt/homebrew/include", "/usr/local/include", "/usr/include"]
    lib_cands = [glpk_lib_override, os.environ.get("GLPK_LIB_DIR"), "/opt/homebrew/lib", "/usr/local/lib", "/usr/lib", "/usr/lib/x86_64-linux-gnu", "/usr/lib/aarch64-linux-gnu"]

    found_inc = False
    for d in inc_cands:
        if d and (Path(d) / "glpk.h").is_file():
            if d != "/usr/include":
                flags.append(f"-I{d}")
            found_inc = True
            break
    if not found_inc:
        raise RuntimeError("glpk.h not found; install GLPK (brew install glpk / apt install libglpk-dev) or pass --glpk-include")

    for d in lib_cands:
        if d and any((Path(d) / name).exists() for name in ("libglpk.dylib", "libglpk.so", "libglpk.a")):
            if d not in ("/usr/lib",):
                flags.append(f"-L{d}")
            break
    flags.append("-lglpk")
    return cxx, flags


def _run_cmd(cmd: list[str], cwd: Path, verbose: bool) -> None:
    if verbose:
        print(f"    $ {' '.join(cmd)}", flush=True)
    proc = subprocess.run(
        cmd,
        cwd=str(cwd),
        stdout=None if verbose else subprocess.PIPE,
        stderr=None if verbose else subprocess.STDOUT,
        text=True,
    )
    if proc.returncode != 0:
        if not verbose and proc.stdout:
            tail = "\n".join(proc.stdout.splitlines()[-40:])
            print(tail, file=sys.stderr)
        raise RuntimeError(f"Command failed (rc={proc.returncode}): {' '.join(cmd)}")


def _make_prodcert_runner(
    seed_name: str,
    ns: str,
    out_rel: str,
    max_root_splits: int,
    max_splits: int,
    min_shared: int,
) -> Callable[[Path, argparse.Namespace], None]:
    def runner(repo: Path, args: argparse.Namespace) -> None:
        src = repo / "codegen/prodcert/gen_isodag_cert.cc"
        cxx, flags = _find_cxx_and_glpk(args.cxx, args.glpk_include, args.glpk_lib)
        with tempfile.TemporaryDirectory(prefix="kepler_prodcert_") as td:
            bin_path = Path(td) / "gen_isodag_cert"
            _run_cmd([cxx, *flags, str(src), "-o", str(bin_path)], repo, args.verbose)
            out_dir = repo / out_rel
            out_dir.mkdir(parents=True, exist_ok=True)
            _run_cmd(
                [
                    str(bin_path),
                    "--seed", seed_name,
                    "--max-root-splits", str(max_root_splits),
                    "--max-splits", str(max_splits),
                    "--min-shared", str(min_shared),
                    "--archive-dir", str(repo / "lean/Kepler/Graphs/ArchiveData"),
                    "--ns", ns,
                    "--out-dir", str(out_dir),
                ],
                repo,
                args.verbose,
            )
    return runner


def _make_py_runner(script_rel: str, extra_args: list[str] | None = None, isolated: bool = False) -> Callable[[Path, argparse.Namespace], None]:
    def runner(repo: Path, args: argparse.Namespace) -> None:
        cmd = [sys.executable]
        if isolated:
            cmd.append("-I")
        cmd.append(str(repo / script_rel))
        if extra_args:
            cmd.extend(extra_args)
        _run_cmd(cmd, repo, args.verbose)
    return runner


@dataclass(frozen=True)
class FamilySpec:
    name: str
    manifest_rel: str
    base_subdir: str
    seed_paths: tuple[str, ...]
    generator_desc: str
    materialize_fn: Callable[[Path, argparse.Namespace], None] | None
    aliases: tuple[str, ...] = field(default_factory=tuple)
    upcoming: bool = False


FAMILIES: list[FamilySpec] = [
    FamilySpec(
        name="wt1_dc_leaves",
        manifest_rel="lean/scripts/wt1emit/manifest.sha256",
        base_subdir="",
        seed_paths=("lean/scripts/wt1emit/boxes221.json",),
        generator_desc="lean/scripts/wt1emit/gen_all.py",
        materialize_fn=_make_py_runner("lean/scripts/wt1emit/gen_all.py", isolated=True),
    ),
    FamilySpec(
        name="graphs_prodcert",
        manifest_rel="codegen/prodcert/manifest_quad.sha256",
        base_subdir="lean",
        seed_paths=("lean/Kepler/Graphs/ArchiveData/Quad.lean",),
        generator_desc="codegen/prodcert/gen_isodag_cert.cc (quad)",
        materialize_fn=_make_prodcert_runner(
            "quad", "Kepler.Graphs.QuadIsoCert", "lean/Kepler/Graphs/QuadIsoCert",
            max_root_splits=250, max_splits=1200, min_shared=25,
        ),
        aliases=("graphs_prodcert_quad", "quad_isocert"),
    ),
    FamilySpec(
        name="nli_has140",
        manifest_rel="codegen/nli_has140/manifest_has140.sha256",
        base_subdir="lean",
        seed_paths=("codegen/nli_has140/seeds_all19.json", "codegen/nli_has140/packed_k2_mirror.py"),
        generator_desc="codegen/nli_has140/emit_has140.py --all18",
        materialize_fn=_make_py_runner("codegen/nli_has140/emit_has140.py", ["--all18"]),
    ),
    FamilySpec(
        name="nli_has140_has1",
        manifest_rel="codegen/nli_has140/manifest_has140_has1.sha256",
        base_subdir="lean",
        seed_paths=("codegen/nli_has140/packed_k2_mirror.py",),
        generator_desc="codegen/nli_has140/emit_has140_has1.py",
        materialize_fn=_make_py_runner("codegen/nli_has140/emit_has140_has1.py"),
    ),
    FamilySpec(
        name="nli_ox_y4",
        manifest_rel="codegen/nli_ox_compact/manifest_ox_y4.sha256",
        base_subdir="",
        seed_paths=("codegen/nli_ox_compact/certs_y4",),
        generator_desc="codegen/nli_ox_compact/emit_ox_y4.py",
        materialize_fn=_make_py_runner("codegen/nli_ox_compact/emit_ox_y4.py"),
    ),
    FamilySpec(
        name="nli_ox_waveA",
        manifest_rel="codegen/nli_ox_compact/manifest_ox_waveA.sha256",
        base_subdir="",
        seed_paths=("codegen/nli_ox_compact/certs_waveA.tar.gz",),
        generator_desc="codegen/nli_ox_compact/emit_ox_waveA.py",
        materialize_fn=_make_py_runner("codegen/nli_ox_compact/emit_ox_waveA.py"),
    ),
    FamilySpec(
        name="nli_ox_waveB",
        manifest_rel="codegen/nli_ox_compact/manifest_ox_waveB.sha256",
        base_subdir="",
        seed_paths=("codegen/nli_ox_compact/certs_waveB",),
        generator_desc="codegen/nli_ox_compact/emit_ox_waveB.py",
        materialize_fn=_make_py_runner("codegen/nli_ox_compact/emit_ox_waveB.py"),
    ),
    FamilySpec(
        name="nli_t11_direct",
        manifest_rel="codegen/nli_t11_direct/manifest_t11_direct.sha256",
        base_subdir="",
        seed_paths=("codegen/nli_t11_direct/c2_c3_v2_meta.json",),
        generator_desc="codegen/nli_t11_direct/gen_all.py",
        materialize_fn=_make_py_runner("codegen/nli_t11_direct/gen_all.py"),
    ),
    FamilySpec(
        name="lp_m3_batch",
        manifest_rel="codegen/lp_m3/manifest_m3.sha256",
        base_subdir="",
        seed_paths=("codegen/lp_m3/seeds/m3_fleet_19237.bin.xz",),
        generator_desc="codegen/lp_m3/gen_m3_fleet.py",
        materialize_fn=_make_py_runner("codegen/lp_m3/gen_m3_fleet.py"),
    ),
    FamilySpec(
        name="lp_m25_fleet",
        manifest_rel="codegen/lp_m25/manifest_m25_462.sha256",
        base_subdir="",
        seed_paths=("codegen/lp_m25/seeds/m25_fleet_462.bin.xz",),
        generator_desc="codegen/lp_m25/gen_m25_fleet.py",
        materialize_fn=_make_py_runner("codegen/lp_m25/gen_m25_fleet.py"),
    ),
    # -------------------------------------------------------------------------
    # Drop-in hooks for upcoming Standard-Three families (auto-activate once
    # their manifest*.sha256 lands in git!).
    # -------------------------------------------------------------------------
    FamilySpec(
        name="graphs_prodcert_hex",
        manifest_rel="codegen/prodcert/manifest_hex.sha256",
        base_subdir="lean",
        seed_paths=("lean/Kepler/Graphs/ArchiveData/Hex.lean",),
        generator_desc="codegen/prodcert/gen_isodag_cert.cc (hex)",
        materialize_fn=_make_prodcert_runner(
            "hex", "Kepler.Graphs.HexIsoCert", "lean/Kepler/Graphs/HexIsoCert",
            max_root_splits=250, max_splits=1200, min_shared=25,
        ),
        aliases=("hex_isocert",),
        upcoming=True,
    ),
    FamilySpec(
        name="graphs_prodcert_pent",
        manifest_rel="codegen/prodcert/manifest_pent.sha256",
        base_subdir="lean",
        seed_paths=("lean/Kepler/Graphs/ArchiveData/Pent.lean",),
        generator_desc="codegen/prodcert/gen_isodag_cert.cc (pent)",
        materialize_fn=_make_prodcert_runner(
            "pent", "Kepler.Graphs.PentIsoCert", "lean/Kepler/Graphs/PentIsoCert",
            max_root_splits=250, max_splits=1200, min_shared=25,
        ),
        aliases=("pent_isocert",),
        upcoming=True,
    ),
    FamilySpec(
        name="lp_mixed16",
        manifest_rel="codegen/lp_mixed16/manifest_mixed16.sha256",
        base_subdir="",
        seed_paths=("codegen/lp_mixed16/seeds",),
        generator_desc="codegen/lp_mixed16/gen_mixed16_fleet.py",
        materialize_fn=_make_py_runner("codegen/lp_mixed16/gen_mixed16_fleet.py"),
        aliases=("mixed16",),
        upcoming=True,
    ),
    FamilySpec(
        name="nli_lp_l2plus",
        manifest_rel="codegen/nli_lp_compact/manifest_lp_l2plus.sha256",
        base_subdir="",
        seed_paths=("codegen/nli_lp_compact/certs_l2plus",),
        generator_desc="codegen/nli_lp_compact/emit_lp_l2plus.py",
        materialize_fn=_make_py_runner("codegen/nli_lp_compact/emit_lp_l2plus.py"),
        aliases=("lp_compact_l2plus",),
        upcoming=True,
    ),
    FamilySpec(
        name="nli_rest_compact",
        manifest_rel="codegen/nli_rest_compact/manifest_rest_compact.sha256",
        base_subdir="",
        seed_paths=("codegen/nli_rest_compact/seeds",),
        generator_desc="codegen/nli_rest_compact/emit_rest_compact.py",
        materialize_fn=_make_py_runner("codegen/nli_rest_compact/emit_rest_compact.py"),
        aliases=("rest_compact",),
        upcoming=True,
    ),
]


def active_families(repo: Path) -> list[FamilySpec]:
    return [f for f in FAMILIES if (not f.upcoming) or (repo / f.manifest_rel).is_file()]


def lookup_family(name: str) -> FamilySpec:
    for f in FAMILIES:
        if f.name == name or name in f.aliases:
            return f
    valid = ", ".join(f.name for f in FAMILIES)
    raise SystemExit(f"Unknown family '{name}'. Valid families: {valid}")


def cmd_list(repo: Path) -> int:
    print(f"{'FAMILY':22s} {'STATUS':10s} {'ENTRIES':>8s} {'SEED_SIZE':>10s}  MANIFEST")
    print("-" * 92)
    tot_entries = 0
    tot_seed = 0
    for f in FAMILIES:
        mpath = repo / f.manifest_rel
        if not mpath.is_file():
            status = "UPCOMING" if f.upcoming else "NO_MANIF"
            print(f"{f.name:22s} {status:10s} {'-':>8s} {'-':>10s}  {f.manifest_rel}")
            continue
        ok, total, errs = verify_manifest_file(repo, f.manifest_rel, f.base_subdir)
        seed_sz = sum(path_size_bytes(repo / s) for s in f.seed_paths)
        tot_entries += total
        tot_seed += seed_sz
        if ok == total and not errs:
            status = "OK"
        elif ok == 0:
            status = "MISSING"
        else:
            status = f"DRIFT({total-ok})"
        print(f"{f.name:22s} {status:10s} {total:8d} {fmt_size(seed_sz):>10s}  {f.manifest_rel}")
    print("-" * 92)
    print(f"{'TOTAL (active)':22s} {'':10s} {tot_entries:8d} {fmt_size(tot_seed):>10s}")
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(
        description="Materialize and SHA-256 verify all gitignored Kepler Lean 4 certificate families."
    )
    ap.add_argument("--list", action="store_true", help="List all registered certificate families and status")
    ap.add_argument("--all", action="store_true", help="Materialize all active (landed) certificate families")
    ap.add_argument("--family", action="append", default=[], help="Materialize specific family (repeatable)")
    ap.add_argument("--verify", action="store_true", help="Verify SHA-256 manifests after materializing")
    ap.add_argument("--verify-only", action="store_true", help="Only verify SHA-256 manifests (no generation)")
    ap.add_argument("--repo-root", type=Path, default=REPO_ROOT, help="Repository root (default: auto)")
    ap.add_argument("--cxx", default=None, help="C++17 compiler override for prodcert")
    ap.add_argument("--glpk-include", default=None, help="GLPK include dir override for prodcert")
    ap.add_argument("--glpk-lib", default=None, help="GLPK lib dir override for prodcert")
    ap.add_argument("-v", "--verbose", action="store_true", help="Stream generator stdout/stderr")
    args = ap.parse_args()

    repo = args.repo_root.resolve()

    if args.list:
        return cmd_list(repo)

    if not args.all and not args.family and not args.verify_only and not args.verify:
        ap.print_help()
        return 1

    if args.family:
        selected = [lookup_family(n) for n in args.family]
    else:
        selected = active_families(repo)

    do_materialize = (args.all or bool(args.family)) and not args.verify_only
    do_verify = args.verify or args.verify_only

    t_start = time.monotonic()

    if do_materialize:
        print(f"=== Materializing {len(selected)} certificate families in {repo} ===", flush=True)
        for f in selected:
            if not (repo / f.manifest_rel).is_file():
                print(f"[SKIP] {f.name}: manifest {f.manifest_rel} not yet landed", flush=True)
                continue
            assert f.materialize_fn is not None
            t0 = time.monotonic()
            print(f"[GEN ] {f.name:22s} <- {f.generator_desc}", flush=True)
            f.materialize_fn(repo, args)
            print(f"[DONE] {f.name:22s} ({time.monotonic() - t0:.1f}s)", flush=True)

    if do_verify:
        print(f"\n=== SHA-256 Manifest Verification ({len(selected)} families) ===", flush=True)
        total_ok = 0
        total_all = 0
        failed_families: list[str] = []
        for f in selected:
            if not (repo / f.manifest_rel).is_file():
                print(f"[SKIP] {f.name:22s} (upcoming; manifest not landed)")
                continue
            ok, total, errs = verify_manifest_file(repo, f.manifest_rel, f.base_subdir)
            total_ok += ok
            total_all += total
            if errs:
                failed_families.append(f.name)
                print(f"[FAIL] {f.name:22s} {ok}/{total} OK ({len(errs)} errors)")
                for e in errs[:10]:
                    print(f"       {e}")
                if len(errs) > 10:
                    print(f"       ... and {len(errs) - 10} more")
            else:
                print(f"[PASS] {f.name:22s} {ok}/{total} OK  ({f.manifest_rel})")

        elapsed = time.monotonic() - t_start
        if failed_families:
            print(
                f"\nMATERIALIZE/VERIFY FAIL: {total_ok}/{total_all} files OK, "
                f"failed families={failed_families} ({elapsed:.1f}s)",
                file=sys.stderr,
            )
            return 1
        print(
            f"\nMATERIALIZE/VERIFY PASS: {total_ok}/{total_all} files verified 100% SHA-256 OK "
            f"across {len(selected)} families ({elapsed:.1f}s)"
        )

    return 0


if __name__ == "__main__":
    sys.exit(main())
