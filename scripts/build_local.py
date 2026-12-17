#!/usr/bin/env python3
"""Dependency-ordered Lean 4.36.0 local builder using a prebuilt Mathlib package cache.

Set TOOLCHAIN_BIN (directory containing `lean`) and PKGS (directory containing
prebuilt `<pkg>/.lake/build/lib/lean` trees, e.g. `.lake/packages`).
"""
from pathlib import Path
import os
import re
import subprocess
import sys
import time

REPO = Path(__file__).resolve().parent.parent
SRC = REPO / "src"
OLEAN = Path(os.environ.get("OLEAN_DIR", str(REPO / "local_olean")))
LOGS = Path(os.environ.get("LOG_DIR", str(REPO / "build" / "compile_logs")))
LOGS.mkdir(parents=True, exist_ok=True)
OLEAN.mkdir(parents=True, exist_ok=True)

TOOLCHAIN_BIN = os.environ.get("TOOLCHAIN_BIN")
PKGS = os.environ.get("PKGS")
if not TOOLCHAIN_BIN or not PKGS:
    sys.stderr.write("Error: set TOOLCHAIN_BIN and PKGS environment variables (or run `lake build`).\n")
    sys.exit(2)

pkg_libs = [str(p) for p in sorted(Path(PKGS).glob("*/.lake/build/lib/lean")) if p.is_dir()]
if not pkg_libs:
    sys.stderr.write(f"Error: no `*/.lake/build/lib/lean` directories found under PKGS={PKGS}\n")
    sys.exit(2)

os.environ["PATH"] = f"{TOOLCHAIN_BIN}:{os.environ.get('PATH', '')}"
os.environ["LEAN_PATH"] = ":".join([str(OLEAN)] + pkg_libs)

files = {}
for p in sorted(SRC.glob("*.lean")):
    files[p.stem] = p

deps = {
    m: [
        imp
        for imp in re.findall(r"(?m)^\s*(?:public\s+)?import\s+([A-Za-z0-9_.]+)", p.read_text(encoding="utf-8"))
        if imp in files
    ]
    for m, p in files.items()
}

targets = sys.argv[1:] or ["Theorem1_2_Final"]
timeout_s = int(os.environ.get("BUILD_TIMEOUT", "600"))
force = os.environ.get("BUILD_FORCE", "0") == "1"

done, failed = set(), set()
built = skipped = 0
t0 = time.monotonic()


def build(m: str) -> bool:
    global built, skipped
    if m in done:
        return True
    if m not in files:
        print(f"MISSING {m}", flush=True)
        failed.add(m)
        return False
    for d in deps[m]:
        if not build(d):
            failed.add(m)
            return False
    p = files[m]
    out = OLEAN / f"{m}.olean"
    if not force and out.exists():
        mtime = out.stat().st_mtime
        if mtime >= p.stat().st_mtime and all(
            (OLEAN / f"{d}.olean").exists() and (OLEAN / f"{d}.olean").stat().st_mtime <= mtime
            for d in deps[m]
        ):
            done.add(m)
            skipped += 1
            return True
    t1 = time.monotonic()
    print(f"BUILD {m}", flush=True)
    log_path = LOGS / f"{m}.compile.log"
    try:
        with log_path.open("w", encoding="utf-8") as f:
            proc = subprocess.run(
                [str(Path(TOOLCHAIN_BIN) / "lean"), "-j", "1", "-o", str(out), str(p)],
                cwd=str(SRC),
                stdout=f,
                stderr=subprocess.STDOUT,
                timeout=timeout_s,
            )
            rc = proc.returncode
            f.write(f"\nEXIT {rc}\n")
    except subprocess.TimeoutExpired:
        rc = 124
    dt = round(time.monotonic() - t1, 2)
    print(f"RESULT {m} rc={rc} dt={dt}s", flush=True)
    if rc != 0:
        failed.add(m)
        if out.exists():
            out.unlink()
        return False
    done.add(m)
    built += 1
    return True


for tgt in targets:
    build(tgt)

print(
    f"SUMMARY done={len(done)} built={built} skipped={skipped} failed={len(failed)} "
    f"elapsed={round(time.monotonic() - t0, 2)}s failed_list={sorted(failed)}",
    flush=True,
)
sys.exit(1 if failed else 0)
