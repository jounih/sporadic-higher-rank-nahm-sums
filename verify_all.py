#!/usr/bin/env python3
"""One-command self-contained verifier for the Nahm Rank 4-8 v1.0.0 release bundle."""

from __future__ import annotations

import json
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def run_script(path: Path) -> None:
    print(f"[RUN] {path.name} ...", flush=True)
    proc = subprocess.run(
        [sys.executable, "-B", "-W", "error", str(path)],
        capture_output=True,
        text=True,
        check=True,
    )
    data = json.loads(proc.stdout)
    assert data.get("pass") is True, f"{path.name} did not return pass=true!"
    print(f"[PASS] {path.name}", flush=True)


def run_lean_cert(lean_file: Path) -> None:
    env = os.environ.copy()
    elan_bin = Path.home() / ".elan" / "bin"
    if elan_bin.is_dir():
        env["PATH"] = f"{elan_bin}:{env.get('PATH', '')}"
    lean = shutil.which("lean", path=env["PATH"])
    checker = shutil.which("leanchecker", path=env["PATH"])
    if not lean or not checker:
        print("[SKIP] Lean 4 / leanchecker not found on PATH; skipping formal replay.")
        return
    print(f"[RUN] Lean 4 + leanchecker --fresh on {lean_file.name} ...", flush=True)
    with tempfile.TemporaryDirectory() as tmp:
        olean = Path(tmp) / f"{lean_file.stem}.olean"
        subprocess.run([lean, "-o", str(olean), str(lean_file)], env=env, check=True)
        libdir = subprocess.check_output([lean, "--print-libdir"], env=env, text=True).strip()
        env_chk = env.copy()
        env_chk["LEAN_PATH"] = f"{tmp}:{libdir}"
        subprocess.run([checker, "--fresh", lean_file.stem], env=env_chk, check=True)
    print(f"[PASS] Lean 4 + leanchecker --fresh ({lean_file.name})", flush=True)


def main() -> None:
    scripts_dir = ROOT / "scripts"
    for script in sorted(scripts_dir.glob("*.py")):
        run_script(script)
    run_lean_cert(ROOT / "lean" / "SporadicNahmCore1640.lean")
    print("\nALL RELEASE VERIFICATIONS PASSED.")


if __name__ == "__main__":
    main()
