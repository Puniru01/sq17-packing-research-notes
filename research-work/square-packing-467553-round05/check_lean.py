"""Recheck the local packing reduction with the toolchain pinned by goldbach-work."""

import argparse
import hashlib
import json
import os
import re
import subprocess
import tempfile
import time
from pathlib import Path


HERE = Path(__file__).resolve().parent
PREVIOUS = HERE.parent / "square-packing-467553-rounds02-04"
PROJECT = HERE.parents[1] / "goldbach-work" / "lean"
# Each entry lists only the local modules imported by that file.
MODULES = {
    "Frozen24Cells": (PREVIOUS, []),
    "DiagonalCover": (PREVIOUS, []),
    "CentralGrid": (HERE, []),
    "CentralCertificate": (HERE, []),
    "CentralGeometry": (HERE, ["CentralGrid", "CentralCertificate"]),
    "FrozenInterior": (HERE, ["Frozen24Cells", "DiagonalCover", "CentralGeometry"]),
    "RelaxedWitness": (HERE, ["Frozen24Cells"]),
    "NearEndpoint": (HERE, ["Frozen24Cells"]),
    "ProjectionObstruction": (HERE, []),
    "FrozenChainAngle": (HERE, ["ProjectionObstruction"]),
}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def check_axioms(log):
    text = log.read_text(encoding="utf-8")
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    if "sorryAx" in text or "declaration uses 'sorry'" in text:
        raise ValueError(f"unfinished proof reported in {log}")
    for group in re.findall(r"depends on axioms:\s*\[([^\]]*)\]", text):
        extra = {axiom.strip() for axiom in group.split(",")} - allowed
        if extra:
            raise ValueError(f"unexpected axioms in {log}: {sorted(extra)}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("targets", nargs="*",
                        default=["FrozenInterior", "RelaxedWitness", "NearEndpoint", "FrozenChainAngle"])
    parser.add_argument("--build-dir", type=Path,
                        default=Path(tempfile.gettempdir()) / "sq17-467553-lean-round05")
    args = parser.parse_args()
    build = args.build_dir.resolve()
    build.mkdir(parents=True, exist_ok=True)
    lean = subprocess.check_output(["elan", "which", "lean"], cwd=PROJECT,
                                   text=True, encoding="utf-8").strip()
    version = subprocess.check_output([lean, "--version"], text=True, encoding="utf-8").strip()
    packages = sorted((PROJECT / ".lake" / "packages").glob("*/.lake/build/lib/lean"))
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(map(str, [build, *packages]))
    manifest = digest((PROJECT / "lake-manifest.json").read_bytes())
    keys = {}

    def compile_module(name):
        if name in keys:
            return keys[name]
        folder, imports = MODULES[name]
        imported = [compile_module(dep) for dep in imports]
        source = folder / (name + ".lean")
        key = digest(json.dumps([version, manifest, digest(source.read_bytes()), imported]).encode())
        olean = build / (name + ".olean")
        stamp = build / (name + ".checked.json")
        log = build / (name + ".log")
        if olean.is_file() and stamp.is_file() and log.is_file():
            previous = json.loads(stamp.read_text(encoding="utf-8"))
            if previous["key"] == key and previous["olean_sha256"] == digest(olean.read_bytes()):
                check_axioms(log)
                print(f"{name} already checked [{key[:12]}]", flush=True)
                keys[name] = key
                return key
        start = time.monotonic()
        print(f"Checking {name} ...", flush=True)
        with log.open("wb") as out:
            run = subprocess.run([lean, "-j", "1", "-o", str(olean), source.name],
                                 cwd=folder, env=env, stdout=out, stderr=subprocess.STDOUT)
        elapsed = round(time.monotonic() - start, 2)
        print(f"{name} exit={run.returncode} seconds={elapsed} log={log}", flush=True)
        if run.returncode:
            print(log.read_text(encoding="utf-8", errors="replace")[-8000:], flush=True)
            raise SystemExit(run.returncode)
        check_axioms(log)
        stamp.write_text(json.dumps({"key": key, "source_sha256": digest(source.read_bytes()),
                                     "olean_sha256": digest(olean.read_bytes()), "seconds": elapsed,
                                     "lean": version}, indent=2), encoding="utf-8")
        keys[name] = key
        return key

    for target in args.targets:
        if target not in MODULES:
            parser.error("unknown local module " + target)
        compile_module(target)


if __name__ == "__main__":
    main()
