"""Clean, serial Lean build with a source inventory and a joint proof export."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time

from replay import EXPORT, TARGETS


PROJECT = Path(__file__).resolve().parent.parent
WORKSPACE = PROJECT.parent.parent
ENV = WORKSPACE / "env"
MERTENS = "Conjectures.Goldbach.Landau1900Selberg1954KPrimeFactorsAsymptotic.Mertens"
SIEVE = (
    "Square", "Buchstab", "Orthogonal", "Statement", "CoeffBound", "SingleHits",
    "FiniteSelberg", "Level", "Markov", "CRTCount", "DivisorBound",
)
LOCAL = (
    "OWMatching", "OWWindow", "OWParams", "OWEstimates", "OWSelberg",
    "OWResidues", "OWEuler", "OWTuples", "OstmannWindows",
)
MATHLIB = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
LEAN = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
STRICT = ["-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "-DwarningAsError=true"]


def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def source_path(module):
    relative = Path(*module.split(".")).with_suffix(".lean")
    if module == "Audit":
        return PROJECT / "verify" / relative
    if module in LOCAL:
        return PROJECT / "src" / relative
    if (PROJECT / "deps").is_dir():
        return PROJECT / "deps" / relative
    if module in SIEVE:
        return PROJECT.parent / "dimension-two-sieve" / "src" / relative
    return ENV / "h2-4.36" / "lean" / relative


def run():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True, help="Parent of the new clean build")
    parser.add_argument("--bin", type=Path, default=ENV / "tools/lean-4.36.0-windows/bin")
    parser.add_argument("--packages", type=Path, default=ENV / "h2-4.36/lean/.lake/packages")
    args = parser.parse_args()
    binaries = args.bin.resolve()
    packages = args.packages.resolve()
    manifest = packages.parent.parent / "lake-manifest.json"
    spec = json.loads(manifest.read_text("utf8"))
    if not any(p["name"] == "mathlib" and p["rev"] == MATHLIB for p in spec["packages"]):
        raise ValueError("Unexpected Mathlib pin")
    version = subprocess.check_output([binaries / "lean", "--version"], text=True).strip()
    if "version 4.36.0," not in version or LEAN not in version:
        raise ValueError(version)
    args.out.mkdir(parents=True, exist_ok=True)
    fresh = Path(tempfile.mkdtemp(prefix="clean-", dir=args.out.resolve()))
    print(fresh, flush=True)
    objects = fresh / "objects"
    objects.mkdir()
    roots = [objects] + [packages / p["name"] / ".lake/build/lib/lean" for p in spec["packages"]]
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(map(str, roots))
    env["LEAN_NUM_THREADS"] = "1"
    env.pop("LEAN_SRC_PATH", None)
    env.pop("LEAN_SYSROOT", None)
    plan = (*SIEVE, MERTENS, *LOCAL, "Audit")
    if {p.stem for p in (PROJECT / "src").glob("*.lean")} != set(LOCAL):
        raise ValueError("Unexpected source inventory")
    inventory = {}
    for module in plan:
        source = source_path(module)
        if module != "Audit" and re.search(
            r"\b(sorry|admit|axiom|native_decide|unsafe)\b", source.read_text("utf8")
        ):
            raise ValueError(f"Review proof source {module}")
        inventory[module] = digest(source)
    (fresh / "sources.json").write_text(json.dumps(inventory, indent=2) + "\n", "utf8")
    with (fresh / "build.log").open("w", encoding="utf8") as log:
        print(version, f"Mathlib {MATHLIB}", "Local flags: -j1 -M8192 --tstack=65536 " +
              " ".join(STRICT), "Upstream Mertens uses Lean defaults for elaboration.", sep="\n", file=log)
        for i, module in enumerate(plan, 1):
            source = source_path(module)
            rel = Path(*module.split("."))
            root = source.parents[len(rel.parts) - 1]
            obj = (objects / rel).with_suffix(".olean")
            obj.parent.mkdir(parents=True, exist_ok=True)
            print(f"{i}/{len(plan)} {module}", flush=True)
            start = time.monotonic()
            flags = [] if module == MERTENS else STRICT
            result = subprocess.run(
                [binaries / "lean", "-j1", "-M8192", "--tstack=65536", *flags,
                 "-o", obj, source.relative_to(root)], cwd=root, env=env,
                stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            )
            (fresh / f"{module}.log").write_bytes(result.stdout)
            if result.returncode or result.stdout:
                sys.stdout.buffer.write(result.stdout)
                sys.stdout.flush()
            result.check_returncode()
            print(f"PASS {module} {time.monotonic() - start:.1f}s", file=log, flush=True)
    if any(digest(source_path(m)) != inventory[m] for m in plan):
        raise RuntimeError("Proof sources changed during compilation")
    export = fresh / EXPORT
    with export.open("xb") as out:
        subprocess.run([binaries / "leanexport", "OstmannWindows", "--", *TARGETS],
                       cwd=fresh, env=env, stdout=out, check=True)
    sha = digest(export)
    export.with_suffix(".sha256").write_text(f"{sha}  {EXPORT}\n", "ascii")
    print("Exported", export.stat().st_size, "bytes", sha, flush=True)


if __name__ == "__main__":
    run()
