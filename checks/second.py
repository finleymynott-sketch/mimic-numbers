#!/usr/bin/env python3
"""Replay with the upstream Lean4Lean checker in a fresh environment."""
from collections import Counter
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from fetch import ROOT, repository

CHECKER_URL = "https://github.com/digama0/lean4lean"
CHECKER_REV = "8a3735aa0b6674445a04ec48a75fdbdd3343020a"


def checker():
    # The last upstream 4.33 branch commit targets 4.33.0. Build it with
    # the same patch release and the same Batteries as the proof package.
    preferred = ROOT / ".tools" / "lean4lean"
    folder = preferred if preferred.exists() else ROOT / ".lake" / "external" / "lean4lean"
    repository(folder, CHECKER_URL, CHECKER_REV)
    rev = json.loads((folder / "lake-manifest.json").read_text())["packages"][0]["rev"]
    bat = ROOT / ".lake" / "packages" / "batteries"
    actual = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True, cwd=bat).strip()
    if rev != actual:
        raise RuntimeError("The project and the checker require different Batteries commits.")
    target = folder / ".lake" / "packages" / "batteries"
    if not target.exists():
        target.parent.mkdir(parents=True, exist_ok=True)
        target.symlink_to(bat, target_is_directory=True)
    elif target.resolve() != bat.resolve():
        repository(target, "https://github.com/leanprover-community/batteries", rev)
    toolchain = (ROOT / "lean-toolchain").read_text().strip()
    print(f"Lean4Lean {CHECKER_REV}, built with {toolchain}", flush=True)
    env = dict(os.environ, ELAN_TOOLCHAIN=toolchain)
    for name in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LAKE_HOME"):
        env.pop(name, None)
    proc = subprocess.run(["lake", "build", "lean4lean"], cwd=folder, env=env, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if proc.returncode:
        raise RuntimeError(proc.stdout[-4000:])
    return folder / ".lake" / "build" / "bin" / "lean4lean"


def check_log(inventory, lines):
    expected = set()
    kinds = Counter()
    modules = set()
    for line in inventory.splitlines():
        module, kind, name = line.split("\t")
        modules.add(module)
        kinds[kind] += 1
        if kind == "compiler" and not name.endswith("._unsafe_rec"):
            raise RuntimeError(f"Unexpected unsafe declaration {name}")
        if kind in ("thmDecl", "defnDecl", "inductDecl"):
            expected.add((kind, name))
        elif kind not in ("constructor", "recursor", "compiler"):
            raise RuntimeError(f"Unexpected declaration type {kind}")
    if not kinds["thmDecl"] or not modules:
        raise RuntimeError("No project theorems found")
    total = None
    for line in lines:
        # Lean's four built-in Quot operations are logged without a name.
        if line.rstrip("\n") == "adding quotDecl":
            continue
        if line.startswith("adding "):
            _, kind, name = line.rstrip("\n").split(" ", 2)
            if kind == "inductDecl":
                name = name.strip("[]")
            expected.discard((kind, name))
        elif line.startswith("checked ") and line.strip().endswith(" declarations"):
            total = int(line.split()[1])
    if not total or expected:
        raise RuntimeError(f"Replay incomplete. Count {total}, missing {sorted(expected)[:10]}")
    print(f"Lean4Lean replayed {total} declarations in a fresh environment, including imports.")
    print(f"Matched all {kinds['thmDecl']} project theorem declarations, {kinds['defnDecl']} "
          f"definitions and {kinds['inductDecl']} inductive types in {len(modules)} modules.")
    print(f"The checker regenerates {kinds['constructor']} constructors and "
          f"{kinds['recursor']} recursors. It omits {kinds['compiler']} compiler-generated "
          "unsafe recursion helpers. No theorem was omitted.")


def main():
    os.chdir(ROOT)
    binary = checker()
    inventory = subprocess.check_output(["lake", "env", "lean", "-DwarningAsError=true",
                                         "checks/Inventory.lean"], text=True)
    with TemporaryDirectory(prefix="mimic-replay-") as temp:
        module = Path(temp) / "CompleteMimic.lean"
        module.write_text("import Solution\n")
        subprocess.run(["lake", "env", "lean", "-R", temp, "-o", str(module.with_suffix(".olean")),
                        str(module)], check=True)
        # A name outside the Solution.* prefix selects exactly one root.
        # The selected root imports Solution and the checker rebuilds its full closure.
        env = dict(os.environ, LEAN_NUM_THREADS="1")
        paths = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], text=True).strip()
        env["LEAN_PATH"] = temp + os.pathsep + paths
        log = Path(temp) / "replay.log"
        print("Starting the Lean4Lean fresh replay and name comparison", flush=True)
        with log.open("w") as sink:
            proc = subprocess.run([str(binary), "--fresh", "--verbose", "CompleteMimic"],
                                  env=env, stdout=sink, stderr=subprocess.STDOUT)
        if proc.returncode:
            raise RuntimeError(log.read_text(errors="replace")[-3000:])
        with log.open() as lines:
            check_log(inventory, lines)


if __name__ == "__main__":
    main()
