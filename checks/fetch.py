#!/usr/bin/env python3
"""Fetch precisely the Git revisions in the Lake lockfile, with shallow history."""
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]


def repository(path, url, revision):
    """Only create missing checkouts. Never reset or clean a working tree."""
    if not re.fullmatch(r"[0-9a-f]{40}", revision):
        raise ValueError("Expected a pinned Git commit")
    if not re.fullmatch(r"https://github\.com/[\w.-]+/[\w.-]+", url):
        raise ValueError("Unexpected dependency URL")
    if not path.exists():
        path.parent.mkdir(parents=True, exist_ok=True)
        with TemporaryDirectory(dir=path.parent) as temp:
            staging = Path(temp) / "source"
            subprocess.run(["git", "init", "--quiet", str(staging)], check=True)
            subprocess.run(["git", "remote", "add", "origin", url], cwd=staging, check=True)
            subprocess.run(["git", "fetch", "--quiet", "--depth=1", "origin", revision],
                           cwd=staging, check=True)
            subprocess.run(["git", "checkout", "--quiet", "--detach", revision],
                           cwd=staging, check=True)
            staging.rename(path)
    actual = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=path, text=True).strip()
    if actual != revision:
        raise RuntimeError(f"Wrong revision at {path}. Use a fresh directory for verification.")
    subprocess.run(["git", "diff", "--quiet", "HEAD", "--"], cwd=path, check=True)


def main():
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    packages = ROOT / manifest["packagesDir"]

    def one(package):
        name = package["name"]
        if not re.fullmatch(r"[a-zA-Z0-9_-]+", name):
            raise ValueError("Expected a single package name")
        repository(packages / name, package["url"], package["rev"])
        return name

    with ThreadPoolExecutor(max_workers=3) as workers:
        print("Locked dependencies available for " + ", ".join(workers.map(one, manifest["packages"])))


if __name__ == "__main__":
    main()
