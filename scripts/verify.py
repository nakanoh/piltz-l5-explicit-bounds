"""Audit project metadata and Lean verification output. Run from the repository root."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess


AUTHOR = "Hirofumi Nakano"
REPO = "https://github.com/nakanoh/piltz-l5-explicit-bounds"
COMMIT = "d3dbc6f0a6e87ee69238d653b045db30ca5a6c63"
TARGET = "FormalConjectures/Wikipedia/PiltzDivisorProblem.lean"
BLOB = "0f13aa0b89f662d2985b5c34c79483029e0b6d15"
PERMITTED = ["propext", "Quot.sound", "Classical.choice"]
# Construct the scanner terms here so it can also scan this script.
WORDS = ("sor"+"ry", "ad"+"mit", "axi"+"om", "un"+"safe", "implemented"+"_by",
         "ext"+"ern", "native"+"_decide", "Lean.of"+"ReduceBool", "Lean.trust"+"Compiler")
FORBIDDEN = re.compile(r"\b(?:" + "|".join(map(re.escape, WORDS)) + r")\b")
IMPORT = re.compile(r"^\s*(?:(?:public|meta)\s+)*import\s+(?:all\s+)?(Mathlib(?:\.\w+)+)\b", re.M)


def require(ok, message):
    if not ok:
        raise SystemExit(f"FAIL {message}")


def text(path):
    path = Path(path)
    require(path.is_file() and not path.is_symlink(), f"expected a regular file at {path}")
    return path.read_text(encoding="utf-8")


def sources():
    files = []
    for root, directories, names in os.walk("."):
        directories[:] = [d for d in directories if d not in {".git", ".lake"}]
        files.extend(Path(root) / name for name in names if name.endswith(".lean"))
    return sorted(files)


def config():
    data = json.loads(text("comparator.json"))
    keys = {"challenge_module", "solution_module", "theorem_names", "permitted_axioms"}
    require(set(data) == keys, "unexpected comparator settings")
    require(data["challenge_module"] == "Challenge", "challenge module")
    require(data["solution_module"] == "Solution", "solution module")
    require(data["permitted_axioms"] == PERMITTED, "permitted axioms")
    names = data["theorem_names"]
    require(isinstance(names, list) and names and all(isinstance(s, str) and s for s in names)
            and len(names) == len(set(names)), "expected a nonempty list of distinct theorem names")
    return data


def metadata():
    import tomllib
    import yaml

    doc = yaml.safe_load(text("formalization.yaml"))
    project = doc["project"]
    require(doc["version"] == "v0.4", "version")
    require(project["authors"] == [AUTHOR], "project.authors")
    require(project["responsible_maintainers"] == [AUTHOR], "project.responsible_maintainers")
    require(REPO in json.dumps(doc, default=str), "project repository")
    refs = doc.get("sources", project.get("sources", []))
    require(any(all(piece in json.dumps(source, default=str) for piece in (COMMIT, TARGET, BLOB))
                for source in refs), "upstream commit, path and Git blob")
    readme = text("README.md")
    license_text = text("LICENSE")
    require("\u306a\u304b\u306e" not in readme, "README language")
    require("SELF-CONTAINED / EXPLICIT" in readme[:256], "README scope")
    require("Copyright 2026 Hirofumi Nakano" in license_text, "license attribution")
    require("Apache License" in license_text and "Version 2.0" in license_text, "license text")
    for invalid in ("[yyyy]", "[name of copyright owner]", "\u306a\u304b\u306e", "nakanoh"):
        require(invalid not in license_text, "template or account name in LICENSE")
    require(text("lean-toolchain").strip() == "leanprover/lean4:v4.36.0", "toolchain")
    lake = tomllib.loads(text("lakefile.toml"))
    require(not lake.get("allowNonModules", False), "non-module setting")
    require(any(dep.get("name") == "mathlib" and dep.get("rev") == "v4.36.0"
                for dep in lake.get("require", [])), "Mathlib version")
    require(doc["formalization"]["unconditional_results"] + doc["formalization"]["conditional_results"] == config()["theorem_names"], "targets")
    require({lib["name"] for lib in lake["lean_lib"]} == {f.stem for f in sources()}, "libraries")
    print("version", doc["version"])
    print("project.authors", project["authors"])
    print("project.responsible_maintainers", project["responsible_maintainers"])
    print("repository", REPO)
    print("source", COMMIT, TARGET, BLOB)
    print("README and Apache-2.0 attribution PASS")
    print("comparator", json.dumps(config(), ensure_ascii=False))
    files = sources()
    for required in ("Challenge.lean", "Solution.lean", "Audit.lean"):
        require(Path(required) in files, required)
    print("sha256 lines bytes file")
    for path in files:
        code = text(path)
        raw = path.read_bytes()
        lines = len(code.splitlines())
        print(hashlib.sha256(raw).hexdigest(), lines, len(raw), path)
        require(code.splitlines()[:1] == ["module"], f"module header in {path}")
        require(not FORBIDDEN.search(code), f"prohibited proof token in {path}")
        if path == Path("Challenge.lean"):
            require(lines <= 1000 and len(raw) <= 100 * 1024, "Challenge size")
        require(lines <= 10000, f"line count in {path}")
    print(f"lean_files={len(files)} symlinks=0 missing_module_headers=0 prohibited_tokens=0")
    print("metadata PASS")


def imports():
    found = sorted({name for path in sources() for name in IMPORT.findall(text(path))})
    require(found, "no direct Mathlib imports found")
    print(*found, sep="\n")


def check_axioms(path):
    log = text(path)
    reports = re.findall(r"^'(.+)' depends on axioms:\s*\[([^\]]*)\]", log, re.M)
    names = config()["theorem_names"]
    require(sorted(name for name, _ in reports) == sorted(names), "incomplete or duplicate dependency reports")
    for name, body in reports:
        require({s.strip() for s in body.split(",")} <= set(PERMITTED), f"axioms for {name}")
    print(f"axioms PASS targets={len(names)}")


def replay():
    """Use a fresh leanchecker process for each target. Run under lake env."""
    files = sources()
    require(files, "no modules to replay")
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    for path in files:
        module = ".".join(path.with_suffix("").parts)
        print(f"$ leanchecker -v {module}", flush=True)
        proc = subprocess.run(["leanchecker", "-v", module], env=env, text=True,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        print(proc.stdout, end="", flush=True)
        require(proc.returncode == 0, f"leanchecker {module} exit={proc.returncode}")
        require(f"replaying {module}" in proc.stdout.splitlines(), f"missing replay of {module}")
        print(f"leanchecker {module} PASS exit={proc.returncode}", flush=True)
    print(f"leanchecker PASS modules={len(files)}")


def comparison(path):
    lines = text(path).splitlines()
    for expected in ("Lean default kernel accepts the solution", "Your solution is okay!"):
        require(expected in lines, f"missing comparator verdict {expected}")
    print("comparator PASS")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    for key, fn in {"metadata": metadata, "imports": imports, "leanchecker": replay,
                    "axioms": check_axioms, "comparator": comparison}.items():
        cmd = sub.add_parser(key)
        cmd.set_defaults(check=fn)
        if key in {"axioms", "comparator"}:
            cmd.add_argument("path")
    args = parser.parse_args()
    args.check(*([args.path] if hasattr(args, "path") else []))
