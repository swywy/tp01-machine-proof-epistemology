#!/usr/bin/env python3
"""Rebuild TP01 from the sources in this directory. Requires only Python and Lean."""
from __future__ import annotations
import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
LEAN_ID = "db93fe1608548721853390a10cd40580fe7d22ae"
LEAN_NAMES = ("Warrant", "Profiles", "Support", "Arity", "Confirm", "Tests",
              "Disjunctions", "Public", "Context", "VersionPolicy", "Scopes", "ScopeMerge", "Gap", "Lower125", "Zone", "ZoneRatio", "Rank", "Bases", "FiniteTransfer",
              "Eight", "GapB", "Decision", "Menus", "Erasure", "Signed", "LocalSigned", "SignedThemes", "Scales", "Retest", "Crosscheck")
PY_FILES = {"audit": "audit-results", "hierarchy": "hierarchy-results",
            "policies": "policies-results", "alternatives": "alternatives-results",
            "public": "public-results", "context": "context-results",
            "version_policy": "version-policy-results", "finite_cases": "finite-cases",
            "digit_automaton": "automaton-counts", "scopes": "scopes-results",
            "menus":"menus-results", "signed":"signed-results", "scales":"scales-results",
            "retests":"retests-results", "frontier":"frontier-results", "disclosure":"disclosure-results", "design":"design-results",
            "exchange":"exchange-results"}
ALLOWED = frozenset(("propext", "Classical.choice", "Quot.sound"))
AXIOM_RE = re.compile(
    r"^'([^\n]+?)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])\s*$",
    re.MULTILINE)

def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()

def require(ok, detail):
    if not ok:
        raise RuntimeError(detail)

def capture(cmd, cwd=HERE, env=None):
    result = subprocess.run(cmd, cwd=cwd, env=env, text=True, encoding="utf-8",
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    require(result.returncode == 0, f"{cmd[0]} failed ({result.returncode})\n{result.stdout}")
    return result.stdout

def check_lean_version(v):
    require("version 4.27.0," in v and LEAN_ID in v, f"Expected Lean 4.27.0, found {v}")

def audited_axioms(raw, expected):
    rows = {}
    for theorem, used in AXIOM_RE.findall(raw):
        axioms = sorted({x.strip() for x in used.split(",") if x.strip()})
        require(set(axioms) <= ALLOWED, f"unexpected axiom in {theorem}: {axioms}")
        require(theorem not in rows, f"duplicate output: {theorem}")
        rows[theorem] = axioms
    require(len(rows) == len(expected), "Wrong number of axiom queries\n" + raw[:7000])
    for actual, want in zip(rows, expected):
        require(actual == want or actual.endswith("." + want), f"Expected {want}, got {actual}")
    return rows

def check_lean(path):
    cmd = os.environ.get("LEAN_BIN", "lean")
    env = dict(os.environ, LEAN_PATH=str(path), LEAN_NUM_THREADS="1")
    v = capture([cmd, "--version"], env=env).strip()
    check_lean_version(v)
    evidence = {"lean": v, "modules": {}, "permitted_axioms": sorted(ALLOWED)}
    out = []
    for name in LEAN_NAMES:
        f = HERE / (name + ".lean")
        src = f.read_text(encoding="utf-8")
        require(not re.search(r"\b(?:axiom|admit|sorry|unsafe|native_decide)\b", src),
                "Review source declaration: " + name)
        expected = re.findall(r"^#print axioms (\S+)\s*$", src, re.MULTILINE)
        require(expected, "Missing #print axioms: " + name)
        raw = capture([cmd, "-j", "1", "-o", str(path / (name+".olean")), f.name], env=env)
        require("warning:" not in raw and "error:" not in raw, raw)
        rows = audited_axioms(raw, expected)
        out.append(f"# {f.name}\n{raw.strip()}\n")
        evidence["modules"][name] = {"source_sha256": digest(f), "checks": len(rows)}
        print(f"PASS {f.name} / {len(rows)} axiom inspections", flush=True)
    evidence["axiom_inspections"] = sum(r["checks"] for r in evidence["modules"].values())
    return evidence, "\n".join(out)

def check_python():
    out = {"python":platform.python_version(), "cases":{}}
    for name, snapshot in PY_FILES.items():
        f = HERE / (name + ".py")
        table = HERE / (snapshot + ".json")
        before = digest(table)
        raw = capture([sys.executable, "-B", "-E", f.name],
                      env=dict(os.environ, PYTHONDONTWRITEBYTECODE="1"))
        require(raw and digest(table) == before, "Empty output or edited baseline: " + name)
        out["cases"][name] = {"source_sha256":digest(f), "compared_to":table.name,
                                "snapshot_sha256":before, "result":"match"}
        print(f"PASS {f.name} / {table.name}", flush=True)
    return out

def main():
    cli = argparse.ArgumentParser(description=__doc__)
    mode = cli.add_mutually_exclusive_group()
    mode.add_argument("--lean-only", action="store_true")
    mode.add_argument("--python-only", action="store_true")
    cli.add_argument("--save-evidence", type=Path,
                     help="Optional separate directory for verification receipts")
    cli.add_argument("--build-dir", type=Path, help="Optional clean directory to keep local oleans")
    arg = cli.parse_args()
    if arg.save_evidence: arg.save_evidence.mkdir(parents=True, exist_ok=True)
    if not arg.python_only:
        with TemporaryDirectory(prefix="tp01-") as tmp:
            build = arg.build_dir.resolve() if arg.build_dir else Path(tmp)
            build.mkdir(parents=True,exist_ok=True)
            require(not any(build.iterdir()), "Use a fresh build directory")
            info, raw = check_lean(build)
        if arg.save_evidence:
            (arg.save_evidence / "lean-checks.json").write_text(
                json.dumps(info, indent=2) + "\n", encoding="utf-8")
            (arg.save_evidence / "lean-axioms.txt").write_text(raw, encoding="utf-8")
    if not arg.lean_only:
        info = check_python()
        if arg.save_evidence:
            (arg.save_evidence / "python-checks.json").write_text(
                json.dumps(info,indent=2) + "\n",encoding="utf-8")
    print("TP01 local checks complete.")

if __name__ == "__main__":
    main()
