"""Check a versioned repository against its SHA-256 inventory."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import subprocess

import index_theorems

ROOT = Path(__file__).resolve().parents[1]
SUMS = "verification/SHA256SUMS"
MANIFEST = "verification/manifest.json"


def need(condition: bool, detail: str) -> None:
    if not condition:
        raise SystemExit(detail)


def check_proof_record(data: dict) -> None:
    """Reconcile the saved log with the release inputs without rerunning Lean."""
    config = json.loads((ROOT / "lean/comparator.json").read_text("utf-8"))
    audit = json.loads((ROOT / "lean/audit.json").read_text("utf-8"))
    checks = data["checks"]
    targets = config["theorem_names"]
    names = targets + audit["additional_theorems"]
    modules = [row["module"] for row in audit["modules"]]
    need(checks["comparison"] == targets and checks["question_placeholders"] == len(targets)
         and checks["proof_placeholders"] == 0, "Comparison scope differs from manifest")
    need(checks["lean_modules"] == len(modules) and checks["axiom_reports"] == len(names)
         and checks["additional_theorems"] == len(names) - len(targets),
         "Incorrect module or declaration counts")
    log = (ROOT / "verification/lean.log").read_text("utf-8")
    need(sorted(re.findall(r"^BUILD (\S+)$", log, re.M)) == sorted(modules),
         "Saved builds differ from the module list")
    reports = re.findall(r"^AXIOMS (\S+) \[([^\]]*)\]$", log, re.M)
    need([name for name, _ in reports] == names, "Incomplete saved axiom reports")
    allowed = {"Classical.choice", "Quot.sound", "propext"}
    need(set(config["permitted_axioms"]) == allowed, "Unexpected axiom policy")
    for name, deps in reports:
        need(not deps or set(deps.split(", ")) <= allowed, f"Extra axiom in report for {name}")
    need(f"Lake.Check matched {len(targets)} statements and checked {len(names)} theorem dependencies." in log
         and "Lean default kernel accepts the solution" in log, "Missing comparison or replay result")

    # The digest covers the declaration through its last indented line, without
    # trailing newlines. Definitions moved to shared modules are checked by Lean.
    provenance = json.loads((ROOT / "verification/provenance.json").read_text("utf-8"))
    imported = provenance["supplement"]["declarations"]
    need(len({row["name"] for row in imported}) == len(imported) == checks["supplemental_declarations"],
         "Incomplete list of supplemental proofs")
    locations = index_theorems.table(audit, targets)
    for row in imported:
        name = row["name"]
        need(name in targets, f"Missing supplemental comparison for {name}")
        module, line = locations[name]
        path = f"lean/{module}.lean"
        need(row["file"] == path, f"Wrong source for {name}")
        lines = (ROOT / path).read_text("utf-8").splitlines()[line - 1:]
        stop = next((i for i, s in enumerate(lines) if i and s and not s[0].isspace()), len(lines))
        body = "\n".join(lines[:stop]).rstrip("\n").encode("utf-8")
        need(hashlib.sha256(body).hexdigest() == row["sha256"], f"Changed supplement {name}")
    print(f"PASS saved proof scope and {len(imported)} supplemental declaration hashes")


def verify() -> None:
    rows = (ROOT / SUMS).read_text("utf-8").splitlines()
    inventory = {}
    for line in rows:
        match = re.fullmatch(r"([0-9a-f]{64})  ([A-Za-z0-9_./-]+)", line)
        need(match is not None, f"Malformed checksum entry {line!r}")
        digest, name = match.groups()
        path = ROOT / name
        need(name not in inventory and name != SUMS and name == PurePosixPath(name).as_posix()
             and ".." not in PurePosixPath(name).parts and not path.is_symlink()
             and path.resolve().is_relative_to(ROOT) and path.is_file(),
             f"Unexpected or missing file {name}")
        need(hashlib.sha256(path.read_bytes()).hexdigest() == digest, f"Changed file {name}")
        inventory[name] = digest
    need(MANIFEST in inventory, "Missing verification manifest")
    data = json.loads((ROOT / MANIFEST).read_text("utf-8"))
    need(data["sha256"] == {k: v for k, v in inventory.items() if k != MANIFEST},
         "Manifest and checksum file disagree")
    needed = {"lean/Challenge.lean", "lean/Solution.lean", "lean/lean-toolchain",
              "lean/lake-manifest.json", "lean/comparator.json", "lean/audit.json",
              "verification/lean.log", "verification/paper.log", "verification/computations.log",
              "verification/provenance.json", "formalization.yaml", "docs/lean-index.md", "scripts/index_theorems.py",
              "paper/main.tex", "output/pdf/GroupRingTorsion.pdf", "LICENSE", "NOTICE"}
    need(needed <= set(inventory), "Incomplete release")
    if (ROOT / ".git").exists():
        result = subprocess.run(["git", "ls-files", "-z"], cwd=ROOT, capture_output=True,
                                check=True)
        tracked = set(result.stdout.decode("utf-8").strip("\0").split("\0"))
        need(tracked == set(inventory) | {SUMS},
             f"Difference from Git file set {sorted(tracked ^ (set(inventory) | {SUMS}))}")
    need(data["release_assets"][Path(data["paper"]).name] == inventory[data["paper"]]
         and data["release_assets"][data["archive"]["name"]] == data["archive"]["sha256"],
         "Inconsistent release asset hashes")
    index_theorems.verify()
    check_proof_record(data)
    print(f"PASS {len(inventory)} SHA-256 entries and manifest")


if __name__ == "__main__":
    verify()
