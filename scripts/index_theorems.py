"""Index this project's named Lean theorems using its source layout.

The index checks file locations and explicit declarations. Lean elaboration,
Lake.Check and kernel replay independently check the mathematics.
"""

import argparse
import json
from pathlib import Path
import re


ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
INDEX = ROOT / "docs" / "lean-index.md"
DECL = re.compile(
    r"^(?:@\[[^\]]+\]\s+)?(?:(?:noncomputable|protected|public|nonrec) )*"
    r"(namespace|section|end|lemma|theorem)\b(?:\s+([A-Za-z0-9_.']+))?(?:\s|$)"
)


def declarations(module: str):
    """Read top-level declarations. Named sections do not extend namespaces."""
    stack = []
    for line_no, line in enumerate((LEAN / f"{module}.lean").read_text("utf-8").splitlines(), 1):
        match = DECL.match(line)
        if not match:
            continue
        kind, name = match.groups()
        if kind == "namespace" and name:
            stack.extend(name.split("."))
        elif kind == "section":
            stack.append("")
        elif kind == "end":
            for _ in range(len(name.split(".")) if name else 1):
                if stack:
                    stack.pop()
        elif kind in ("theorem", "lemma") and name:
            yield ".".join([s for s in stack if s] + [name]), line_no


def table(audit: dict, targets: list[str]) -> dict[str, tuple[str, int]]:
    positions = {}
    challenge = list(declarations("Challenge"))
    if sorted(k for k, _ in challenge) != sorted(targets):
        raise SystemExit("Challenge declarations and comparator names differ")
    for row in audit["modules"]:
        module = row["module"]
        if module == "Challenge":
            continue
        for name, line in declarations(module):
            if name in positions:
                raise SystemExit(f"Duplicate proof entry for {name}")
            positions[name] = (module, line)
    expected = targets + audit["additional_theorems"]
    if sorted(positions) != sorted(expected):
        diff = sorted(set(positions) ^ set(expected))
        raise SystemExit(f"Source and audit names differ. {diff[:10]}")
    return positions


def render() -> str:
    audit = json.loads((LEAN / "audit.json").read_text("utf-8"))
    targets = json.loads((LEAN / "comparator.json").read_text("utf-8"))["theorem_names"]
    entries = table(audit, targets)
    questions = dict(declarations("Challenge"))
    lines = [
        "# Lean declaration index", "",
        "[Theorem map](theorem-map.md) · [Guide to the proof](proof-outline.md) · "
        "[Reproduction](reproducibility.md)", "",
        f"The {len(entries):,} named theorems and lemmas below appear in build order, "
        f"then in source order. Each name links to its proof. For the {len(targets)} statements "
        "compared independently, **statement** links to the corresponding obligation. "
        "The axiom audit and kernel replay cover every entry.", "",
        "Regenerate with `python scripts/index_theorems.py --write`.", ""
    ]
    last = None
    for name, (module, line) in entries.items():
        if last != module:
            if last:
                lines.append("")
            lines.extend([f"## [{module}](../lean/{module}.lean)", ""])
            last = module
        item = f"- [`{name}`](../lean/{module}.lean#L{line})"
        if name in questions:
            item += f" · [statement](../lean/Challenge.lean#L{questions[name]})"
        lines.append(item)
    return "\n".join(lines) + "\n"


def verify() -> None:
    if INDEX.read_bytes() != render().encode("utf-8"):
        raise SystemExit("Stale theorem index. Run python scripts/index_theorems.py --write")
    print("PASS declaration names and links to proofs and statements")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="Update docs/lean-index.md")
    if parser.parse_args().write:
        INDEX.write_text(render(), encoding="utf-8", newline="\n")
    verify()
